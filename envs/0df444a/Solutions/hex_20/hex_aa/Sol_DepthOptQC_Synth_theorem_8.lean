-- Prove2me | solution 1 for DepthOptQC.Synth.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:41:46.891684+00:00
-- url     : https://prove2.me/submissions/a05a4dad-8bd9-466f-883c-0c4587a58094

import Definitions.hex_9e.hex_06.Def_DepthOptQC_Synth_CleanlyComputes
import Definitions.hex_51.hex_10.Def_DepthOptQC_Synth_thresh
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_56.hex_d8.Def_DepthOptQC_Synth_gqncGateSet
import Definitions.hex_b1.hex_e0.Def_DepthOptQC_Synth_CleanlyApprox
import Definitions.hex_3f.hex_39.Def_DepthOptQC_Synth_rzQ
import Definitions.hex_e5.hex_75.Def_DepthOptQC_Synth_precLog
import Theorems.hex_04.hex_5e.Thm_DepthOptQC_Synth_lemma_5
import Theorems.hex_2f.hex_2a.Thm_DepthOptQC_Synth_lemma_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open DepthOptQC.Synth
open QAlgorithms

namespace L3

/-! ## Classical (permutation) semantics -/

/-- the permutation matrix of a function on basis states -/
noncomputable def permMat {n : ℕ} (F : Qubits n → Qubits n) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if y = F z then 1 else 0

lemma permMat_mul {n : ℕ} (F G : Qubits n → Qubits n) :
    permMat F * permMat G = permMat (F ∘ G) := by
  ext y z
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (G z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma permMat_id {n : ℕ} : permMat (id : Qubits n → Qubits n) = 1 := by
  ext y z
  simp [permMat, Matrix.one_apply]

lemma act_permMat_ket {n : ℕ} (F : Qubits n → Qubits n) (z : Qubits n) :
    act (permMat F) (ket z) = ket (F z) := by
  unfold act ket
  ext y
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.single_apply,
    PiLp.toLp_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ## Reversible gates -/

/-- a reversible gate: NOT on `t`, CNOT `c → t`, or Toffoli `c₁ c₂ → t` -/
inductive RG (n : ℕ) where
  | x (t : Fin n)
  | cx (c t : Fin n)
  | ccx (c₁ c₂ t : Fin n)

namespace RG

variable {n : ℕ}

def targ : RG n → Fin n
  | x t => t
  | cx _ t => t
  | ccx _ _ t => t

/-- the control value -/
def ctrl : RG n → Qubits n → Bool
  | x _ => fun _ => true
  | cx c _ => fun z => z c
  | ccx c₁ c₂ _ => fun z => z c₁ && z c₂

/-- the wires of the gate -/
def wires : RG n → Set (Fin n)
  | x t => {t}
  | cx c t => {c, t}
  | ccx c₁ c₂ t => {c₁, c₂, t}

/-- the control wires -/
def cwires : RG n → Set (Fin n)
  | x _ => ∅
  | cx c _ => {c}
  | ccx c₁ c₂ _ => {c₁, c₂}

def Valid : RG n → Prop
  | x _ => True
  | cx c t => c ≠ t
  | ccx c₁ c₂ t => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t

/-- the classical action -/
def fn (g : RG n) (z : Qubits n) : Qubits n :=
  Function.update z g.targ (xor (z g.targ) (g.ctrl z))

lemma targ_mem (g : RG n) : g.targ ∈ g.wires := by
  cases g <;> simp [targ, wires]

lemma cwires_sub (g : RG n) : g.cwires ⊆ g.wires := by
  cases g <;> intro w hw <;>
    simp only [cwires, wires, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hw ⊢ <;>
    tauto

lemma targ_not_cwires (g : RG n) (hg : g.Valid) : g.targ ∉ g.cwires := by
  cases g with
  | x t => simp [cwires]
  | cx c t => simp only [targ, cwires, Set.mem_singleton_iff]; exact fun h => hg h.symm
  | ccx c₁ c₂ t =>
    simp only [targ, cwires, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hg.2.1 h.symm, fun h => hg.2.2 h.symm⟩

/-- the control value depends only on the control wires -/
lemma ctrl_congr (g : RG n) (z z' : Qubits n) (h : ∀ w ∈ g.cwires, z w = z' w) :
    g.ctrl z = g.ctrl z' := by
  cases g with
  | x t => rfl
  | cx c t => exact h c (by simp [cwires])
  | ccx c₁ c₂ t =>
    simp only [ctrl]
    rw [h c₁ (by simp [cwires]), h c₂ (by simp [cwires])]

noncomputable def toffMat : Matrix (Qubits 3) (Qubits 3) ℂ :=
  Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0

lemma mem_x : Gate.ofMatrix1 pauliX ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_cx : Gate.ofMatrix2 cnot ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_ccx : (⟨3, toffMat⟩ : Gate) ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev, toffMat]

def mkX (t : Fin n) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix1 pauliX, mem_x, ⟨![t], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

def mkCX (c t : Fin n) (h : c ≠ t) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix2 cnot, mem_cx, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

noncomputable def mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨⟨3, toffMat⟩, mem_ccx, ⟨![c₁, c₂, t], by
    intro a b hab
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      first | rfl | exact absurd hab h1 | exact absurd hab.symm h1 | exact absurd hab h2 |
        exact absurd hab.symm h2 | exact absurd hab h3 | exact absurd hab.symm h3⟩⟩

/-- the gate application (a NOT on the target for invalid data) -/
noncomputable def toApp : RG n → GateApp QuantumLTF.Membership.gatesRev n
  | x t => mkX t
  | cx c t => if h : c ≠ t then mkCX c t h else mkX t
  | ccx c₁ c₂ t => if h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then mkCCX c₁ c₂ t h else mkX t

lemma range_mkX (t : Fin n) : Set.range (mkX t).wires = {t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![t] : Fin 1 → Fin n) b = t := fun b => Matrix.cons_val_fin_one t ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma range_mkCX (c t : Fin n) (h : c ≠ t) : Set.range (mkCX c t h).wires = {c, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma range_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    Set.range (mkCCX c₁ c₂ t h).wires = {c₁, c₂, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n))
    have : ∀ a : Fin 3, (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

lemma toApp_cx (c t : Fin n) (h : c ≠ t) : toApp (cx c t) = mkCX c t h := dif_pos h

lemma toApp_ccx (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    toApp (ccx c₁ c₂ t) = mkCCX c₁ c₂ t h := dif_pos h

lemma range_toApp (g : RG n) (hg : g.Valid) : Set.range (toApp g).wires = g.wires := by
  cases g with
  | x t => exact range_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact range_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact range_mkCCX c₁ c₂ t hg

lemma embed_mkX (t : Fin n) : embedOp (mkX t).gate.mat (mkX t).wires = permMat (x t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkX t).wires → y a = z a then
      (if y t = z t then (0 : ℂ) else 1) else 0) =
    (if y = Function.update z t (xor (z t) true) then 1 else 0)
  simp only [range_mkX, Set.mem_singleton_iff, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = t → y a = z a
  · rw [if_pos h1]
    simp only [eq_true h1, and_true]
    cases hy : y t <;> cases hz : z t <;> simp
  · rw [if_neg h1]
    simp [h1]

lemma embed_mkCX (c t : Fin n) (h : c ≠ t) :
    embedOp (mkCX c t h).gate.mat (mkCX c t h).wires = permMat (cx c t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCX c t h).wires → y a = z a then
      (if y c = z c ∧ y t = xor (z t) (z c) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c)) then 1 else 0)
  simp only [range_mkCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c = z c
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c
        · rw [hac]; exact h2
        · exact h1 a ⟨hac, ha⟩
      simp only [h2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 (h3 c h)
      simp [h2, this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2)
    simp [this]

lemma embed_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    embedOp (mkCCX c₁ c₂ t h).gate.mat (mkCCX c₁ c₂ t h).wires = permMat (ccx c₁ c₂ t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCCX c₁ c₂ t h).wires → y a = z a then
      (if y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c₁ && z c₂)) then 1 else 0)
  simp only [range_mkCCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c₁ ∧ ¬a = c₂ ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c₁ = z c₁ ∧ y c₂ = z c₂
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c₁
        · rw [hac]; exact h2.1
        · by_cases hac2 : a = c₂
          · rw [hac2]; exact h2.2
          · exact h1 a ⟨hac, hac2, ha⟩
      simp only [h2.1, h2.2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 ⟨h3 c₁ h.2.1, h3 c₂ h.2.2⟩
      have h2' : ¬ (y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂)) :=
        fun hh => h2 ⟨hh.1, hh.2.1⟩
      rw [if_neg h2']
      simp [this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2.2)
    simp [this]

lemma embed_toApp (g : RG n) (hg : g.Valid) :
    embedOp (toApp g).gate.mat (toApp g).wires = permMat g.fn := by
  cases g with
  | x t => exact embed_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact embed_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact embed_mkCCX c₁ c₂ t hg

end RG

open RG

lemma unitary_map {n : ℕ} (gs : List (RG n)) (hv : ∀ g ∈ gs, g.Valid) :
    Circuit.unitary (gs.map toApp) = permMat (fun z => gs.foldl (fun z g => g.fn z) z) := by
  unfold Circuit.unitary
  induction gs with
  | nil => exact permMat_id.symm
  | cons g gs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.map_map]
    have ih' := ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_map] at ih'
    rw [ih', embed_toApp g (hv g List.mem_cons_self), permMat_mul]
    rfl

/-! ## Layers of disjoint reversible gates -/

section layers

variable {n : ℕ}

lemma any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma pw_mem {α : Type} (R : α → α → Prop) (hsymm : ∀ a b, R a b → R b a) :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons c l ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsymm _ _ (hp.1 a ha')
      · exact ih hp.2 a ha' b hb' hab

def LayerOK (gs : List (RG n)) : Prop :=
  (∀ g ∈ gs, g.Valid) ∧ gs.Pairwise (fun g h => Disjoint g.wires h.wires)

open Classical in
noncomputable def mkLayer (gs : List (RG n)) : Layer QuantumLTF.Membership.gatesRev n :=
  if h : LayerOK gs then
    ⟨gs.map toApp, by
      rw [List.pairwise_map]
      refine h.2.imp_of_mem ?_
      intro a b ha hb hab
      rw [range_toApp a (h.1 a ha), range_toApp b (h.1 b hb)]
      exact hab⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayer_gates (gs : List (RG n)) (h : LayerOK gs) : (mkLayer gs).gates = gs.map toApp := by
  unfold mkLayer; rw [dif_pos h]

lemma mkLayer_len (gs : List (RG n)) : (mkLayer gs).gates.length ≤ gs.length := by
  unfold mkLayer
  split_ifs
  · simp
  · simp

noncomputable def mkLC (ls : List (List (RG n))) : LayeredCircuit QuantumLTF.Membership.gatesRev n :=
  ls.map mkLayer

lemma mkLC_depth (ls : List (List (RG n))) : (mkLC ls).depth = ls.length := by
  simp [mkLC, LayeredCircuit.depth]

lemma mkLC_size (ls : List (List (RG n))) : (mkLC ls).size ≤ (ls.map List.length).sum := by
  unfold mkLC LayeredCircuit.size
  rw [List.map_map]
  apply List.sum_le_sum
  intro gs _
  exact mkLayer_len gs

/-- the classical action of a list of layers -/
def evalL (ls : List (List (RG n))) (z : Qubits n) : Qubits n :=
  ls.foldl (fun z gs => gs.foldl (fun z g => g.fn z) z) z

lemma mkLC_unitary (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) :
    (mkLC ls).unitary = permMat (evalL ls) := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit mkLC
  have hflat : ((ls.map mkLayer).map Layer.gates).flatten = (ls.flatten).map toApp := by
    rw [List.map_map, List.map_flatten]
    congr 1
    apply List.map_congr_left
    intro gs hgs
    exact mkLayer_gates gs (h gs hgs)
  rw [hflat, unitary_map]
  · congr 1
    funext z
    unfold evalL
    rw [List.foldl_flatten]
  · intro g hg
    obtain ⟨gs, hgs, hg'⟩ := List.mem_flatten.mp hg
    exact (h gs hgs).1 g hg'

lemma evalL_append (l₁ l₂ : List (List (RG n))) (z : Qubits n) :
    evalL (l₁ ++ l₂) z = evalL l₂ (evalL l₁ z) := by
  unfold evalL; rw [List.foldl_append]

/-- one layer acts by independent xor-updates of its targets -/
lemma fold_layer (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (w : Fin n) :
    gs.foldl (fun z g => g.fn z) z w = xor (z w) (gs.any (fun g => decide (g.targ = w) && g.ctrl z)) := by
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hv, hp⟩ := h
    rw [List.pairwise_cons] at hp
    have h' : LayerOK gs := ⟨fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'), hp.2⟩
    rw [List.foldl_cons, ih h' (g.fn z)]
    have hctrl : ∀ g' ∈ gs, g'.ctrl (g.fn z) = g'.ctrl z := by
      intro g' hg'
      apply ctrl_congr
      intro w' hw'
      have hne : w' ≠ g.targ := by
        intro he
        have hd := hp.1 g' hg'
        exact Set.disjoint_left.mp hd (he ▸ targ_mem g) (cwires_sub g' hw')
      simp [fn, Function.update_of_ne hne]
    have hany : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl (g.fn z)) =
        (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) := by
      apply any_congr_mem
      intro g' hg'
      rw [hctrl g' hg']
    rw [hany, List.any_cons]
    by_cases hw : g.targ = w
    · have hnone : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
        rw [List.any_eq_false]
        intro g' hg'
        have hd := hp.1 g' hg'
        have : g'.targ ≠ w := by
          intro he
          exact Set.disjoint_left.mp hd (hw ▸ targ_mem g) (he ▸ targ_mem g')
        simp [this]
      rw [hnone]
      subst hw
      simp [fn]
    · simp [fn, Function.update_of_ne (Ne.symm hw), hw]

/-- the controls of a layer are not changed by it -/
lemma layer_ctrl_fixed (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (g : RG n) (hg : g ∈ gs) :
    g.ctrl (gs.foldl (fun z g => g.fn z) z) = g.ctrl z := by
  apply ctrl_congr
  intro w hw
  rw [fold_layer gs h]
  have : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
    rw [List.any_eq_false]
    intro g' hg'
    have : g'.targ ≠ w := by
      intro he
      by_cases hgg : g' = g
      · subst hgg
        exact targ_not_cwires g' (h.1 g' hg') (he ▸ hw)
      · obtain ⟨_, hp⟩ := h
        have hd : Disjoint g'.wires g.wires :=
          pw_mem _ (fun (a b : RG n) (hab : Disjoint a.wires b.wires) => hab.symm) gs hp g' hg' g hg hgg
        exact Set.disjoint_left.mp hd (targ_mem g') (he ▸ cwires_sub g hw)
    simp [this]
  rw [this, Bool.xor_false]

/-- a layer is an involution -/
lemma layer_invol (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) :
    gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z) = z := by
  funext w
  rw [fold_layer gs h, fold_layer gs h]
  have : (gs.any fun g => decide (g.targ = w) && g.ctrl (gs.foldl (fun z g => g.fn z) z)) =
      (gs.any fun g => decide (g.targ = w) && g.ctrl z) := by
    apply any_congr_mem
    intro g hg
    rw [layer_ctrl_fixed gs h z g hg]
  rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma evalL_reverse (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) (z : Qubits n) :
    evalL ls.reverse (evalL ls z) = z := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    rw [List.reverse_cons, evalL_append]
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => h gs' (List.mem_cons_of_mem _ hgs'))]
    show (gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z)) = z
    exact layer_invol gs (h gs List.mem_cons_self) z

lemma fold_untouched (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) z w = z w := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    simp [fn, Function.update_of_ne hne]

lemma fold_update (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) (Function.update z w v) =
      Function.update (gs.foldl (fun z g => g.fn z) z) w v := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, List.foldl_cons]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    have hc : g.ctrl (Function.update z w v) = g.ctrl z := by
      apply ctrl_congr
      intro w' hw'
      have : w' ≠ w := fun he => hw g List.mem_cons_self (he ▸ cwires_sub g hw')
      rw [Function.update_of_ne this]
    have : g.fn (Function.update z w v) = Function.update (g.fn z) w v := by
      unfold fn
      rw [hc, Function.update_of_ne (Ne.symm hne), Function.update_comm (Ne.symm hne)]
    rw [this, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]

/-- wires untouched by every gate keep their values -/
lemma evalL_untouched (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) : ∀ z : Qubits n, evalL ls z w = z w := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]
    exact fold_untouched gs w (hw gs List.mem_cons_self) z

/-- updating an untouched wire commutes with the layers -/
lemma evalL_update (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, evalL ls (Function.update z w v) = Function.update (evalL ls z) w v := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : ∀ z', evalL (gs :: ls) z' = evalL ls (gs.foldl (fun z g => g.fn z) z') := fun _ => rfl
    rw [h1, h1, fold_update gs w (hw gs List.mem_cons_self) v z,
      ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]

end layers

end L3

namespace L3

/-! ## Block comparison arithmetic -/

def bv (b : Bool) : ℕ := if b then 1 else 0

lemma bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- the value of the bits `j·2^r, …, (j+1)·2^r − 1` -/
def blk (bits : ℕ → Bool) (r j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2 ^ r), 2 ^ t * bv (bits (j * 2 ^ r + t))

lemma blk_zero (bits : ℕ → Bool) (j : ℕ) : blk bits 0 j = bv (bits j) := by
  simp [blk]

lemma blk_succ (bits : ℕ → Bool) (r j : ℕ) :
    blk bits (r + 1) j = blk bits r (2 * j) + 2 ^ (2 ^ r) * blk bits r (2 * j + 1) := by
  unfold blk
  rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    congr 3
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [pow_add]
    have : j * (2 ^ r + 2 ^ r) + (2 ^ r + t) = (2 * j + 1) * 2 ^ r + t := by ring
    rw [this]
    ring

lemma geom_lt (bits : ℕ → ℕ) (hb : ∀ t, bits t ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, 2 ^ t * bits t < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hb k
    have h2 : 2 ^ k * bits k ≤ 2 ^ k := by nlinarith [Nat.two_pow_pos k]
    omega

lemma blk_lt (bits : ℕ → Bool) (r j : ℕ) : blk bits r j < 2 ^ (2 ^ r) :=
  geom_lt (fun t => bv (bits (j * 2 ^ r + t))) (fun t => bv_le _) _

lemma lex_lt (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b < a' + B * b' ↔ b < b' ∨ (b = b' ∧ a < a') := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact Or.inl hb
    · subst hb; right; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro (hb | ⟨rfl, hab⟩)
    · have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · omega

lemma lex_eq (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b = a' + B * b' ↔ b = b' ∧ a = a' := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exfalso
      have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · subst hb; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- equality summary of a block -/
def EV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j = blk bm r j)

/-- less-than summary of a block -/
def LV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j < blk bm r j)

lemma EV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    EV bx bm (r + 1) j = (EV bx bm r (2 * j + 1) && EV bx bm r (2 * j)) := by
  unfold EV
  rw [blk_succ, blk_succ]
  simp only [lex_eq _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _), Bool.decide_and]

lemma LV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    LV bx bm (r + 1) j = xor (LV bx bm r (2 * j + 1)) (EV bx bm r (2 * j + 1) && LV bx bm r (2 * j)) := by
  unfold LV EV
  rw [blk_succ, blk_succ]
  simp only [lex_lt _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _)]
  by_cases h1 : blk bx r (2 * j + 1) < blk bm r (2 * j + 1)
  · have h2 : ¬ blk bx r (2 * j + 1) = blk bm r (2 * j + 1) := by omega
    simp [h1, h2]
  · by_cases h2 : blk bx r (2 * j + 1) = blk bm r (2 * j + 1)
    · simp [h1, h2]
    · simp [h1, h2]

lemma EV_zero (bx bm : ℕ → Bool) (j : ℕ) : EV bx bm 0 j = (bx j == bm j) := by
  unfold EV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma LV_zero (bx bm : ℕ → Bool) (j : ℕ) : LV bx bm 0 j = (!bx j && bm j) := by
  unfold LV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma blk_root (bits : ℕ → Bool) (l : ℕ) :
    blk bits l 0 = ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bits t) := by
  simp [blk]

lemma sum_testBit (M K : ℕ) (hM : M < 2 ^ K) :
    ∑ t ∈ Finset.range K, 2 ^ t * bv (M.testBit t) = M := by
  induction K generalizing M with
  | zero => simp at hM; subst hM; simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have h2 : M / 2 < 2 ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hM; exact hM
    have : ∑ t ∈ Finset.range K, 2 ^ (t + 1) * bv (M.testBit (t + 1)) =
        2 * ∑ t ∈ Finset.range K, 2 ^ t * bv ((M / 2).testBit t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [this, ih (M / 2) h2]
    have h0 : bv (M.testBit 0) = M % 2 := by
      unfold bv
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]
    simp only [pow_zero, one_mul, h0]
    omega

lemma sum_bits (m l : ℕ) (hml : m ≤ 2 ^ l) (x : Fin m → Bool) :
    ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) =
      intVal x := by
  unfold intVal
  rw [← Finset.sum_range_add_sum_Ico _ hml]
  have h0 : ∑ t ∈ Finset.Ico m (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have : ¬ t < m := by simp at ht; omega
    simp [this, bv]
  rw [h0, add_zero, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.is_lt, dif_pos, Fin.eta, bv]
  split_ifs <;> simp

end L3

namespace L3

/-! ## Wires of the comparison tree -/

section wires

variable (m l : ℕ)

/-- tree nodes `(r, j)` with `r ≤ l` and `j < 2^(l-r)` -/
abbrev Node := {p : Fin (l + 1) × Fin (2 ^ l) // p.2.val < 2 ^ (l - p.1.val)}

/-- ancilla labels: `false` = equality bit, `true` = less-than bit -/
abbrev Anc := Bool × Node l

noncomputable def eA : Anc l ≃ Fin (Fintype.card (Anc l)) := Fintype.equivFin (Anc l)

abbrev NW := m + 1 + Fintype.card (Anc l)

def inW (j : Fin m) : Fin (NW m l) := Fin.castAdd _ (Fin.castAdd 1 j)

def outW : Fin (NW m l) := Fin.castAdd _ (Fin.natAdd m (0 : Fin 1))

noncomputable def ancW (q : Anc l) : Fin (NW m l) := Fin.natAdd (m + 1) (eA l q)

variable {m l}

lemma inW_val (j : Fin m) : (inW m l j).val = j.val := rfl
lemma outW_val : (outW m l).val = m := rfl
lemma ancW_val (q : Anc l) : (ancW m l q).val = m + 1 + (eA l q).val := rfl

lemma inW_inj {j j' : Fin m} (h : inW m l j = inW m l j') : j = j' := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [inW_val] using this

lemma ancW_inj {q q' : Anc l} (h : ancW m l q = ancW m l q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancW_val] at this
  exact (eA l).injective (Fin.ext (by omega))

lemma inW_ne_out (j : Fin m) : inW m l j ≠ outW m l := by
  intro h; have := congrArg Fin.val h; simp [inW_val, outW_val] at this; omega

lemma inW_ne_anc (j : Fin m) (q : Anc l) : inW m l j ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [inW_val, ancW_val] at this; omega

lemma out_ne_anc (q : Anc l) : outW m l ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [outW_val, ancW_val] at this; omega

/-- the assembled basis state: input `x`, output bit `b`, ancillas `v` -/
noncomputable def asm (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : Qubits (NW m l) :=
  Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun k => v ((eA l).symm k))

lemma asm_in (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (j : Fin m) :
    asm x b v (inW m l j) = x j := by
  simp [asm, inW, Fin.append_left]

lemma asm_out (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : asm x b v (outW m l) = b := by
  simp [asm, outW, Fin.append_left, Fin.append_right]

lemma asm_anc (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (q : Anc l) :
    asm x b v (ancW m l q) = v q := by
  simp [asm, ancW, Fin.append_right]

/-- every wire is an input, the output or an ancilla -/
lemma wire_cases (w : Fin (NW m l)) :
    (∃ j, w = inW m l j) ∨ w = outW m l ∨ ∃ q, w = ancW m l q := by
  refine Fin.addCases (fun w1 => ?_) (fun k => ?_) w
  · refine Fin.addCases (fun j => ?_) (fun o => ?_) w1
    · exact Or.inl ⟨j, rfl⟩
    · right; left
      have : o = 0 := Subsingleton.elim _ _
      subst this; rfl
  · right; right
    refine ⟨(eA l).symm k, ?_⟩
    simp [ancW]

lemma asm_ext (x x' : Fin m → Bool) (b b' : Bool) (v v' : Anc l → Bool) (hx : x = x') (hb : b = b')
    (hv : v = v') : asm (l := l) x b v = asm x' b' v' := by
  subst hx hb hv; rfl

lemma state_eq (z : Qubits (NW m l)) (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool)
    (hx : ∀ j, z (inW m l j) = x j) (hb : z (outW m l) = b) (hv : ∀ q, z (ancW m l q) = v q) :
    z = asm x b v := by
  funext w
  rcases wire_cases w with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
  · rw [asm_in, hx]
  · rw [asm_out, hb]
  · rw [asm_anc, hv]

/-- the number of tree nodes -/
lemma card_node : Fintype.card (Node l) ≤ 2 * 2 ^ l := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hr : ∀ r : Fin (l + 1), (∑ j : Fin (2 ^ l), if j.val < 2 ^ (l - r.val) then 1 else 0) =
      2 ^ (l - r.val) := by
    intro r
    have hle : 2 ^ (l - r.val) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    rw [← Finset.card_filter, Fin.card_filter_val_lt]
    exact min_eq_right hle
  simp only [hr]
  -- `∑_{r ≤ l} 2^{l-r} ≤ 2·2^l`
  have key : ∀ L : ℕ, ∑ r : Fin (L + 1), 2 ^ (L - r.val) = 2 * 2 ^ L - 1 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, pow_zero]
      have : ∀ r : Fin (L + 1), 2 ^ (L + 1 - r.val) = 2 * 2 ^ (L - r.val) := by
        intro r
        rw [show L + 1 - r.val = (L - r.val) + 1 by have := r.isLt; omega, pow_succ]; ring
      simp only [this, ← Finset.mul_sum, ih]
      have : 1 ≤ 2 * 2 ^ L := by have := Nat.two_pow_pos L; omega
      rw [pow_succ]
      omega
  rw [key]
  omega

end wires

end L3

namespace L3

section tree

variable {m l : ℕ}

lemma pow_sub_le (l r : ℕ) : 2 ^ (l - r) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- the node `(r, j)` -/
def nd (r j : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) : Node l :=
  ⟨(⟨r, by omega⟩, ⟨j, lt_of_lt_of_le hj (pow_sub_le l r)⟩), hj⟩

@[simp] lemma nd_eq_iff (r j r' j' : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) (hr' : r' ≤ l)
    (hj' : j' < 2 ^ (l - r')) : nd r j hr hj = nd r' j' hr' hj' ↔ r = r' ∧ j = j' := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

@[simp] lemma inW_eq_iff (j j' : Fin m) : inW m l j = inW m l j' ↔ j = j' :=
  ⟨inW_inj, fun h => h ▸ rfl⟩

@[simp] lemma ancW_eq_iff (q q' : Anc l) : ancW m l q = ancW m l q' ↔ q = q' :=
  ⟨ancW_inj, fun h => h ▸ rfl⟩

@[simp] lemma inW_eq_anc (j : Fin m) (q : Anc l) : inW m l j = ancW m l q ↔ False :=
  ⟨inW_ne_anc j q, False.elim⟩

@[simp] lemma anc_eq_inW (j : Fin m) (q : Anc l) : ancW m l q = inW m l j ↔ False :=
  ⟨fun h => inW_ne_anc j q h.symm, False.elim⟩

@[simp] lemma out_eq_anc (q : Anc l) : outW m l = ancW m l q ↔ False :=
  ⟨out_ne_anc q, False.elim⟩

@[simp] lemma anc_eq_out (q : Anc l) : ancW m l q = outW m l ↔ False :=
  ⟨fun h => out_ne_anc q h.symm, False.elim⟩

@[simp] lemma inW_eq_out (j : Fin m) : inW m l j = outW m l ↔ False :=
  ⟨inW_ne_out j, False.elim⟩

@[simp] lemma out_eq_inW (j : Fin m) : outW m l = inW m l j ↔ False :=
  ⟨fun h => inW_ne_out j h.symm, False.elim⟩

variable (m l)

/-- leaf of an input bit -/
def lfi (hml : m ≤ 2 ^ l) (j : Fin m) : Node l := nd 0 j.val (Nat.zero_le _) (by simp; omega)

/-- leaf `j` -/
def lf (j : Fin (2 ^ l)) : Node l := nd 0 j.val (Nat.zero_le _) (by simp)

lemma lfi_eq (hml : m ≤ 2 ^ l) (j : Fin m) : lfi m l hml j = lf l ⟨j.val, by omega⟩ := rfl

/-- children and parent at merge level `i + 1` -/
def chHi (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val + 1) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def chLo (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def par (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd (i.val + 1) j.val (by omega) j.isLt

def root : Node l := nd l 0 le_rfl (by simp)

variable (M : ℕ) (hml : m ≤ 2 ^ l)

noncomputable def LA : List (RG (NW m l)) :=
  (List.finRange m).map (fun j => RG.cx (inW m l j) (ancW m l (false, lfi m l hml j)))

noncomputable def LB : List (RG (NW m l)) :=
  (List.finRange m).flatMap (fun j =>
    if M.testBit j.val then [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else [])

noncomputable def LC : List (RG (NW m l)) :=
  (List.finRange (2 ^ l)).map (fun j => RG.x (ancW m l (M.testBit j.val, lf l j)))

noncomputable def MA (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).flatMap (fun j =>
    [RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (false, chLo l i j)) (ancW m l (false, par l i j)),
     RG.cx (ancW m l (true, chHi l i j)) (ancW m l (true, par l i j))])

noncomputable def MB (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).map (fun j =>
    RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (true, chLo l i j)) (ancW m l (true, par l i j)))

noncomputable def OUTL : List (RG (NW m l)) := [RG.cx (ancW m l (true, root l)) (outW m l)]

noncomputable def FWD : List (List (RG (NW m l))) :=
  [LA m l hml, LB m l M hml, LC m l M] ++ (List.finRange l).flatMap (fun i => [MA m l i, MB m l i])

end tree

end L3

namespace L3

section ok

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma nodup_pw {N : ℕ} (P : Fin N → Fin N → Prop) (h : ∀ a b, a ≠ b → P a b) :
    (List.finRange N).Pairwise P :=
  (List.nodup_finRange N).imp (fun hab => h _ _ hab)

lemma LA_ok : LayerOK (LA m l hml) := by
  constructor
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact inW_ne_anc j _
  · unfold LA
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LB_ok : LayerOK (LB m l M hml) := by
  constructor
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact inW_ne_anc j _
    · simp at hj
  · unfold LB
    rw [List.pairwise_flatMap]
    constructor
    · intro a _; split_ifs <;> simp
    · apply nodup_pw
      intro a b hab x hx y hy
      split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
      subst hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LC_ok : LayerOK (LC m l M) := by
  constructor
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    trivial
  · unfold LC
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simp [RG.wires, lf, hab']


lemma MA_ok (i : Fin l) : LayerOK (MA m l i) := by
  constructor
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg
    · refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
    · show ancW m l (true, chHi l i j) ≠ ancW m l (true, par l i j)
      simp [chHi, par]
  · unfold MA
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil)
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> simp_all
    · apply nodup_pw
      intro a b hab x hx y hy
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 <;>
        rcases h1 with rfl | rfl | rfl <;>
        simp_all [chHi, chLo, par] <;> omega

lemma MB_ok (i : Fin l) : LayerOK (MB m l i) := by
  constructor
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
  · unfold MB
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl <;>
      simp_all [chHi, chLo, par] <;> omega

lemma OUTL_ok : LayerOK (OUTL m l) := by
  constructor
  · intro g hg
    simp only [OUTL, List.mem_singleton] at hg
    subst hg
    exact (out_ne_anc _).symm
  · simp [OUTL]

lemma FWD_ok : ∀ gs ∈ FWD m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [FWD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and] at hgs
  rcases hgs with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
  · exact LA_ok m l hml
  · exact LB_ok m l M hml
  · exact LC_ok m l M
  · exact MA_ok m l i
  · exact MB_ok m l i

end ok

end L3

namespace L3

section evalsec

variable {m l : ℕ}

lemma any_key {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (j0 : Fin N) (hj0 : key j0 = q) (hinj : ∀ j, key j = q → j = j0) :
    (List.finRange N).any (fun j => decide (key j = q) && c j) = c j0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    rw [← hinj j hj.1]; exact hj.2
  · intro h
    exact ⟨j0, List.mem_finRange _, by simp [hj0, h]⟩

lemma any_key_none {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (h : ∀ j, key j ≠ q) : (List.finRange N).any (fun j => decide (key j = q) && c j) = false := by
  rw [List.any_eq_false]
  intro j _
  simp [h j]

lemma any_none' {n : ℕ} (gs : List (RG n)) (w : Fin n) (z : Qubits n) (h : ∀ g ∈ gs, g.targ ≠ w) :
    gs.any (fun g => decide (g.targ = w) && g.ctrl z) = false := by
  rw [List.any_eq_false]
  intro g hg
  simp [h g hg]

/-- one layer on an assembled state whose targets are all ancillas -/
lemma fold_asm (gs : List (RG (NW m l))) (hok : LayerOK gs) (x : Fin m → Bool) (b : Bool)
    (v v' : Anc l → Bool) (htg : ∀ g ∈ gs, ∃ q, g.targ = ancW m l q)
    (hv : ∀ q, xor (v q) (gs.any (fun g => decide (g.targ = ancW m l q) && g.ctrl (asm x b v))) = v' q) :
    gs.foldl (fun z g => g.fn z) (asm x b v) = asm x b v' := by
  apply state_eq
  · intro j
    rw [fold_layer gs hok, asm_in, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact inW_ne_anc j q he.symm
  · rw [fold_layer gs hok, asm_out, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact out_ne_anc q he.symm
  · intro q
    rw [fold_layer gs hok, asm_anc]
    exact hv q

/-- the padded input bits -/
def bx (x : Fin m → Bool) (t : ℕ) : Bool := if h : t < m then x ⟨t, h⟩ else false

lemma nd_eq_mk (r' j' : ℕ) (hr : r' ≤ l) (hj : j' < 2 ^ (l - r')) (r : Fin (l + 1)) (jj : Fin (2 ^ l))
    (hp : jj.val < 2 ^ (l - r.val)) :
    nd r' j' hr hj = (⟨(r, jj), hp⟩ : Node l) ↔ r' = r.val ∧ j' = jj.val := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

variable (m l) (M : ℕ) (hml : m ≤ 2 ^ l)

/-- ancillas after the first leaf layer -/
def vA (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.1 = false ∧ q.2.1.1.val = 0 then bx x q.2.1.2.val else false

lemma LA_eval (x : Fin m → Bool) (b : Bool) :
    (LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)) = asm x b (vA m l x) := by
  apply fold_asm _ (LA_ok m l hml)
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LA, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_in,
      Bool.false_xor]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = false ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (false, lfi m l hml j)) x _ ⟨jj.val, hjm⟩]
      · simp [vA, bx, hr, hjm]
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA]
        split_ifs with h2
        · have : ¬ jj.val < m := fun h3 => hq ⟨h2.1, h2.2, h3⟩
          simp [bx, this]
        · rfl
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩


lemma any_ite_single {n : ℕ} (c : Bool) (g : RG n) (P : RG n → Bool) :
    (if c then [g] else []).any P = (c && P g) := by
  cases c <;> simp

/-- ancillas after the second leaf layer -/
def vB (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = 0 then (if q.1 then (bx x q.2.1.2.val && M.testBit q.2.1.2.val) else bx x q.2.1.2.val)
  else false

lemma LB_eval (x : Fin m → Bool) (b : Bool) :
    (LB m l M hml).foldl (fun z g => g.fn z) (asm x b (vA m l x)) = asm x b (vB m l M x) := by
  apply fold_asm _ (LB_ok m l M hml)
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact ⟨_, rfl⟩
    · simp at hj
  · intro q
    simp only [LB, List.any_flatMap, any_ite_single, RG.targ, RG.ctrl, ancW_eq_iff, asm_in]
    have e : ∀ j : Fin m, (M.testBit j.val && (decide ((true, lfi m l hml j) = q) && x j)) =
        (decide ((true, lfi m l hml j) = q) && (M.testBit j.val && x j)) := by
      intro j; cases M.testBit j.val <;> cases decide ((true, lfi m l hml j) = q) <;> rfl
    simp only [e]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (true, lfi m l hml j)) (fun j => M.testBit j.val && x j) _ ⟨jj.val, hjm⟩]
      · simp only [vA, vB, bx, hr, hjm, dif_pos, if_true, Bool.false_xor, true_and,
          Bool.true_eq_false, false_and, if_false, Bool.xor_false]
        exact Bool.and_comm _ _
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA, vB, Bool.xor_false]
        by_cases hr : r.val = 0
        · cases c
          · simp [hr]
          · have : ¬ jj.val < m := fun h3 => hq ⟨rfl, hr, h3⟩
            simp [hr, bx, this]
        · simp [hr]
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩

/-- the summaries up to level `R` -/
def vR (R : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val ≤ R then
    (if q.1 then LV (bx x) M.testBit q.2.1.1.val q.2.1.2.val
      else EV (bx x) M.testBit q.2.1.1.val q.2.1.2.val)
  else false

lemma LC_eval (x : Fin m → Bool) (b : Bool) :
    (LC m l M).foldl (fun z g => g.fn z) (asm x b (vB m l M x)) = asm x b (vR m l M 0 x) := by
  apply fold_asm _ (LC_ok m l M)
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LC, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, Bool.and_true]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = M.testBit jj.val ∧ r.val = 0
    · obtain ⟨rfl, hr⟩ := hq
      have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (M.testBit jj.val, (⟨(r, jj), hp⟩ : Node l)))) = true := by
        rw [List.any_eq_true]
        exact ⟨jj, List.mem_finRange _, by simp [lf, nd_eq_mk, hr]⟩
      rw [e]
      simp only [vB, vR, hr, le_refl, if_true, EV_zero, LV_zero]
      cases h : M.testBit jj.val <;> cases hbx : bx x jj.val <;> simp [h, hbx]
    · have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (c, (⟨(r, jj), hp⟩ : Node l)))) = false := by
        rw [List.any_eq_false]
        intro j _
        simp only [decide_eq_true_eq, Prod.mk.injEq, lf, nd_eq_mk]
        rintro ⟨h1, h2, h3⟩
        apply hq
        refine ⟨?_, h2.symm⟩
        have : j = jj := Fin.ext h3
        subst this; exact h1.symm
      rw [e, Bool.xor_false]
      simp only [vB, vR]
      by_cases hr : r.val = 0
      · have hc : c ≠ M.testBit jj.val := fun h => hq ⟨h, hr⟩
        simp only [hr, le_refl, if_true, EV_zero, LV_zero]
        cases c <;> cases h : M.testBit jj.val <;> simp_all
      · have : ¬ r.val ≤ 0 := by omega
        simp [hr, this]


lemma any_or_split {α : Type} (l : List α) (p q : α → Bool) :
    l.any (fun a => p a || q a) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih]
    cases p a <;> cases q a <;> simp

/-- the ancillas between the two merge layers of level `i + 1` -/
def vMid (i : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = i + 1 then
    (if q.1 then LV (bx x) M.testBit i (2 * q.2.1.2.val + 1)
      else EV (bx x) M.testBit (i + 1) q.2.1.2.val)
  else vR m l M i x q

lemma MA_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MA m l i).foldl (fun z g => g.fn z) (asm x b (vR m l M i.val x)) = asm x b (vMid m l M i.val x) := by
  apply fold_asm _ (MA_ok m l i)
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg <;> exact ⟨_, rfl⟩
  · intro q
    simp only [MA, List.any_flatMap, List.any_cons, List.any_nil, Bool.or_false, RG.targ, RG.ctrl,
      ancW_eq_iff, asm_anc]
    rw [any_or_split]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hr : r.val = i.val + 1
    · have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      have hkeyF : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((false, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = false ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hkeyT : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((true, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = true ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hvR : vR m l M i.val x (c, ⟨(r, jj), hp⟩) = false := by
        unfold vR; rw [if_neg]; show ¬ r.val ≤ i.val; omega
      rw [hvR, Bool.false_xor]
      cases c
      · rw [any_key (fun j => (false, par l i j)) _ _ j0 ((hkeyF j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyF j).mp hj).2)]
        rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          have := ((hkeyT j).mp hj).1; simp at this)]
        simp only [Bool.or_false, vMid, hr, if_true, Bool.false_eq_true, if_false, vR, chHi, chLo, nd,
          le_refl, EV_succ]
        rfl
      · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          have := ((hkeyF j).mp hj).1; simp at this)]
        rw [any_key (fun j => (true, par l i j)) _ _ j0 ((hkeyT j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyT j).mp hj).2)]
        simp only [Bool.false_or, vMid, hr, if_true, vR, chHi, nd, le_refl]
        rfl
    · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm),
        any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm)]
      simp only [Bool.or_false, Bool.xor_false, vMid, hr, if_false]

lemma MB_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MB m l i).foldl (fun z g => g.fn z) (asm x b (vMid m l M i.val x)) =
      asm x b (vR m l M (i.val + 1) x) := by
  apply fold_asm _ (MB_ok m l i)
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [MB, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_anc]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = i.val + 1
    · obtain ⟨rfl, hr⟩ := hq
      have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      rw [any_key (fun j => (true, par l i j)) _ _ j0 (by simp [par, nd_eq_mk, j0, hr])
        (fun j hj => by
          simp only [Prod.mk.injEq, true_and, par, nd_eq_mk] at hj
          exact Fin.ext hj.2)]
      have h1 : i.val ≠ i.val + 1 := by omega
      simp only [vMid, vR, hr, if_true, chHi, chLo, nd, h1, if_false, le_refl, Bool.false_eq_true,
        LV_succ]
      first | rfl | simp
    · rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj
          exact hq ⟨hj.1.symm, hj.2.1.symm⟩)]
      rw [Bool.xor_false]
      simp only [vMid, vR]
      by_cases hr : r.val = i.val + 1
      · have hc : c = false := by
          cases c
          · rfl
          · exact absurd ⟨rfl, hr⟩ hq
        subst hc
        simp [hr]
      · by_cases hle : r.val ≤ i.val
        · have : r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]
        · have : ¬ r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]

end evalsec

end L3

namespace L3

section chain

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma leaf_eval (x : Fin m → Bool) (b : Bool) :
    evalL [LA m l hml, LB m l M hml, LC m l M] (asm x b (fun _ => false)) = asm x b (vR m l M 0 x) := by
  show (LC m l M).foldl (fun z g => g.fn z) ((LB m l M hml).foldl (fun z g => g.fn z)
    ((LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)))) = _
  rw [LA_eval, LB_eval, LC_eval]

lemma merge_eval (x : Fin m → Bool) (b : Bool) :
    ∀ k, k ≤ l → evalL (((List.finRange l).take k).flatMap (fun i => [MA m l i, MB m l i]))
      (asm x b (vR m l M 0 x)) = asm x b (vR m l M k x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkl : k < l := hk
    rw [List.take_succ, List.flatMap_append, evalL_append, ih (le_of_lt hkl)]
    have hget : (List.finRange l)[k]? = some ⟨k, hkl⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hkl)]
      simp
    rw [hget]
    show (MB m l ⟨k, hkl⟩).foldl (fun z g => g.fn z) ((MA m l ⟨k, hkl⟩).foldl (fun z g => g.fn z)
      (asm x b (vR m l M k x))) = _
    rw [MA_eval m l M ⟨k, hkl⟩ x b, MB_eval m l M ⟨k, hkl⟩ x b]

lemma fwd_eval (x : Fin m → Bool) (b : Bool) :
    evalL (FWD m l M hml) (asm x b (fun _ => false)) = asm x b (vR m l M l x) := by
  unfold FWD
  rw [evalL_append, leaf_eval]
  have := merge_eval m l M x b l le_rfl
  rwa [List.take_of_length_le (by simp)] at this

lemma out_eval (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) :
    evalL [OUTL m l] (asm x b v) = asm x (xor b (v (true, root l))) v := by
  show (OUTL m l).foldl (fun z g => g.fn z) (asm x b v) = _
  apply state_eq
  · intro j
    rw [fold_layer _ (OUTL_ok m l), asm_in, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]
  · rw [fold_layer _ (OUTL_ok m l), asm_out]
    simp [OUTL, RG.targ, RG.ctrl, asm_anc]
  · intro q
    rw [fold_layer _ (OUTL_ok m l), asm_anc, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]

/-- the whole clean circuit -/
noncomputable def TOT : List (List (RG (NW m l))) :=
  FWD m l M hml ++ [OUTL m l] ++ (FWD m l M hml).reverse

lemma TOT_ok : ∀ gs ∈ TOT m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [TOT, List.mem_append, List.mem_reverse, List.mem_singleton] at hgs
  rcases hgs with (h | rfl) | h
  · exact FWD_ok m l M hml gs h
  · exact OUTL_ok m l
  · exact FWD_ok m l M hml gs h

lemma TOT_eval (x : Fin m → Bool) (b : Bool) :
    evalL (TOT m l M hml) (asm x b (fun _ => false)) =
      asm x (xor b (vR m l M l x (true, root l))) (fun _ => false) := by
  unfold TOT
  rw [evalL_append, evalL_append, fwd_eval, out_eval, ← fwd_eval m l M hml x]
  exact evalL_reverse _ (FWD_ok m l M hml) _

include hml in
/-- the root summary is the threshold function -/
lemma root_val (hm : 1 ≤ m) (hM : M < 2 ^ m) (x : Fin m → Bool) :
    vR m l M l x (true, root l) = thresh m M x := by
  have h1 : (root l).1.1.val = l := rfl
  have h2 : (root l).1.2.val = 0 := rfl
  simp only [vR, h1, h2, le_refl, if_true, LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  have hMl : M < 2 ^ (2 ^ l) := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hml)
  rw [hx, sum_testBit M _ hMl]

end chain

end L3

namespace L3

section final

lemma two_pow_clog_lt (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < m by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma sum_pair {α β : Type} (L : List α) (A B : α → List β) :
    ((L.flatMap (fun i => [A i, B i])).map List.length).sum =
      (L.map (fun i => (A i).length + (B i).length)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

lemma geom_fin (l : ℕ) : ∑ i : Fin l, 2 ^ (l - (i.val + 1)) < 2 ^ l := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (l - (i + 1))) l]
  have : ∑ i ∈ Finset.range l, 2 ^ (l - (i + 1)) = ∑ i ∈ Finset.range l, 2 ^ (l - 1 - i) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  rw [this, Finset.sum_range_reflect (fun i => 2 ^ i) l]
  have := geom_lt (fun _ => 1) (fun _ => le_refl _) l
  simpa using this

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma FWD_length : (FWD m l M hml).length = 2 * l + 3 := by
  simp [FWD, List.length_flatMap]; ring

lemma FWD_size : ((FWD m l M hml).map List.length).sum ≤ 2 * m + 4 * 2 ^ l := by
  unfold FWD
  rw [List.map_append, List.sum_append]
  have hLA : (LA m l hml).length = m := by simp [LA]
  have hLB : (LB m l M hml).length ≤ m := by
    unfold LB
    rw [List.length_flatMap]
    calc ((List.finRange m).map (fun j => (if M.testBit j.val then
          [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else []).length)).sum
        ≤ ((List.finRange m).map (fun _ => 1)).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> simp
      _ = m := by simp
  have hLC : (LC m l M).length = 2 ^ l := by simp [LC]
  have hM : (((List.finRange l).flatMap (fun i => [MA m l i, MB m l i])).map List.length).sum =
      ∑ i : Fin l, 3 * 2 ^ (l - (i.val + 1)) := by
    rw [sum_pair, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [MA, MB, List.length_flatMap]
    ring
  rw [hM, ← Finset.mul_sum]
  have := geom_fin l
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLA, hLC]
  omega

lemma TOT_depth : (mkLC (TOT m l M hml)).depth = 4 * l + 7 := by
  rw [mkLC_depth]
  simp [TOT, FWD_length]; ring

lemma TOT_size : (mkLC (TOT m l M hml)).size ≤ 4 * m + 8 * 2 ^ l + 1 := by
  refine le_trans (mkLC_size _) ?_
  simp only [TOT, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := FWD_size m l M hml
  simp only [OUTL, List.length_singleton]
  omega

lemma main_case (hm : 1 ≤ m) (hM : M < 2 ^ m) :
    ∃ a : ℕ, ∃ c : LayeredCircuit QuantumLTF.Membership.gatesRev (m + 1 + a),
      CleanlyComputes c (thresh m M) ∧
      (c.depth : ℝ) ≤ 21 * (1 + Real.logb 2 m) ∧ (c.size : ℝ) ≤ 21 * m ∧ (a : ℝ) ≤ 21 * m := by
  set l := Nat.clog 2 m with hl
  have hml : m ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) m
  have hlt := two_pow_clog_lt m hm
  rw [← hl] at hlt
  refine ⟨Fintype.card (Anc l), mkLC (TOT m l M hml), ?_, ?_, ?_, ?_⟩
  · intro x b
    rw [mkLC_unitary _ (TOT_ok m l M hml), act_permMat_ket]
    have e : threshIdx (a := Fintype.card (Anc l)) x b = asm x b (fun _ => false) := rfl
    rw [e, TOT_eval, root_val m l M hml hm hM]
    rfl
  · rw [TOT_depth]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm1
    have hll : (l : ℝ) ≤ Real.logb 2 m + 1 := by
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · rw [h0]; push_cast; linarith
      · have h1 : 2 ^ (l - 1) < m := by
          have : 2 * 2 ^ (l - 1) = 2 ^ l := by rw [← pow_succ']; congr 1; omega
          omega
        have h2 : ((l - 1 : ℕ) : ℝ) ≤ Real.logb 2 m := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
          rw [Real.rpow_natCast]
          exact_mod_cast h1.le
        have : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    push_cast
    nlinarith
  · have := TOT_size m l M hml
    have h2 : (mkLC (TOT m l M hml)).size ≤ 21 * m := by omega
    exact_mod_cast h2
  · have hc : Fintype.card (Anc l) = 2 * Fintype.card (Node l) := by
      simp [Anc, Fintype.card_prod]
    have h2 : Fintype.card (Anc l) ≤ 21 * m := by
      have := card_node (l := l)
      omega
    exact_mod_cast h2

end final

end L3

namespace L3

/-! ## Material for Theorem 8 -/

section t8base

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

include hml in
lemma root_val' (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) :
    vR m l M l x (true, root l) = thresh m M x := by
  have h1 : (root l).1.1.val = l := rfl
  have h2 : (root l).1.2.val = 0 := rfl
  simp only [vR, h1, h2, le_refl, if_true, LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  rw [hx, sum_testBit M _ hM]

/-- the comparator acts on assembled states by xor-ing the threshold into the output -/
lemma TOT_act (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) (b : Bool) :
    evalL (TOT m l M hml) (asm x b (fun _ => false)) = asm x (xor b (thresh m M x)) (fun _ => false) := by
  rw [TOT_eval, root_val' m l M hml hM]

end t8base

/-! ## Relabeling reversible gates along an injective wire map -/

section relabel

variable {n N : ℕ} (φ : Fin n → Fin N)

def RG.map : RG n → RG N
  | RG.x t => RG.x (φ t)
  | RG.cx c t => RG.cx (φ c) (φ t)
  | RG.ccx c₁ c₂ t => RG.ccx (φ c₁) (φ c₂) (φ t)

variable {φ}

lemma RG.map_targ (g : RG n) : (g.map φ).targ = φ g.targ := by cases g <;> rfl

lemma RG.map_ctrl (g : RG n) (z : Qubits N) : (g.map φ).ctrl z = g.ctrl (z ∘ φ) := by
  cases g <;> rfl

lemma RG.map_wires (g : RG n) : (g.map φ).wires = φ '' g.wires := by
  cases g <;> simp [RG.map, RG.wires, Set.image_insert_eq]

lemma RG.map_valid (hφ : Function.Injective φ) (g : RG n) (hg : g.Valid) : (g.map φ).Valid := by
  cases g with
  | x t => trivial
  | cx c t => exact fun h => hg (hφ h)
  | ccx c₁ c₂ t => exact ⟨fun h => hg.1 (hφ h), fun h => hg.2.1 (hφ h), fun h => hg.2.2 (hφ h)⟩

lemma RG.map_fn (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) :
    (g.map φ).fn z = fun w => if w = φ g.targ then xor (z w) (g.ctrl (z ∘ φ)) else z w := by
  funext w
  unfold RG.fn
  rw [RG.map_targ, RG.map_ctrl]
  by_cases hw : w = φ g.targ
  · subst hw; simp
  · rw [Function.update_of_ne hw, if_neg hw]

lemma RG.map_fn_comp (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) :
    (g.map φ).fn z ∘ φ = g.fn (z ∘ φ) := by
  funext w
  rw [Function.comp_apply, RG.map_fn hφ]
  unfold RG.fn
  by_cases hw : w = g.targ
  · subst hw; simp
  · simp only [Function.update_of_ne hw, Function.comp_apply]
    rw [if_neg (fun h => hw (hφ h))]

lemma RG.map_fn_off (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) (w : Fin N)
    (hw : w ∉ Set.range φ) : (g.map φ).fn z w = z w := by
  rw [RG.map_fn hφ]
  simp only
  rw [if_neg (fun h => hw ⟨_, h.symm⟩)]

lemma layerOK_map (hφ : Function.Injective φ) (gs : List (RG n)) (h : LayerOK gs) :
    LayerOK (gs.map (RG.map φ)) := by
  constructor
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact RG.map_valid hφ g' (h.1 g' hg')
  · rw [List.pairwise_map]
    refine h.2.imp ?_
    intro a b hab
    rw [RG.map_wires, RG.map_wires]
    exact (Set.disjoint_image_iff hφ).mpr hab

/-- relabeled layers -/
def mapL (ls : List (List (RG n))) : List (List (RG N)) := ls.map (fun gs => gs.map (RG.map φ))

lemma evalL_map_comp (hφ : Function.Injective φ) (ls : List (List (RG n))) (z : Qubits N) :
    evalL (mapL (φ := φ) ls) z ∘ φ = evalL ls (z ∘ φ) := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    have h1 : evalL (mapL (φ := φ) (gs :: ls)) z =
        evalL (mapL (φ := φ) ls) ((gs.map (RG.map φ)).foldl (fun z g => g.fn z) z) := rfl
    have h2 : evalL (gs :: ls) (z ∘ φ) = evalL ls (gs.foldl (fun z g => g.fn z) (z ∘ φ)) := rfl
    rw [h1, h2, ih]
    congr 1
    clear h1 h2 ih
    induction gs generalizing z with
    | nil => rfl
    | cons g gs ih2 =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih2, RG.map_fn_comp hφ]

lemma evalL_map_off (hφ : Function.Injective φ) (ls : List (List (RG n))) (z : Qubits N) (w : Fin N)
    (hw : w ∉ Set.range φ) : evalL (mapL (φ := φ) ls) z w = z w := by
  apply evalL_untouched
  intro gs hgs g hg hwg
  simp only [mapL, List.mem_map] at hgs
  obtain ⟨gs', _, rfl⟩ := hgs
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  rw [RG.map_wires] at hwg
  obtain ⟨u, _, hu⟩ := hwg
  exact hw ⟨u, hu⟩

lemma mapL_ok (hφ : Function.Injective φ) (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) :
    ∀ gs ∈ mapL (φ := φ) ls, LayerOK gs := by
  intro gs hgs
  simp only [mapL, List.mem_map] at hgs
  obtain ⟨gs', hgs', rfl⟩ := hgs
  exact layerOK_map hφ gs' (h gs' hgs')

lemma mapL_append (l₁ l₂ : List (List (RG n))) : mapL (φ := φ) (l₁ ++ l₂) = mapL (φ := φ) l₁ ++ mapL (φ := φ) l₂ := by
  simp [mapL]

lemma mapL_length (ls : List (List (RG n))) : (mapL (φ := φ) ls).length = ls.length := by
  simp [mapL]

lemma mapL_size (ls : List (List (RG n))) :
    ((mapL (φ := φ) ls).map List.length).sum = (ls.map List.length).sum := by
  simp [mapL, Function.comp_def]

end relabel

end L3

namespace L3

section gq

lemma toff_eq : RG.toffMat = gToffoliMat 2 := by
  ext y z
  simp only [RG.toffMat, gToffoliMat, Matrix.of_apply, Function.eq_update_iff]
  have hl : (Fin.last 2) = 2 := rfl
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hl, h2]
      congr 1
      simp only [Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
      cases z 0 <;> cases z 1 <;> rfl
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd rfl hi
  · rintro ⟨h2, hrest⟩
    refine ⟨hrest 0 (by decide), hrest 1 (by decide), ?_⟩
    rw [hl] at h2
    rw [h2]
    congr 1
    simp only [Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    cases z 0 <;> cases z 1 <;> rfl

lemma rev_sub_q : QuantumLTF.Membership.gatesRev ⊆ gqncGateSet := by
  intro g hg
  simp only [QuantumLTF.Membership.gatesRev, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gqncGateSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hg with rfl | rfl | rfl
  · right; left; rfl
  · right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; right
    show (⟨3, Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then (1 : ℂ) else 0⟩ : Gate) =
      gToffoli 2
    unfold gToffoli
    congr 1
    exact toff_eq

variable {n : ℕ}

def convApp (g : GateApp QuantumLTF.Membership.gatesRev n) : GateApp gqncGateSet n :=
  ⟨g.gate, rev_sub_q g.mem, g.wires⟩

def convLayer (L : Layer QuantumLTF.Membership.gatesRev n) : Layer gqncGateSet n :=
  ⟨L.gates.map convApp, by rw [List.pairwise_map]; exact L.disjoint⟩

def convLC (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) : LayeredCircuit gqncGateSet n :=
  c.map convLayer

lemma convLC_unitary (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).unitary = c.unitary := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit Circuit.unitary convLC
  congr 2
  simp only [List.map_map, Function.comp_def, convLayer, convApp, List.map_flatten]

lemma convLC_depth (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).depth = c.depth := by simp [convLC, LayeredCircuit.depth]

lemma convLC_size (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).size = c.size := by
  simp [convLC, LayeredCircuit.size, convLayer, Function.comp_def]

lemma lc_unitary_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.unitary (c₁ ++ c₂) = c₂.unitary * c₁.unitary := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit Circuit.unitary
  simp [List.map_append, List.flatten_append, List.reverse_append, List.prod_append]

lemma lc_depth_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.depth (c₁ ++ c₂) = c₁.depth + c₂.depth := by
  simp [LayeredCircuit.depth]

lemma lc_size_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.size (c₁ ++ c₂) = c₁.size + c₂.size := by
  simp [LayeredCircuit.size]

/-- a single-qubit gate of the set on wire `w` -/
def mk1 (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ gqncGateSet) (w : Fin n) :
    GateApp gqncGateSet n :=
  ⟨Gate.ofMatrix1 M, hM, ⟨![w], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

/-- a two-qubit gate of the set on wires `c, t` -/
def mk2 (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) : GateApp gqncGateSet n :=
  ⟨Gate.ofMatrix2 M, hM, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

lemma mk1_range (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ gqncGateSet) (w : Fin n) :
    Set.range (mk1 M hM w).wires = {w} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![w] : Fin 1 → Fin n) b = w := fun b => Matrix.cons_val_fin_one w ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma mk2_range (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) : Set.range (mk2 M hM c t h).wires = {c, t} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma mk1_diag (d : Bool → ℂ) (hM : Gate.ofMatrix1 (Matrix.diagonal d) ∈ gqncGateSet) (w : Fin n) :
    embedOp (mk1 (Matrix.diagonal d) hM w).gate.mat (mk1 (Matrix.diagonal d) hM w).wires =
      Matrix.diagonal (fun z => d (z w)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1 (Matrix.diagonal d) hM w).wires → y a = z a then
      Matrix.diagonal d (y w) (z w) else 0) = Matrix.diagonal (fun z => d (z w)) y z
  simp only [mk1_range, Set.mem_singleton_iff, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = w → y a = z a
    · rw [if_pos h1]
      have : y w ≠ z w := by
        intro h2; apply hyz; funext a; by_cases ha : a = w
        · rw [ha]; exact h2
        · exact h1 a ha
      simp [this]
    · rw [if_neg h1]

lemma mk2_diag (d : Bool × Bool → ℂ) (hM : Gate.ofMatrix2 (Matrix.diagonal d) ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2 (Matrix.diagonal d) hM c t h).gate.mat (mk2 (Matrix.diagonal d) hM c t h).wires =
      Matrix.diagonal (fun z => d (z c, z t)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk2 (Matrix.diagonal d) hM c t h).wires → y a = z a then
      Matrix.diagonal d (y c, y t) (z c, z t) else 0) = Matrix.diagonal (fun z => d (z c, z t)) y z
  simp only [mk2_range, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
    · rw [if_pos h1]
      have : (y c, y t) ≠ (z c, z t) := by
        intro h2
        simp only [Prod.mk.injEq] at h2
        apply hyz; funext a
        by_cases hac : a = c
        · rw [hac]; exact h2.1
        · by_cases hat : a = t
          · rw [hat]; exact h2.2
          · exact h1 a ⟨hac, hat⟩
      simp [this]
    · rw [if_neg h1]

open Classical in
/-- a layer from gate applications (empty if they overlap) -/
noncomputable def mkLayerQ (gs : List (GateApp gqncGateSet n)) : Layer gqncGateSet n :=
  if h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) then ⟨gs, h⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayerQ_gates (gs : List (GateApp gqncGateSet n))
    (h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) :
    (mkLayerQ gs).gates = gs := by
  unfold mkLayerQ; rw [dif_pos h]

lemma single_layer_unitary (L : Layer gqncGateSet n) :
    LayeredCircuit.unitary [L] = Circuit.unitary L.gates := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit
  simp

end gq

end L3

namespace L3

section layout

variable (m l : ℕ)

/-- ancilla labels of Theorem 8: address bits, four indicators, four comparator registers -/
abbrev AncT := Fin m ⊕ Fin 4 ⊕ (Fin 4 × (Unit ⊕ Anc l))

noncomputable instance instDecAncT : DecidableEq (AncT m l) := Classical.decEq _

abbrev aT := Fintype.card (AncT m l)

noncomputable def eT : AncT m l ≃ Fin (aT m l) := Fintype.equivFin (AncT m l)

def sysW : Fin (1 + aT m l) := Fin.castAdd _ (0 : Fin 1)

noncomputable def ancT (q : AncT m l) : Fin (1 + aT m l) := Fin.natAdd 1 (eT m l q)

noncomputable def asmT (s : Bool) (v : AncT m l → Bool) : Qubits (1 + aT m l) :=
  Fin.append (fun _ : Fin 1 => s) (fun k => v ((eT m l).symm k))

variable {m l}

lemma asmT_sys (s : Bool) (v : AncT m l → Bool) : asmT m l s v (sysW m l) = s := by
  simp [asmT, sysW, Fin.append_left]

lemma asmT_anc (s : Bool) (v : AncT m l → Bool) (q : AncT m l) : asmT m l s v (ancT m l q) = v q := by
  simp [asmT, ancT, Fin.append_right]

lemma ancT_inj {q q' : AncT m l} (h : ancT m l q = ancT m l q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancT, Fin.val_natAdd] at this
  exact (eT m l).injective (Fin.ext (by omega))

@[simp] lemma ancT_eq_iff (q q' : AncT m l) : ancT m l q = ancT m l q' ↔ q = q' :=
  ⟨ancT_inj, fun h => h ▸ rfl⟩

lemma sys_ne_anc (q : AncT m l) : sysW m l ≠ ancT m l q := by
  intro h; have := congrArg Fin.val h; simp [sysW, ancT] at this; omega

@[simp] lemma sys_eq_anc (q : AncT m l) : sysW m l = ancT m l q ↔ False := ⟨sys_ne_anc q, False.elim⟩
@[simp] lemma anc_eq_sys (q : AncT m l) : ancT m l q = sysW m l ↔ False :=
  ⟨fun h => sys_ne_anc q h.symm, False.elim⟩

lemma wireT_cases (w : Fin (1 + aT m l)) : w = sysW m l ∨ ∃ q, w = ancT m l q := by
  refine Fin.addCases (fun o => ?_) (fun k => ?_) w
  · left; have : o = 0 := Subsingleton.elim _ _; subst this; rfl
  · right; exact ⟨(eT m l).symm k, by simp [ancT]⟩

lemma stateT_eq (z : Qubits (1 + aT m l)) (s : Bool) (v : AncT m l → Bool)
    (hs : z (sysW m l) = s) (hv : ∀ q, z (ancT m l q) = v q) : z = asmT m l s v := by
  funext w
  rcases wireT_cases w with rfl | ⟨q, rfl⟩
  · rw [asmT_sys, hs]
  · rw [asmT_anc, hv]

/-- named ancillas -/
noncomputable def addrW (j : Fin m) : Fin (1 + aT m l) := ancT m l (Sum.inl j)
noncomputable def indW (j : Fin 4) : Fin (1 + aT m l) := ancT m l (Sum.inr (Sum.inl j))
noncomputable def outK (k : Fin 4) : Fin (1 + aT m l) := ancT m l (Sum.inr (Sum.inr (k, Sum.inl ())))
noncomputable def wsK (k : Fin 4) (q : Anc l) : Fin (1 + aT m l) :=
  ancT m l (Sum.inr (Sum.inr (k, Sum.inr q)))

/-- the wire map of comparator `k` -/
noncomputable def phiK (k : Fin 4) (u : Fin (NW m l)) : Fin (1 + aT m l) :=
  if h : u.val < m then addrW ⟨u.val, h⟩
  else if h2 : u.val = m then outK k
  else wsK k ((eA l).symm ⟨u.val - (m + 1), by
    have hu : u.val < m + 1 + Fintype.card (Anc l) := u.isLt
    omega⟩)

lemma phiK_in (k : Fin 4) (j : Fin m) : phiK k (inW m l j) = addrW j := by
  unfold phiK
  rw [dif_pos (show (inW m l j).val < m by rw [inW_val]; exact j.isLt)]
  rfl

lemma phiK_out (k : Fin 4) : phiK k (outW m l) = outK k := by
  unfold phiK
  rw [dif_neg (show ¬ (outW m l).val < m by rw [outW_val]; omega),
    dif_pos (show (outW m l).val = m from outW_val)]

lemma phiK_anc (k : Fin 4) (q : Anc l) : phiK k (ancW m l q) = wsK k q := by
  unfold phiK
  rw [dif_neg (show ¬ (ancW m l q).val < m by rw [ancW_val]; omega),
    dif_neg (show ¬ (ancW m l q).val = m by rw [ancW_val]; omega)]
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [ancW_val]

lemma phiK_inj (k : Fin 4) : Function.Injective (phiK (m := m) (l := l) k) := by
  intro u v huv
  rcases wire_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩ <;>
    rcases wire_cases v with ⟨j', rfl⟩ | rfl | ⟨q', rfl⟩ <;>
    simp only [phiK_in, phiK_out, phiK_anc, addrW, outK, wsK, ancT_eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at huv <;>
    first | rfl | (subst huv; rfl) | (obtain ⟨-, rfl⟩ := huv; rfl) | exact absurd huv (by simp)

lemma comp_phiK (k : Fin 4) (s : Bool) (v : AncT m l → Bool) :
    asmT m l s v ∘ phiK k = asm (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun q => v (Sum.inr (Sum.inr (k, Sum.inr q)))) := by
  apply state_eq
  · intro j; simp [phiK_in, addrW, asmT_anc]
  · simp [phiK_out, outK, asmT_anc]
  · intro q; simp [phiK_anc, wsK, asmT_anc]

lemma phiK_range (k : Fin 4) (w : Fin (1 + aT m l)) :
    w ∈ Set.range (phiK (m := m) (l := l) k) ↔
      (∃ j, w = addrW j) ∨ w = outK k ∨ ∃ q, w = wsK k q := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases wire_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
    · left; exact ⟨j, phiK_in k j⟩
    · right; left; exact phiK_out k
    · right; right; exact ⟨q, phiK_anc k q⟩
  · rintro (⟨j, rfl⟩ | rfl | ⟨q, rfl⟩)
    · exact ⟨_, phiK_in k j⟩
    · exact ⟨_, phiK_out k⟩
    · exact ⟨_, phiK_anc k q⟩

end layout

end L3

namespace L3

section classical

variable (m l : ℕ) (hml : m ≤ 2 ^ l)

/-- comparator `k` with threshold `M` on the Theorem 8 register -/
noncomputable def CMP (k : Fin 4) (M : ℕ) : List (List (RG (1 + aT m l))) :=
  mapL (φ := phiK (m := m) (l := l) k) (TOT m l M hml)

lemma CMP_ok (k : Fin 4) (M : ℕ) : ∀ gs ∈ CMP m l hml k M, LayerOK gs :=
  mapL_ok (phiK_inj k) _ (TOT_ok m l M hml)

variable {m l}

/-- one comparator on a register whose workspace is clean -/
lemma CMP_act (k : Fin 4) (M : ℕ) (hM : M < 2 ^ (2 ^ l)) (s : Bool) (v : AncT m l → Bool)
    (hws : ∀ q, v (Sum.inr (Sum.inr (k, Sum.inr q))) = false) :
    evalL (CMP m l hml k M) (asmT m l s v) =
      asmT m l s (Function.update v (Sum.inr (Sum.inr (k, Sum.inl ())))
        (xor (v (Sum.inr (Sum.inr (k, Sum.inl ())))) (thresh m M (fun j => v (Sum.inl j))))) := by
  have hcomp : asmT m l s v ∘ phiK k = asm (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun _ => false) := by
    rw [comp_phiK]; congr 1; funext q; exact hws q
  have hev : evalL (CMP m l hml k M) (asmT m l s v) ∘ phiK k =
      asm (fun j => v (Sum.inl j)) (xor (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
        (thresh m M (fun j => v (Sum.inl j)))) (fun _ => false) := by
    unfold CMP
    rw [evalL_map_comp (phiK_inj k), hcomp, TOT_act m l M hml hM]
  apply stateT_eq
  · rw [CMP, evalL_map_off (phiK_inj k)]
    · exact asmT_sys s v
    · rw [phiK_range]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK] at *
  · intro q
    rcases q with j | e | ⟨kk, u⟩
    · have := congrFun hev (inW m l j)
      simp only [Function.comp_apply, phiK_in, asm_in] at this
      rw [show ancT m l (Sum.inl j) = addrW j from rfl, this, Function.update_apply, if_neg (by simp)]
    · rw [CMP, evalL_map_off (phiK_inj k), asmT_anc, Function.update_apply, if_neg (by simp)]
      rw [phiK_range]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK] at *
    · by_cases hk : kk = k
      · subst hk
        rcases u with ⟨⟩ | q
        · have := congrFun hev (outW m l)
          simp only [Function.comp_apply, phiK_out, asm_out] at this
          rw [show ancT m l (Sum.inr (Sum.inr (kk, Sum.inl ()))) = outK kk from rfl, this,
            Function.update_self]
        · have := congrFun hev (ancW m l q)
          simp only [Function.comp_apply, phiK_anc, asm_anc] at this
          rw [show ancT m l (Sum.inr (Sum.inr (kk, Sum.inr q))) = wsK kk q from rfl, this,
            Function.update_apply, if_neg (by simp), hws q]
      · rw [CMP, evalL_map_off (phiK_inj k), asmT_anc, Function.update_apply, if_neg (by simp [hk])]
        rw [phiK_range]
        rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK, hk] at *

end classical

end L3

namespace L3

section classical2

variable {m l : ℕ}

/-- the two indicator layers -/
noncomputable def IND1 : List (RG (1 + aT m l)) :=
  [RG.cx (outK 0) (indW 0), RG.cx (outK 1) (indW 1), RG.cx (outK 2) (indW 2), RG.x (indW 3)]

noncomputable def IND2 : List (RG (1 + aT m l)) :=
  [RG.cx (outK 0) (indW 1), RG.cx (outK 1) (indW 2), RG.cx (outK 2) (indW 3)]

lemma IND1_ok : LayerOK (IND1 (m := m) (l := l)) := by
  constructor
  · intro g hg
    simp only [IND1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [RG.Valid, outK, indW]
  · simp only [IND1, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, RG.wires]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [Set.disjoint_left, outK, indW, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      decide

lemma IND2_ok : LayerOK (IND2 (m := m) (l := l)) := by
  constructor
  · intro g hg
    simp only [IND2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [RG.Valid, outK, indW]
  · simp only [IND2, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, RG.wires]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp [Set.disjoint_left, outK, indW, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      decide

/-- the clean input with address `x` -/
def vC (x : Fin m → Bool) : AncT m l → Bool := Sum.elim x (fun _ => false)

/-- ancillas after computing thresholds and indicators -/
def vL (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) =>
      if e = 0 then t₀ else if e = 1 then xor t₁ t₀ else if e = 2 then xor t₂ t₁ else !t₂
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

/-- ancillas after the three comparators -/
def vT (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

variable (hml : m ≤ 2 ^ l)

/-- the classical part `L` -/
noncomputable def LL (M₀ M₁ M₂ : ℕ) : List (List (RG (1 + aT m l))) :=
  CMP m l hml 0 M₀ ++ CMP m l hml 1 M₁ ++ CMP m l hml 2 M₂ ++ [IND1, IND2]

lemma LL_ok (M₀ M₁ M₂ : ℕ) : ∀ gs ∈ LL hml M₀ M₁ M₂, LayerOK gs := by
  intro gs hgs
  simp only [LL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with ((h | h) | h) | rfl | rfl
  · exact CMP_ok m l hml 0 M₀ gs h
  · exact CMP_ok m l hml 1 M₁ gs h
  · exact CMP_ok m l hml 2 M₂ gs h
  · exact IND1_ok
  · exact IND2_ok

lemma cmps_act (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    evalL (CMP m l hml 0 M₀ ++ CMP m l hml 1 M₁ ++ CMP m l hml 2 M₂) (asmT m l s (vC x)) =
      asmT m l s (vT (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  rw [evalL_append, evalL_append]
  rw [CMP_act hml 0 M₀ h₀ s (vC x) (fun q => rfl)]
  rw [CMP_act hml 1 M₁ h₁ s _ (fun q => by simp [Function.update_apply, vC])]
  rw [CMP_act hml 2 M₂ h₂ s _ (fun q => by simp [Function.update_apply, vC])]
  congr 1
  funext q
  rcases q with j | e | ⟨k, u⟩
  · simp [Function.update_apply, vC, vT]
  · simp [Function.update_apply, vC, vT]
  · rcases u with ⟨⟩ | q
    · fin_cases k <;> simp [Function.update_apply, vC, vT]
    · simp [Function.update_apply, vC, vT]

/-- ancillas after the first indicator layer -/
def vI1 (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) => if e = 0 then t₀ else if e = 1 then t₁ else if e = 2 then t₂ else true
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

lemma ind1_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND1.foldl (fun z g => g.fn z) (asmT m l s (vT t₀ t₁ t₂ x)) = asmT m l s (vI1 t₀ t₁ t₂ x) := by
  apply stateT_eq
  · rw [fold_layer _ IND1_ok]
    simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_sys]
  · intro q
    rw [fold_layer _ IND1_ok]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
    · fin_cases e <;> simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
      · simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]

lemma ind2_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND2.foldl (fun z g => g.fn z) (asmT m l s (vI1 t₀ t₁ t₂ x)) = asmT m l s (vL t₀ t₁ t₂ x) := by
  apply stateT_eq
  · rw [fold_layer _ IND2_ok]
    simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_sys]
  · intro q
    rw [fold_layer _ IND2_ok]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]
    · fin_cases e <;> simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL] <;>
        cases t₀ <;> cases t₁ <;> cases t₂ <;> rfl
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]
      · simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]

lemma ind_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    evalL [IND1, IND2] (asmT m l s (vT t₀ t₁ t₂ x)) = asmT m l s (vL t₀ t₁ t₂ x) := by
  show IND2.foldl (fun z g => g.fn z) (IND1.foldl (fun z g => g.fn z) (asmT m l s (vT t₀ t₁ t₂ x))) = _
  rw [ind1_act, ind2_act]

lemma LL_act (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    evalL (LL hml M₀ M₁ M₂) (asmT m l s (vC x)) =
      asmT m l s (vL (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  unfold LL
  rw [evalL_append, cmps_act hml M₀ M₁ M₂ h₀ h₁ h₂, ind_act]

end classical2

end L3

namespace L3

section quantum

variable {m l : ℕ}

lemma memZ : Gate.ofMatrix1 pauliZ ∈ gqncGateSet := by simp [gqncGateSet]
lemma memS : Gate.ofMatrix1 phaseS ∈ gqncGateSet := by simp [gqncGateSet]
lemma memSdg : Gate.ofMatrix1 phaseSdg ∈ gqncGateSet := by simp [gqncGateSet]
lemma memCZ : Gate.ofMatrix2 cz ∈ gqncGateSet := by simp [gqncGateSet]
lemma memH : Gate.ofMatrix1 hadamard ∈ gqncGateSet := by simp [gqncGateSet]

/-- phase functions of the diagonal gates -/
def phZ (b : Bool) : ℂ := if b then -1 else 1
def phS (b : Bool) : ℂ := if b then Complex.I else 1
def phSdg (b : Bool) : ℂ := if b then -Complex.I else 1
def phCZ (p : Bool × Bool) : ℂ := if p.1 && p.2 then -1 else 1

lemma embZ {n : ℕ} (w : Fin n) : embedOp (mk1 pauliZ memZ w).gate.mat (mk1 pauliZ memZ w).wires =
    Matrix.diagonal (fun z => phZ (z w)) := mk1_diag (fun b => if b then -1 else 1) memZ w
lemma embS {n : ℕ} (w : Fin n) : embedOp (mk1 phaseS memS w).gate.mat (mk1 phaseS memS w).wires =
    Matrix.diagonal (fun z => phS (z w)) := mk1_diag (fun b => if b then Complex.I else 1) memS w
lemma embSdg {n : ℕ} (w : Fin n) : embedOp (mk1 phaseSdg memSdg w).gate.mat (mk1 phaseSdg memSdg w).wires =
    Matrix.diagonal (fun z => phSdg (z w)) := mk1_diag (fun b => if b then -Complex.I else 1) memSdg w
lemma embCZ {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2 cz memCZ c t h).gate.mat (mk2 cz memCZ c t h).wires =
    Matrix.diagonal (fun z => phCZ (z c, z t)) := mk2_diag (fun p => if p.1 && p.2 then -1 else 1) memCZ c t h

lemma indW_ne (a b : Fin 4) (h : a ≠ b) : indW (m := m) (l := l) a ≠ indW b := by
  simp [indW, h]

lemma indW_ne_sys (a : Fin 4) : indW (m := m) (l := l) a ≠ sysW m l := by
  simp [indW]

noncomputable def SEL1 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk1 pauliZ memZ (indW 1), mk1 phaseSdg memSdg (indW 2), mk1 phaseS memS (indW 3)]
noncomputable def SEL1d : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk1 pauliZ memZ (indW 1), mk1 phaseS memS (indW 2), mk1 phaseSdg memSdg (indW 3)]
noncomputable def SEL2 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk2 cz memCZ (indW 2) (sysW m l) (indW_ne_sys 2)]
noncomputable def SEL3 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk2 cz memCZ (indW 3) (sysW m l) (indW_ne_sys 3)]

lemma pw3 {n : ℕ} (M₁ M₂ M₃ : Matrix Bool Bool ℂ) (h₁ : Gate.ofMatrix1 M₁ ∈ gqncGateSet)
    (h₂ : Gate.ofMatrix1 M₂ ∈ gqncGateSet) (h₃ : Gate.ofMatrix1 M₃ ∈ gqncGateSet) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [mk1 M₁ h₁ a, mk1 M₂ h₂ b, mk1 M₃ h₃ c].Pairwise
      (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, mk1_range, Set.disjoint_singleton]
  refine ⟨⟨hab, hac⟩, hbc, ?_⟩
  intro _ h; exact h.elim

/-- the phase of `SELECT` on a basis state -/
noncomputable def selPh (z : Qubits (1 + aT m l)) : ℂ :=
  phZ (z (indW 1)) * phSdg (z (indW 2)) * phS (z (indW 3)) *
    phCZ (z (indW 2), z (sysW m l)) * phCZ (z (indW 3), z (sysW m l))

noncomputable def selPhd (z : Qubits (1 + aT m l)) : ℂ :=
  phZ (z (indW 1)) * phS (z (indW 2)) * phSdg (z (indW 3)) *
    phCZ (z (indW 2), z (sysW m l)) * phCZ (z (indW 3), z (sysW m l))

lemma sel_unitary : LayeredCircuit.unitary [SEL1 (m := m) (l := l), SEL2, SEL3] =
    Matrix.diagonal (selPh (m := m) (l := l)) := by
  have e : ([SEL1 (m := m) (l := l), SEL2, SEL3] : LayeredCircuit gqncGateSet (1 + aT m l)) =
      [SEL1] ++ [SEL2] ++ [SEL3] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitary, single_layer_unitary,
    single_layer_unitary]
  unfold SEL1 SEL2 SEL3
  rw [mkLayerQ_gates _ (pw3 _ _ _ _ _ _ _ _ _ (indW_ne 1 2 (by decide)) (indW_ne 1 3 (by decide))
      (indW_ne 2 3 (by decide))),
    mkLayerQ_gates _ (by simp), mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZ, embSdg, embS, embCZ, embCZ]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPh]
  ring

lemma seld_unitary : LayeredCircuit.unitary [SEL3 (m := m) (l := l), SEL2, SEL1d] =
    Matrix.diagonal (selPhd (m := m) (l := l)) := by
  have e : ([SEL3 (m := m) (l := l), SEL2, SEL1d] : LayeredCircuit gqncGateSet (1 + aT m l)) =
      [SEL3] ++ [SEL2] ++ [SEL1d] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitary, single_layer_unitary,
    single_layer_unitary]
  unfold SEL1d SEL2 SEL3
  rw [mkLayerQ_gates _ (pw3 _ _ _ _ _ _ _ _ _ (indW_ne 1 2 (by decide)) (indW_ne 1 3 (by decide))
      (indW_ne 2 3 (by decide))),
    mkLayerQ_gates _ (by simp), mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZ, embSdg, embS, embCZ, embCZ]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPhd]
  ring

end quantum

end L3

namespace L3

section hadamard

variable {n : ℕ}

/-- the product of Hadamards on the wires `ws` -/
noncomputable def hadProd (ws : List (Fin n)) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if ∀ w, w ∉ ws → y w = z w then (ws.map (fun w => hadamard (y w) (z w))).prod
    else 0

lemma embH (w : Fin n) : embedOp (mk1 hadamard memH w).gate.mat (mk1 hadamard memH w).wires =
    Matrix.of fun y z => if ∀ a, a ≠ w → y a = z a then hadamard (y w) (z w) else 0 := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1 hadamard memH w).wires → y a = z a then
      hadamard (y w) (z w) else 0) = _
  simp only [mk1_range, Set.mem_singleton_iff, Matrix.of_apply]

lemma hadProd_cons (w : Fin n) (ws : List (Fin n)) (hw : w ∉ ws) :
    hadProd ws * embedOp (mk1 hadamard memH w).gate.mat (mk1 hadamard memH w).wires =
      hadProd (w :: ws) := by
  rw [embH]
  ext y z
  simp only [Matrix.mul_apply, hadProd, Matrix.of_apply]
  -- only `u = update z w b` contribute
  have hsum : ∀ u : Qubits n, ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod
      else 0) * (if ∀ a, a ≠ w → u a = z a then hadamard (u w) (z w) else 0)) =
      if u = Function.update z w (u w) then
        ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod else 0) *
          hadamard (u w) (z w)) else 0 := by
    intro u
    by_cases hu : u = Function.update z w (u w)
    · have hc : ∀ a, a ≠ w → u a = z a := by
        intro a ha
        rw [hu, Function.update_of_ne ha]
      rw [if_pos hu, if_pos hc]
    · have hc : ¬ ∀ a, a ≠ w → u a = z a := by
        intro h
        apply hu
        funext a
        by_cases ha : a = w
        · subst ha; simp
        · rw [Function.update_of_ne ha]; exact h a ha
      rw [if_neg hu, if_neg hc, mul_zero]
  simp only [hsum]
  rw [← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun u : Qubits n => u = Function.update z w (u w)) =
      Finset.univ.image (fun b : Bool => Function.update z w b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨u w, h.symm⟩
    · rintro ⟨b, rfl⟩; simp
  rw [hfil, Finset.sum_image (fun b _ b' _ h => by
    have := congrFun h w; simpa using this)]
  rw [Fintype.sum_bool]
  simp only [Function.update_self]
  -- the term with `b = y w` survives
  have hy : ∀ b : Bool, (∀ a, a ∉ ws → y a = Function.update z w b a) ↔
      (∀ a, a ∉ ws → a ≠ w → y a = z a) ∧ y w = b := by
    intro b
    constructor
    · intro h
      refine ⟨fun a ha haw => ?_, ?_⟩
      · have := h a ha; rwa [Function.update_of_ne haw] at this
      · have := h w hw; simpa using this
    · rintro ⟨h1, h2⟩ a ha
      by_cases haw : a = w
      · subst haw; simpa using h2
      · rw [Function.update_of_ne haw]; exact h1 a ha haw
  have hmap : ∀ b : Bool, (ws.map (fun a => hadamard (y a) (Function.update z w b a))) =
      ws.map (fun a => hadamard (y a) (z a)) := by
    intro b
    apply List.map_congr_left
    intro a ha
    have : a ≠ w := fun h => hw (h ▸ ha)
    rw [Function.update_of_ne this]
  simp only [hmap]
  have hcond : (∀ a, a ∉ w :: ws → y a = z a) ↔ (∀ a, a ∉ ws → a ≠ w → y a = z a) := by
    simp only [List.mem_cons, not_or]
    constructor
    · intro h a ha haw; exact h a ⟨haw, ha⟩
    · intro h a ha; exact h a ha.2 ha.1
  rw [List.map_cons, List.prod_cons]
  by_cases h1 : ∀ a, a ∉ ws → a ≠ w → y a = z a
  · rw [if_pos (hcond.mpr h1)]
    cases hyw : y w
    · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => by
        have := ((hy true).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this
      have hF : (∀ a, a ∉ ws → y a = Function.update z w false a) := (hy false).mpr ⟨h1, hyw⟩
      rw [if_neg hT, if_pos hF]
      ring
    · have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => by
        have := ((hy false).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this.symm
      have hT : (∀ a, a ∉ ws → y a = Function.update z w true a) := (hy true).mpr ⟨h1, hyw⟩
      rw [if_pos hT, if_neg hF]
      ring
  · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => h1 ((hy true).mp h).1
    have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => h1 ((hy false).mp h).1
    rw [if_neg (fun h => h1 (hcond.mp h)), if_neg hT, if_neg hF]
    ring

lemma hadProd_nil : hadProd ([] : List (Fin n)) = 1 := by
  ext y z
  simp only [hadProd, Matrix.of_apply, List.not_mem_nil, not_false_eq_true, forall_const,
    List.map_nil, List.prod_nil, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (fun h' => h (funext h')), if_neg h]

lemma hadLayer_unitary (ws : List (Fin n)) (hnd : ws.Nodup) :
    Circuit.unitary (ws.map (fun w => mk1 hadamard memH w)) = hadProd ws.reverse := by
  unfold Circuit.unitary
  induction ws with
  | nil => simp [hadProd_nil]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.map_map]
    rw [List.map_map] at ih
    rw [ih hnd.2]
    have := hadProd_cons w ws.reverse (by simpa using hnd.1)
    rw [this]
    -- `hadProd` does not depend on the order of the wires
    ext y z
    simp only [hadProd, Matrix.of_apply, List.mem_cons, List.mem_reverse, List.mem_append,
      List.mem_singleton, List.map_cons, List.map_append, List.map_reverse, List.prod_cons,
      List.prod_append, List.prod_reverse, List.map_nil, List.prod_nil, List.prod_singleton]
    by_cases h : ∀ a, ¬(a = w ∨ a ∈ ws) → y a = z a
    · rw [if_pos (by intro a ha; exact h a (by tauto)), if_pos (by intro a ha; exact h a (by tauto))]
      ring
    · rw [if_neg (by intro h'; exact h (fun a ha => h' a (by tauto))),
        if_neg (by intro h'; exact h (fun a ha => h' a (by tauto)))]

end hadamard

end L3

namespace L3

section intertw

variable {m l : ℕ}

/-- the clean basis state with address `x` and system bit `s` -/
noncomputable def emb (p : Qubits m × Bool) : Qubits (1 + aT m l) := asmT m l p.2 (vC p.1)

lemma emb_inj : Function.Injective (emb (m := m) (l := l)) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  have hs : s = s' := by
    have := congrFun h (sysW m l); simpa [emb, asmT_sys] using this
  have hx : x = x' := by
    funext j
    have := congrFun h (ancT m l (Sum.inl j)); simpa [emb, asmT_anc, vC] using this
  rw [hs, hx]

/-- the isometry onto clean states -/
noncomputable def Emat : Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ :=
  Matrix.of fun y p => if y = emb p then 1 else 0

/-- `U * E` and `E * B`, defined with variable factors so that the matrix product instance is fixed -/
noncomputable def UE (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) :
    Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ := U * Emat (m := m) (l := l)

noncomputable def EB (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) :
    Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ := Emat (m := m) (l := l) * B

lemma mul_Emat_apply (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) y p :
    UE U y p = U y (emb p) := by
  simp [UE, Matrix.mul_apply, Emat]

lemma UE_mul (U₁ U₂ : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ)
    (B₁ B₂ : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (h₁ : UE U₁ = EB B₁) (h₂ : UE U₂ = EB B₂) :
    UE (U₁ * U₂) = EB (B₁ * B₂) := by
  unfold UE EB at *
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]

lemma Emat_mul_apply (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aT m l)) p :
    EB (l := l) B y p = if h : ∃ p', y = emb p' then B (Classical.choose h) p else 0 := by
  simp only [EB, Matrix.mul_apply, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h)]
    · intro b _ hb
      rw [if_neg]
      intro hy
      exact hb (emb_inj (hy.symm.trans (Classical.choose_spec h)))
    · simp
  · apply Finset.sum_eq_zero
    intro p' _
    rw [if_neg (fun hy => h ⟨p', hy⟩)]

lemma Emat_mul_emb (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (p' p : Qubits m × Bool) :
    EB (l := l) B (emb p') p = B p' p := by
  rw [Emat_mul_apply, dif_pos ⟨p', rfl⟩]
  congr
  exact (emb_inj (Classical.choose_spec (⟨p', rfl⟩ : ∃ p'', emb (l := l) p' = emb p''))).symm

lemma Emat_mul_off (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aT m l)) p
    (hy : ∀ p', y ≠ emb p') : EB (l := l) B y p = 0 := by
  rw [Emat_mul_apply, dif_neg (fun ⟨p', h⟩ => hy p' h)]

/-- a diagonal-on-clean-states operator -/
lemma intertw_diag (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) (d : Qubits m × Bool → ℂ)
    (hU : ∀ y p, U y (emb p) = if y = emb p then d p else 0) :
    UE U = EB (l := l) (Matrix.diagonal d) := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_apply, hU]
  by_cases h : ∃ p', y = emb p'
  · obtain ⟨p', rfl⟩ := h
    refine Eq.trans ?_ (Emat_mul_emb (l := l) (Matrix.diagonal d) p' p).symm
    rw [Matrix.diagonal_apply]
    by_cases hp : p' = p
    · subst hp; simp
    · rw [if_neg (fun h => hp (emb_inj h)), if_neg hp]
  · rw [if_neg (fun h' => h ⟨p, h'⟩)]
    exact (Emat_mul_off (l := l) _ y p (fun p' h' => h ⟨p', h'⟩)).symm

/-- the Hadamard transform on the address register -/
noncomputable def HAA : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.of fun p' p => if p'.2 = p.2 then ∏ j, hadamard (p'.1 j) (p.1 j) else 0

noncomputable def addrList : List (Fin (1 + aT m l)) := (List.finRange m).map addrW

lemma addrList_nodup : (addrList (m := m) (l := l)).Nodup := by
  unfold addrList
  apply List.Nodup.map _ (List.nodup_finRange m)
  intro a b h
  simpa [addrW] using h

lemma mem_addrList (w : Fin (1 + aT m l)) : w ∈ (addrList (m := m) (l := l)).reverse ↔ ∃ j, w = addrW j := by
  simp [addrList, eq_comm]

lemma emb_eq_iff_off (y : Qubits (1 + aT m l)) (p : Qubits m × Bool) :
    (∀ w, w ∉ (addrList (m := m) (l := l)).reverse → y w = emb p w) ↔
      y = emb (fun j => y (addrW j), p.2) := by
  constructor
  · intro h
    apply stateT_eq
    · rw [h _ (by rw [mem_addrList]; rintro ⟨j, hj⟩; simp [addrW] at hj)]
      simp [emb, asmT_sys]
    · intro q
      rcases q with j | q
      · rfl
      · rw [h _ (by rw [mem_addrList]; rintro ⟨j, hj⟩; simp [addrW] at hj)]
        simp [emb, asmT_anc, vC]
  · intro h w hw
    rw [mem_addrList] at hw
    rcases wireT_cases w with rfl | ⟨q, rfl⟩
    · rw [h]; simp [emb, asmT_sys]
    · rcases q with j | q
      · exact absurd ⟨j, rfl⟩ hw
      · rw [h]; simp [emb, asmT_anc, vC]

lemma HA_intertw : UE (hadProd (addrList (m := m) (l := l)).reverse) = EB (l := l) HAA := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_apply]
  simp only [hadProd, Matrix.of_apply]
  by_cases h : ∀ w, w ∉ (addrList (m := m) (l := l)).reverse → y w = emb p w
  · rw [if_pos h]
    have hy := (emb_eq_iff_off y p).mp h
    rw [hy, Emat_mul_emb]
    simp only [HAA, Matrix.of_apply, if_true]
    rw [List.map_reverse, List.prod_reverse, addrList, List.map_map, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Function.comp_apply]
    congr 1
    all_goals simp [emb, addrW, asmT_anc, vC]
  · rw [if_neg h]
    by_cases h2 : ∃ p', y = emb p'
    · obtain ⟨p', rfl⟩ := h2
      refine Eq.trans ?_ (Emat_mul_emb (l := l) HAA p' p).symm
      simp only [HAA, Matrix.of_apply]
      rw [if_neg]
      intro hs
      apply h
      intro w hw
      rw [mem_addrList] at hw
      rcases wireT_cases w with rfl | ⟨q, rfl⟩
      · simp [emb, asmT_sys, hs]
      · rcases q with j | q
        · exact absurd ⟨j, rfl⟩ hw
        · simp [emb, asmT_anc, vC]
    · exact (Emat_mul_off (l := l) HAA y p (fun p' h' => h2 ⟨p', h'⟩)).symm

lemma had_had (a c : Bool) : ∑ b, hadamard a b * hadamard b c = if a = c then 1 else 0 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  cases a <;> cases c <;> simp [hadamard, Fintype.sum_bool] <;> linear_combination 2 * h2

lemma HAA_mul_self : HAA (m := m) * HAA (m := m) = 1 := by
  ext p'' p
  simp only [Matrix.mul_apply, HAA, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single p''.2]
  · simp only [if_true]
    by_cases hs : p''.2 = p.2
    · simp only [hs, if_true]
      have : ∑ x : Qubits m, (∏ j, hadamard (p''.1 j) (x j)) * ∏ j, hadamard (x j) (p.1 j) =
          ∏ j, ∑ b, hadamard (p''.1 j) b * hadamard b (p.1 j) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.prod_mul_distrib]
      rw [this]
      simp only [had_had]
      by_cases hx : p''.1 = p.1
      · rw [if_pos (Prod.ext hx hs)]; simp [hx]
      · rw [if_neg (fun h => hx (congrArg Prod.fst h))]
        obtain ⟨j, hj⟩ : ∃ j, p''.1 j ≠ p.1 j := by
          by_contra hc; push_neg at hc; exact hx (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · simp only [hs, if_false, Finset.sum_const_zero]
      rw [if_neg (fun h => hs (congrArg Prod.snd h))]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma HAA_conjT : (HAA (m := m)).conjTranspose = HAA (m := m) := by
  ext p' p
  simp only [Matrix.conjTranspose_apply, HAA, Matrix.of_apply]
  by_cases hs : p.2 = p'.2
  · rw [if_pos hs, if_pos hs.symm, star_prod]
    apply Finset.prod_congr rfl
    intro j _
    cases hp : p.1 j <;> cases hq : p'.1 j <;> simp [hadamard, Complex.conj_ofReal]
  · rw [if_neg hs, if_neg (Ne.symm hs), star_zero]

end intertw

end L3

namespace L3

section mpart

variable {m l : ℕ}

lemma pdp_apply (G F : Qubits (1 + aT m l) → Qubits (1 + aT m l)) (d : Qubits (1 + aT m l) → ℂ)
    (y z : Qubits (1 + aT m l)) :
    (permMat G * (Matrix.diagonal d * permMat F)) y z = if y = G (F z) then d (F z) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (F z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rg_lc_unitary (ls : List (List (RG (1 + aT m l)))) (h : ∀ gs ∈ ls, LayerOK gs) :
    (convLC (mkLC ls)).unitary = permMat (evalL ls) := by
  rw [convLC_unitary, mkLC_unitary ls h]

variable (hml : m ≤ 2 ^ l)

/-- `L† · SELECT · L` and its adjoint variant -/
noncomputable def cM (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) :
    LayeredCircuit gqncGateSet (1 + aT m l) :=
  convLC (mkLC (LL hml M₀ M₁ M₂)) ++ sel ++ convLC (mkLC (LL hml M₀ M₁ M₂).reverse)

lemma cM_unitary (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    (cM hml M₀ M₁ M₂ sel).unitary =
      permMat (evalL (LL hml M₀ M₁ M₂).reverse) * (Matrix.diagonal d * permMat (evalL (LL hml M₀ M₁ M₂))) := by
  unfold cM
  rw [lc_unitary_append, lc_unitary_append, hsel, rg_lc_unitary _ (LL_ok hml M₀ M₁ M₂),
    rg_lc_unitary _ (fun gs hgs => LL_ok hml M₀ M₁ M₂ gs (List.mem_reverse.mp hgs))]

lemma cM_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UE (cM hml M₀ M₁ M₂ sel).unitary = EB (l := l) (Matrix.diagonal fun p =>
      d (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) := by
  apply intertw_diag
  intro y p
  rw [cM_unitary hml M₀ M₁ M₂ sel d hsel, pdp_apply]
  have hF : evalL (LL hml M₀ M₁ M₂) (emb (l := l) p) =
      asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1) :=
    LL_act hml M₀ M₁ M₂ h₀ h₁ h₂ p.1 p.2
  have hG : evalL (LL hml M₀ M₁ M₂).reverse (evalL (LL hml M₀ M₁ M₂) (emb (l := l) p)) = emb p :=
    evalL_reverse _ (LL_ok hml M₀ M₁ M₂) _
  rw [hG, hF]

/-- the reflection circuit: comparator `3` with threshold `1`, a `Z`, and the comparator again -/
noncomputable def ZL : Layer gqncGateSet (1 + aT m l) := mkLayerQ [mk1 pauliZ memZ (outK 3)]

noncomputable def cR : LayeredCircuit gqncGateSet (1 + aT m l) :=
  convLC (mkLC (CMP m l hml 3 1)) ++ [ZL] ++ convLC (mkLC (CMP m l hml 3 1))

lemma ZL_unitary : LayeredCircuit.unitary [ZL (m := m) (l := l)] =
    Matrix.diagonal (fun z => phZ (z (outK 3))) := by
  rw [single_layer_unitary, ZL, mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  exact embZ _

lemma thresh_one (x : Qubits m) : thresh m 1 x = decide (x = fun _ => false) := by
  unfold thresh
  congr 1
  apply propext
  rw [Nat.lt_one_iff]
  unfold intVal
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext j
    have := h j (Finset.mem_univ j)
    by_contra hj
    have hj' : x j = true := by simpa using hj
    rw [if_pos hj'] at this
    exact absurd this (by positivity)
  · intro h j _
    rw [h]; simp

lemma cR_intertw (hl : 1 < 2 ^ (2 ^ l)) :
    UE (cR (m := m) (l := l) hml).unitary =
      EB (l := l) (Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1) := by
  apply intertw_diag
  intro y p
  unfold cR
  rw [lc_unitary_append, lc_unitary_append, ZL_unitary, rg_lc_unitary _ (CMP_ok m l hml 3 1),
    ← Matrix.mul_assoc, Matrix.mul_assoc, pdp_apply]
  have h1 := CMP_act hml 3 1 hl p.2 (vC p.1) (fun q => rfl)
  have hv : vC (l := l) p.1 (Sum.inr (Sum.inr (3, Sum.inl ()))) = false := rfl
  rw [hv, Bool.false_xor] at h1
  have h2 : evalL (CMP m l hml 3 1) (asmT m l p.2 (Function.update (vC (l := l) p.1)
      (Sum.inr (Sum.inr (3, Sum.inl ()))) (thresh m 1 fun j => vC (l := l) p.1 (Sum.inl j)))) =
      asmT m l p.2 (vC p.1) := by
    rw [CMP_act hml 3 1 hl p.2 _ (fun q => by simp [Function.update_apply, vC])]
    congr 1
    funext q
    by_cases hq : q = Sum.inr (Sum.inr (3, Sum.inl ()))
    · subst hq
      simp [Function.update_apply, vC]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  have hx : (fun j => vC (l := l) p.1 (Sum.inl j)) = p.1 := rfl
  show (if y = evalL (CMP m l hml 3 1) (evalL (CMP m l hml 3 1) (emb p)) then
      phZ (evalL (CMP m l hml 3 1) (emb p) (outK 3)) else 0) = _
  have he : emb (l := l) p = asmT m l p.2 (vC p.1) := rfl
  rw [he, h1, h2, outK, asmT_anc, Function.update_self, hx, thresh_one]
  by_cases h0 : p.1 = fun _ => false
  · simp [h0, phZ]
  · simp [h0, phZ]

end mpart

end L3

namespace L3

section assembly

variable {m l : ℕ}

noncomputable def HAL : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ ((addrList (m := m) (l := l)).map (fun w => mk1 hadamard memH w))

lemma HAL_pw : ((addrList (m := m) (l := l)).map (fun w => mk1 hadamard memH w)).Pairwise
    (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  rw [List.pairwise_map]
  refine (addrList_nodup (m := m) (l := l)).imp ?_
  intro a b hab
  rw [mk1_range, mk1_range, Set.disjoint_singleton]
  exact hab

lemma cH_intertw : UE (LayeredCircuit.unitary [HAL (m := m) (l := l)]) = EB (l := l) HAA := by
  rw [single_layer_unitary, HAL, mkLayerQ_gates _ HAL_pw, hadLayer_unitary _ addrList_nodup]
  exact HA_intertw

variable (hml : m ≤ 2 ^ l)

/-- `W_z` with a given `SELECT` segment -/
noncomputable def cW (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) :
    LayeredCircuit gqncGateSet (1 + aT m l) :=
  [HAL] ++ cM hml M₀ M₁ M₂ sel ++ [HAL]

lemma cW_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UE (cW hml M₀ M₁ M₂ sel).unitary = EB (l := l) (HAA * (Matrix.diagonal (fun p =>
      d (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) * HAA)) := by
  unfold cW
  rw [lc_unitary_append, lc_unitary_append]
  exact UE_mul _ _ _ _ cH_intertw (UE_mul _ _ _ _ (cM_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ sel d hsel) cH_intertw)

/-- the whole circuit `W_z R W_z† R W_z` -/
noncomputable def cC (M₀ M₁ M₂ : ℕ) : LayeredCircuit gqncGateSet (1 + aT m l) :=
  cW hml M₀ M₁ M₂ [SEL1, SEL2, SEL3] ++ cR hml ++ cW hml M₀ M₁ M₂ [SEL3, SEL2, SEL1d] ++ cR hml ++
    cW hml M₀ M₁ M₂ [SEL1, SEL2, SEL3]

/-- the phase of `SELECT` on the computed state -/
noncomputable def phA (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPh (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def phAd (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPhd (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def RA : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1

lemma cC_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (hl : 1 < 2 ^ (2 ^ l)) :
    UE (cC hml M₀ M₁ M₂).unitary = EB (l := l)
      ((HAA * (Matrix.diagonal (phA (l := l) M₀ M₁ M₂) * HAA)) * (RA * ((HAA * (Matrix.diagonal (phAd (l := l) M₀ M₁ M₂) * HAA)) *
        (RA * (HAA * (Matrix.diagonal (phA (l := l) M₀ M₁ M₂) * HAA)))))) := by
  unfold cC
  rw [lc_unitary_append, lc_unitary_append, lc_unitary_append, lc_unitary_append]
  have hW := cW_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ _ _ sel_unitary
  have hWd := cW_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ _ _ seld_unitary
  have hR := cR_intertw (m := m) (l := l) hml hl
  exact UE_mul _ _ _ _ hW (UE_mul _ _ _ _ hR (UE_mul _ _ _ _ hWd (UE_mul _ _ _ _ hR hW)))

end assembly

end L3

namespace L3

section alg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sandwich_unitary (A : Matrix ι ι ℂ) (d : ι → ℂ) (hA : A * A = 1) (hAh : A.conjTranspose = A)
    (hd : ∀ i, star (d i) * d i = 1) : A * (Matrix.diagonal d * A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star (A * (Matrix.diagonal d * A)) = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [hs]
  calc A * (Matrix.diagonal d * A) * (A * (Matrix.diagonal (fun i => star (d i)) * A))
      = A * (Matrix.diagonal d * (A * A) * Matrix.diagonal (fun i => star (d i))) * A := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * star (d i)) = fun _ => (1 : ℂ) := by
        funext i; rw [mul_comm]; exact hd i
      rw [this, Matrix.diagonal_one, Matrix.mul_one, hA]

lemma sandwich_conjT (A : Matrix ι ι ℂ) (d : ι → ℂ) (hAh : A.conjTranspose = A) :
    (A * (Matrix.diagonal d * A)).conjTranspose = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma amp_assoc (W R W' : Matrix ι ι ℂ) : W * (R * (W' * (R * W))) = W * R * W' * R * W := by
  simp only [Matrix.mul_assoc]

end alg

section phases

variable {m l : ℕ}

lemma selPhd_eq (z : Qubits (1 + aT m l)) : selPhd z = star (selPh z) := by
  unfold selPhd selPh
  simp only [star_mul']
  have h1 : ∀ b, star (phZ b) = phZ b := by intro b; cases b <;> simp [phZ]
  have h2 : ∀ b, star (phS b) = phSdg b := by intro b; cases b <;> simp [phS, phSdg]
  have h3 : ∀ b, star (phSdg b) = phS b := by intro b; cases b <;> simp [phS, phSdg]
  have h4 : ∀ p, star (phCZ p) = phCZ p := by intro p; simp only [phCZ]; split_ifs <;> simp
  rw [h1, h2, h3, h4, h4]

lemma selPh_norm (z : Qubits (1 + aT m l)) : star (selPh z) * selPh z = 1 := by
  unfold selPh
  have h1 : ∀ b, star (phZ b) * phZ b = 1 := by intro b; cases b <;> simp [phZ]
  have h2 : ∀ b, star (phS b) * phS b = 1 := by intro b; cases b <;> simp [phS]
  have h3 : ∀ b, star (phSdg b) * phSdg b = 1 := by intro b; cases b <;> simp [phSdg]
  have h4 : ∀ p, star (phCZ p) * phCZ p = 1 := by intro p; simp only [phCZ]; split_ifs <;> simp
  simp only [star_mul']
  calc _ = (star (phZ (z (indW 1))) * phZ (z (indW 1))) * (star (phSdg (z (indW 2))) * phSdg (z (indW 2))) *
      (star (phS (z (indW 3))) * phS (z (indW 3))) *
      (star (phCZ (z (indW 2), z (sysW m l))) * phCZ (z (indW 2), z (sysW m l))) *
      (star (phCZ (z (indW 3), z (sysW m l))) * phCZ (z (indW 3), z (sysW m l))) := by ring
    _ = 1 := by rw [h1, h2, h3, h4, h4]; ring

lemma reflR_eq : reflR (Sy := Bool) (fun _ : Fin m => false) = RA (m := m) := by
  refine Matrix.ext fun p' p => ?_
  simp only [reflR, proj, V0, RA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul]
  rcases p' with ⟨x', s'⟩
  rcases p with ⟨x, s⟩
  simp only [Prod.mk.injEq, Fintype.sum_bool]
  by_cases hx : x = fun _ => false
  · by_cases hx' : x' = fun _ => false
    · subst hx hx'
      cases s <;> cases s' <;> simp <;> norm_num
    · cases s <;> cases s' <;> simp [hx, hx'] <;> norm_num
  · cases s <;> cases s' <;> simp [hx] <;> (try norm_num) <;> (try (intro h; exact absurd h.symm hx)) <;>
      (split_ifs <;> simp_all)

lemma block_apply' (W : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (s' s : Bool) :
    block (fun _ : Fin m => false) W s' s = W ((fun _ => false), s') ((fun _ => false), s) := by
  simp only [block, V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((fun _ => false), s)]
  · rw [Finset.sum_eq_single ((fun _ => false), s')]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
    · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
  · simp

lemma had_false (b : Bool) : hadamard false b = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]
lemma had_false' (b : Bool) : hadamard b false = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]

lemma WA_block (φ : Qubits m × Bool → ℂ) :
    block (fun _ : Fin m => false) (HAA (m := m) * (Matrix.diagonal φ * HAA (m := m))) =
      Matrix.diagonal (fun s => (1 / 2 ^ m : ℂ) * ∑ x, φ (x, s)) := by
  refine Matrix.ext fun s' s => ?_
  rw [block_apply', Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, HAA, Matrix.of_apply, Fintype.sum_prod_type, had_false, had_false',
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.diagonal_apply]
  have hr : (((Real.sqrt 2)⁻¹ : ℂ) ^ m) * (((Real.sqrt 2)⁻¹ : ℂ) ^ m) = 1 / 2 ^ m := by
    rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rw [inv_pow, one_div]
  have key : ∀ x : Qubits m, ∑ σ : Bool, (if s' = σ then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0) *
      (φ (x, σ) * (if σ = s then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0)) =
      if s' = s then (1 / 2 ^ m : ℂ) * φ (x, s) else 0 := by
    intro x
    rw [Fintype.sum_bool]
    cases s' <;> cases s <;> simp <;> linear_combination (φ _) * hr
  simp only [key]
  split_ifs with hss
  · subst hss; rw [Finset.mul_sum]
  · simp

end phases

end L3

namespace L3

section count

variable {m l : ℕ}

/-- the address value as an equivalence -/
noncomputable def eInt (m : ℕ) : Qubits m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma eInt_val (x : Qubits m) : ((eInt m x : Fin (2 ^ m)) : ℕ) = intVal x := by
  unfold eInt intVal
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm, id]
  have hf : finTwoEquiv.symm false = 0 := by rw [Equiv.symm_apply_eq]; rfl
  have ht : finTwoEquiv.symm true = 1 := by rw [Equiv.symm_apply_eq]; rfl
  cases x i <;> simp [hf, ht]

lemma sum_intVal (g : ℕ → ℂ) : ∑ x : Qubits m, g (intVal x) = ∑ v ∈ Finset.range (2 ^ m), g v := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (eInt m).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [eInt_val]

/-- the phase as a function of the address value -/
noncomputable def ph4 (M₀ M₁ M₂ : ℕ) (v : ℕ) (s : Bool) : ℂ :=
  if v < M₀ then 1 else if v < M₁ then -1 else
    if v < M₂ then -Complex.I * (if s then -1 else 1) else Complex.I * (if s then -1 else 1)

lemma phA_eq (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (p : Qubits m × Bool) :
    phA (l := l) M₀ M₁ M₂ p = ph4 M₀ M₁ M₂ (intVal p.1) p.2 := by
  unfold phA selPh ph4
  simp only [indW, asmT_anc, asmT_sys, vL, thresh]
  simp only [Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, if_false, if_true]
  set v := intVal p.1
  by_cases h0 : v < M₀
  · have h1 : v < M₁ := by omega
    have h2 : v < M₂ := by omega
    simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
  · by_cases h1 : v < M₁
    · have h2 : v < M₂ := by omega
      simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
    · by_cases h2 : v < M₂
      · cases p.2 <;> simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
      · cases p.2 <;> simp [h0, h1, h2, phZ, phS, phSdg, phCZ]

lemma sum_const_Ico (a b : ℕ) (c : ℂ) (f : ℕ → ℂ) (hf : ∀ v, a ≤ v → v < b → f v = c) :
    ∑ v ∈ Finset.Ico a b, f v = (b - a : ℕ) * c := by
  rw [Finset.sum_congr rfl (fun v hv => hf v (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2)]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

lemma sum_ph4 (M₀ M₁ M₂ N : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ N) (s : Bool) :
    ∑ v ∈ Finset.range N, ph4 M₀ M₁ M₂ v s =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((N - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (le_trans h01 (le_trans h12 h2N)),
    ← Finset.sum_Ico_consecutive _ h01 (le_trans h12 h2N), ← Finset.sum_Ico_consecutive _ h12 h2N]
  have e0 : ∑ v ∈ Finset.range M₀, ph4 M₀ M₁ M₂ v s = (M₀ : ℂ) := by
    rw [Finset.sum_congr rfl (fun v hv => show ph4 M₀ M₁ M₂ v s = 1 by
      unfold ph4; rw [if_pos (Finset.mem_range.mp hv)])]
    simp
  rw [e0, sum_const_Ico M₀ M₁ (-1) _ (fun v h1 h2 => by unfold ph4; rw [if_neg (by omega), if_pos h2]),
    sum_const_Ico M₁ M₂ _ _ (fun v h1 h2 => by unfold ph4; rw [if_neg (by omega), if_neg (by omega), if_pos h2]),
    sum_const_Ico M₂ N _ _ (fun v h1 h2 => by
      unfold ph4; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
  ring

end count

end L3

namespace L3

section vec

open scoped Matrix

variable {m l : ℕ}

lemma Emat_mulVec_emb (u : Qubits m × Bool → ℂ) (p : Qubits m × Bool) :
    (Emat (m := m) (l := l) *ᵥ u) (emb p) = u p := by
  simp only [Matrix.mulVec, dotProduct, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (emb_inj h).symm)]
  · simp

lemma Emat_mulVec_off (u : Qubits m × Bool → ℂ) (y : Qubits (1 + aT m l)) (hy : ∀ p, y ≠ emb p) :
    (Emat (m := m) (l := l) *ᵥ u) y = 0 := by
  simp only [Matrix.mulVec, dotProduct, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg (hy p)]

lemma Emat_norm (u : Qubits m × Bool → ℂ) :
    ‖(WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ u) : EuclideanSpace ℂ (Qubits (1 + aT m l)))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Qubits m × Bool))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h1 : ∑ y : Qubits (1 + aT m l), ‖(Emat (m := m) (l := l) *ᵥ u) y‖ ^ 2 =
      ∑ y ∈ Finset.univ.image (emb (m := m) (l := l)), ‖(Emat (m := m) (l := l) *ᵥ u) y‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have : ∀ p, y ≠ emb p := by
      intro p hp; apply hy; rw [hp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    rw [Emat_mulVec_off u y this]; simp
  simp only [WithLp.ofLp_toLp] at *
  rw [h1, Finset.sum_image (fun a _ b _ h => emb_inj h)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Emat_mulVec_emb]

/-- a one-qubit vector as a `Bool`-indexed vector -/
noncomputable def toB (ψ : EuclideanSpace ℂ (Qubits 1)) : Bool → ℂ := fun b => ψ (fun _ => b)

lemma qubits1_eq (z : Qubits 1) : z = fun _ => z 0 := by
  funext i; rw [Subsingleton.elim i 0]

lemma toB_norm (ψ : EuclideanSpace ℂ (Qubits 1)) :
    ‖(WithLp.toLp 2 (toB ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [WithLp.ofLp_toLp, toB]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eq z).symm⟩
  exact (e.sum_comp (fun z => ‖ψ z‖ ^ 2))

lemma zav_eq (ψ : EuclideanSpace ℂ (Qubits 1)) :
    zeroAncillaVec ψ (aT m l) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ)) := by
  unfold zeroAncillaVec
  congr 1
  funext z
  by_cases h : (qubitsAppendEquiv 1 (aT m l) z).2 = fun _ => false
  · rw [if_pos h]
    have hz : z = emb ((fun _ => false), z (sysW m l)) := by
      apply stateT_eq
      · simp [emb, asmT_sys]
      · intro q
        have := congrFun h (eT m l q)
        simp only [qubitsAppendEquiv, Equiv.coe_fn_mk] at this
        rcases q with j | q
        · simpa [emb, asmT_anc, vC, ancT] using this
        · simpa [emb, asmT_anc, vC, ancT] using this
    rw [hz, Emat_mulVec_emb]
    simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply, true_and, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, toB]
    rw [← hz]
    have h1 : (qubitsAppendEquiv 1 (aT m l) z).1 = fun _ => z (sysW m l) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [qubitsAppendEquiv, sysW]
    rw [h1]
  · rw [if_neg h]
    by_cases h2 : ∃ p, z = emb (l := l) p
    · obtain ⟨p, rfl⟩ := h2
      rw [Emat_mulVec_emb]
      simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply]
      symm
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]; · simp
      rintro ⟨h1, -⟩
      apply h
      funext k
      simp only [qubitsAppendEquiv, Equiv.coe_fn_mk]
      have : (Fin.natAdd 1 k : Fin (1 + aT m l)) = ancT m l ((eT m l).symm k) := by simp [ancT]
      rw [this]
      rcases hq : (eT m l).symm k with j | q
      · simp [emb, asmT_anc, vC, h1]
      · simp [emb, asmT_anc, vC]
    · rw [Emat_mulVec_off _ _ (fun p hp => h2 ⟨p, hp⟩)]

lemma toB_act (U : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ (Qubits 1)) :
    toB (act (U.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) ψ) = U *ᵥ toB ψ := by
  funext b
  simp only [toB, act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eq z).symm⟩
  exact (e.sum_comp (fun z => U b (z 0) * ψ z)).symm

end vec

end L3

namespace L3

section core

open scoped Matrix

variable {m l : ℕ}

lemma sum_phA (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ 2 ^ m) (s : Bool) :
    ∑ x : Qubits m, phA (l := l) M₀ M₁ M₂ (x, s) =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((2 ^ m - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  have : ∀ x : Qubits m, phA (l := l) M₀ M₁ M₂ (x, s) = ph4 M₀ M₁ M₂ (intVal x) s :=
    fun x => phA_eq M₀ M₁ M₂ h01 h12 (x, s)
  simp only [this]
  rw [sum_intVal (fun v => ph4 M₀ M₁ M₂ v s), sum_ph4 M₀ M₁ M₂ _ h01 h12 h2N]

theorem core (θ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 8) (hml1 : m + 1 ≤ 2 ^ l) (n : Fin 4 → ℕ)
    (hn : ∑ j, n j = 2 ^ m)
    (hz : ‖(((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m
          - Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) / 2‖ ≤ δ) :
    CleanlyApproxWith (cC (m := m) (l := l) (by omega) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (rzQ θ) (-1) (5 * δ) := by
  have hml : m ≤ 2 ^ l := by omega
  have hsum : n 0 + n 1 + n 2 + n 3 = 2 ^ m := by
    rw [← hn, Fin.sum_univ_four]
  have h01 : n 0 ≤ n 0 + n 1 := by omega
  have h12 : n 0 + n 1 ≤ n 0 + n 1 + n 2 := by omega
  have h2N : n 0 + n 1 + n 2 ≤ 2 ^ m := by omega
  have hbig : 2 ^ m < 2 ^ (2 ^ l) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM0 : n 0 < 2 ^ (2 ^ l) := by omega
  have hM1 : n 0 + n 1 < 2 ^ (2 ^ l) := by omega
  have hM2 : n 0 + n 1 + n 2 < 2 ^ (2 ^ l) := by omega
  have hl : 1 < 2 ^ (2 ^ l) := Nat.one_lt_two_pow (by positivity)
  have hI := cC_intertw hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) hM0 hM1 hM2 hl
  -- the amplified operator
  set φ := phA (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) with hφ
  have hφd : phAd (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) = fun p => star (φ p) := by
    funext p; simp only [phAd, hφ, phA, selPhd_eq]
  set W := HAA (m := m) * (Matrix.diagonal φ * HAA (m := m)) with hWdef
  have hWd : HAA (m := m) * (Matrix.diagonal (phAd (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)) * HAA (m := m)) =
      W.conjTranspose := by
    rw [hφd, hWdef, sandwich_conjT _ _ HAA_conjT]
  have hamp : W * (RA * (W.conjTranspose * (RA * W))) = amp (fun _ : Fin m => false) W := by
    rw [amp_assoc, ← reflR_eq]; rfl
  rw [hWd, hamp] at hI
  have hWu : W ∈ Matrix.unitaryGroup (Qubits m × Bool) ℂ :=
    sandwich_unitary _ _ HAA_mul_self HAA_conjT (fun p => selPh_norm _)
  set z : ℂ := (((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m with hzdef
  have hB : block (fun _ : Fin m => false) W = Matrix.diagonal fun b => if b then z else (starRingEnd ℂ) z := by
    rw [hWdef, WA_block]
    congr 1
    funext s
    rw [sum_phA _ _ _ h01 h12 h2N]
    have e1 : ((n 0 + n 1 - n 0 : ℕ) : ℂ) = n 1 := by rw [Nat.add_sub_cancel_left]
    have e2 : ((n 0 + n 1 + n 2 - (n 0 + n 1) : ℕ) : ℂ) = n 2 := by rw [Nat.add_sub_cancel_left]
    have e3 : ((2 ^ m - (n 0 + n 1 + n 2) : ℕ) : ℂ) = n 3 := by
      rw [show 2 ^ m - (n 0 + n 1 + n 2) = n 3 by omega]
    rw [e1, e2, e3]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    cases s
    · simp only [Bool.false_eq_true, if_false, hzdef, map_div₀, map_add, map_sub, map_mul,
        Complex.conj_I, map_natCast, map_pow, map_ofNat]
      field_simp
      ring
    · simp only [if_true, hzdef]
      field_simp
      ring
  obtain ⟨-, hop, h5, -⟩ := lemma_5 (fun _ : Fin m => false) θ δ hδ0 hδ1 W hWu z hB hz
  -- the vector estimate
  intro ψ
  rw [zav_eq, zav_eq, rzQ, toB_act]
  have hact : act (cC (m := m) (l := l) hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) := by
    unfold act
    congr 1
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have : (cC (m := m) (l := l) hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary * Emat (m := m) (l := l) =
        Emat (m := m) (l := l) * amp (fun _ : Fin m => false) W := hI
    rw [this]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hact]
  have hcomb : (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) : EuclideanSpace ℂ (Qubits (1 + aT m l))) -
      (-1 : ℂ) • (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ
        (ShendeQSD.Synthesis.rz θ *ᵥ toB ψ)))) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toB ψ)) := by
    rw [neg_one_smul, sub_neg_eq_add, ← WithLp.toLp_add]
    congr 1
    rw [Matrix.add_mulVec, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomb, Emat_norm]
  have hle := Matrix.l2_opNorm_mulVec (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) (WithLp.toLp 2 (toB ψ))
  have hn' : ‖(WithLp.toLp 2 (toB ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := toB_norm ψ
  calc ‖(WithLp.toLp 2 ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toB ψ) :
          EuclideanSpace ℂ (Qubits m × Bool))‖
      ≤ specNorm (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) * ‖ψ‖ := by
        rw [← hn']; exact hle
    _ ≤ (Real.sqrt 13 * δ) * ‖ψ‖ := by gcongr
    _ ≤ 5 * δ * ‖ψ‖ := by gcongr

end core

end L3

namespace L3

section resources

variable {m l : ℕ} (hml : m ≤ 2 ^ l)

lemma TOT_lsum (M : ℕ) : ((TOT m l M hml).map List.length).sum ≤ 4 * m + 8 * 2 ^ l + 1 := by
  simp only [TOT, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := FWD_size m l M hml
  simp only [OUTL, List.length_singleton]
  omega

lemma TOT_len (M : ℕ) : (TOT m l M hml).length = 4 * l + 7 := by
  simp [TOT, FWD_length]; ring

lemma rgc_depth (ls : List (List (RG (1 + aT m l)))) : (convLC (mkLC ls)).depth = ls.length := by
  rw [convLC_depth, mkLC_depth]

lemma rgc_size (ls : List (List (RG (1 + aT m l)))) : (convLC (mkLC ls)).size ≤ (ls.map List.length).sum := by
  rw [convLC_size]; exact mkLC_size ls

lemma CMP_len (k : Fin 4) (M : ℕ) : (CMP m l hml k M).length = 4 * l + 7 := by
  rw [CMP, mapL_length, TOT_len]

lemma CMP_lsum (k : Fin 4) (M : ℕ) : ((CMP m l hml k M).map List.length).sum ≤ 4 * m + 8 * 2 ^ l + 1 := by
  rw [CMP, mapL_size]; exact TOT_lsum hml M

lemma LL_len (M₀ M₁ M₂ : ℕ) : (LL hml M₀ M₁ M₂).length = 12 * l + 23 := by
  simp only [LL, List.length_append, CMP_len, List.length_cons, List.length_nil]; ring

lemma LL_lsum (M₀ M₁ M₂ : ℕ) : ((LL hml M₀ M₁ M₂).map List.length).sum ≤ 3 * (4 * m + 8 * 2 ^ l + 1) + 7 := by
  simp only [LL, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 := CMP_lsum hml 0 M₀
  have h1 := CMP_lsum hml 1 M₁
  have h2 := CMP_lsum hml 2 M₂
  have : (IND1 (m := m) (l := l)).length = 4 := rfl
  have : (IND2 (m := m) (l := l)).length = 3 := rfl
  omega

lemma depth_single (L : Layer gqncGateSet (1 + aT m l)) : LayeredCircuit.depth [L] = 1 := rfl
lemma size_single (L : Layer gqncGateSet (1 + aT m l)) : LayeredCircuit.size [L] = L.gates.length := by
  simp [LayeredCircuit.size]

lemma HAL_len : (HAL (m := m) (l := l)).gates.length = m := by
  rw [HAL, mkLayerQ_gates _ HAL_pw]; simp [addrList]

lemma sel_depth : LayeredCircuit.depth [SEL1 (m := m) (l := l), SEL2, SEL3] = 3 := rfl
lemma seld_depth : LayeredCircuit.depth [SEL3 (m := m) (l := l), SEL2, SEL1d] = 3 := rfl

lemma sel_size : LayeredCircuit.size [SEL1 (m := m) (l := l), SEL2, SEL3] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1 (m := m) (l := l)).gates.length ≤ 3 := by
    unfold SEL1 mkLayerQ; split_ifs <;> simp
  have h2 : (SEL2 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL2 mkLayerQ; split_ifs <;> simp
  have h3 : (SEL3 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL3 mkLayerQ; split_ifs <;> simp
  omega

lemma seld_size : LayeredCircuit.size [SEL3 (m := m) (l := l), SEL2, SEL1d] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1d (m := m) (l := l)).gates.length ≤ 3 := by
    unfold SEL1d mkLayerQ; split_ifs <;> simp
  have h2 : (SEL2 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL2 mkLayerQ; split_ifs <;> simp
  have h3 : (SEL3 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL3 mkLayerQ; split_ifs <;> simp
  omega

lemma ZL_size : (ZL (m := m) (l := l)).gates.length ≤ 1 := by
  unfold ZL mkLayerQ; split_ifs <;> simp

lemma cW_depth (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) (hs : sel.depth = 3) :
    (cW hml M₀ M₁ M₂ sel).depth = 24 * l + 51 := by
  simp only [cW, cM, lc_depth_append, depth_single, rgc_depth, List.length_reverse, LL_len, hs]
  ring

lemma cW_size (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) (hs : sel.size ≤ 5) :
    (cW hml M₀ M₁ M₂ sel).size ≤ 2 * m + 2 * (3 * (4 * m + 8 * 2 ^ l + 1) + 7) + 5 := by
  simp only [cW, cM, lc_size_append, size_single, HAL_len]
  have h1 := rgc_size (LL hml M₀ M₁ M₂)
  have h2 := rgc_size (LL hml M₀ M₁ M₂).reverse
  rw [List.map_reverse, List.sum_reverse] at h2
  have h3 := LL_lsum hml M₀ M₁ M₂
  omega

lemma cR_depth : (cR (m := m) (l := l) hml).depth = 8 * l + 15 := by
  simp only [cR, lc_depth_append, depth_single, rgc_depth, CMP_len]
  ring

lemma cR_size : (cR (m := m) (l := l) hml).size ≤ 2 * (4 * m + 8 * 2 ^ l + 1) + 1 := by
  simp only [cR, lc_size_append, size_single]
  have h1 := rgc_size (CMP m l hml 3 1)
  have h2 := CMP_lsum hml 3 1
  have h3 := ZL_size (m := m) (l := l)
  omega

lemma cC_depth (M₀ M₁ M₂ : ℕ) : (cC hml M₀ M₁ M₂).depth = 88 * l + 183 := by
  simp only [cC, lc_depth_append, cW_depth hml M₀ M₁ M₂ _ sel_depth, cW_depth hml M₀ M₁ M₂ _ seld_depth,
    cR_depth]
  ring

lemma cC_size (M₀ M₁ M₂ : ℕ) : (cC hml M₀ M₁ M₂).size ≤ 94 * m + 176 * 2 ^ l + 81 := by
  simp only [cC, lc_size_append]
  have h1 := cW_size hml M₀ M₁ M₂ _ sel_size
  have h2 := cW_size hml M₀ M₁ M₂ _ seld_size
  have h3 := cR_size (m := m) (l := l) hml
  omega

lemma aT_le : aT m l ≤ m + 8 + 16 * 2 ^ l := by
  have hn := card_node (l := l)
  simp only [aT, AncT, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Anc,
    Fintype.card_bool]
  nlinarith

end resources

end L3

namespace L3

lemma logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma clog_le_logb (N : ℕ) (hN : 1 ≤ N) : (Nat.clog 2 N : ℝ) ≤ Real.logb 2 N + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 N) with h0 | hpos
  · rw [h0]
    have : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
    push_cast; linarith
  · have hN2 : 1 < N := by
      by_contra h
      have : N = 1 := by omega
      subst this; simp at hpos
    have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : ((Nat.clog 2 N - 1 : ℕ) : ℝ) ≤ Real.logb 2 N := by
      rw [← logb_two_pow]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast h1.le
    have : ((Nat.clog 2 N - 1 : ℕ) : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    linarith

end L3

open L3 in
theorem solution :
    ∃ C : ℝ, ∀ θ ε : ℝ, 0 < ε → ε < 1 →
      ∃ a : ℕ, ∃ c : LayeredCircuit gqncGateSet (1 + a),
        CleanlyApproxWith c.unitary (rzQ θ) (-1) ε ∧
        (c.depth : ℝ) ≤ C * (1 + Real.logb 2 (precLog ε)) ∧
        (c.size : ℝ) ≤ C * precLog ε ∧ (a : ℝ) ≤ C * precLog ε := by
  refine ⟨4000, fun θ ε hε0 hε1 => ?_⟩
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; linarith
  have hδ2 : δ < 1 := by linarith
  set K : ℤ := ⌈Real.logb 2 (2 * Real.sqrt 2 / δ)⌉ with hK
  set m : ℕ := K.toNat with hmdef
  have hm : K ≤ (m : ℤ) := Int.self_le_toNat K
  obtain ⟨n, hn, hz⟩ := lemma_2 θ δ hδ0 hδ2 m hm
  set l : ℕ := Nat.clog 2 (m + 1) with hl
  have hml1 : m + 1 ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) _
  have hml : m ≤ 2 ^ l := by omega
  have hcore := core θ δ hδ0.le hδ1 hml1 n hn hz
  -- the precision scale
  set P : ℝ := precLog ε with hP
  have hP1 : 1 ≤ P := by
    rw [hP, precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  -- the address size is O(P)
  have hlogK : Real.logb 2 (2 * Real.sqrt 2 / δ) ≤ 4 + P := by
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 : 2 * Real.sqrt 2 / δ ≤ (2 : ℝ) ^ 4 * (2 / ε) := by
      rw [hδ, div_div_eq_mul_div, div_le_iff₀ hε0]
      have : 0 < ε := hε0
      field_simp
      nlinarith
    calc Real.logb 2 (2 * Real.sqrt 2 / δ) ≤ Real.logb 2 ((2 : ℝ) ^ 4 * (2 / ε)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 4 + P := by
          rw [Real.logb_mul (by positivity) (by positivity), logb_two_pow, hP, precLog]; norm_num
  have hK0 : 0 ≤ K := by
    rw [hK]
    apply Int.ceil_nonneg
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hδ0]
    have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hmK : (m : ℝ) = (K : ℝ) := by
    rw [hmdef]
    have := Int.toNat_of_nonneg hK0
    exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) this
  have hmP : (m : ℝ) ≤ 6 * P := by
    have := Int.ceil_lt_add_one (Real.logb 2 (2 * Real.sqrt 2 / δ))
    rw [← hK] at this
    rw [hmK]; linarith
  have h2l : 2 ^ l < 2 * (m + 1) := by rw [hl]; exact two_pow_clog_lt (m + 1) (by omega)
  have h2lR : ((2 ^ l : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 2 := by
    have : 2 ^ l ≤ 2 * m + 2 := by omega
    exact_mod_cast this
  refine ⟨aT m l, cC hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2), ?_, ?_, ?_, ?_⟩
  · intro ψ
    refine le_trans (hcore ψ) ?_
    gcongr
    rw [hδ]; linarith
  · rw [cC_depth]
    have hlb := clog_le_logb (m + 1) (by omega)
    rw [← hl] at hlb
    have hlog7 : Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ 3 + Real.logb 2 P := by
      have h7 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 3 * P := by push_cast; linarith
      calc Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 3 * P) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h7
        _ = 3 + Real.logb 2 P := by
            rw [Real.logb_mul (by positivity) (by positivity), logb_two_pow]; norm_num
    have hlogP : 0 ≤ Real.logb 2 P := Real.logb_nonneg (by norm_num) hP1
    push_cast
    linarith
  · have hs := cC_size hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)
    have hsR : ((cC hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).size : ℝ) ≤
        94 * (m : ℝ) + 176 * ((2 ^ l : ℕ) : ℝ) + 81 := by exact_mod_cast hs
    linarith
  · have ha := aT_le (m := m) (l := l)
    have haR : ((aT m l : ℕ) : ℝ) ≤ (m : ℝ) + 8 + 16 * ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast ha
    linarith
