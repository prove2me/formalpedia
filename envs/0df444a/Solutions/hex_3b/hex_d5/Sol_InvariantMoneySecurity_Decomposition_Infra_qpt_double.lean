-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.Infra.qpt_double
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:56:45.391725+00:00
-- url     : https://prove2.me/submissions/6181506e-e21d-431f-beb0-62b43cd5a014

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
-- ===== Solutions/QM/Defs.lean =====
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition
namespace QC

/-! Concrete circuit constructions (shared interface for all forks). -/

/-- Matrix of a basis permutation on two qubits. -/
def permMat (π : Bits 2 → Bits 2) : Matrix (Bits 2) (Bits 2) ℂ :=
  fun a b => if a = π b then 1 else 0

/-- CNOT on two qubits: wire 0 controls, wire 1 is the target. -/
def cnotMap (b : Bits 2) : Bits 2 := fun k => if k = 0 then b 0 else xor (b 0) (b 1)

/-- SWAP of the two qubits. -/
def swapMap (b : Bits 2) : Bits 2 := fun k => if k = 0 then b 1 else b 0

theorem cnotMap_involutive : Function.Involutive cnotMap := by
  intro b; funext k; fin_cases k <;> simp [cnotMap]

theorem swapMap_involutive : Function.Involutive swapMap := by
  intro b; funext k; fin_cases k <;> simp [swapMap]

theorem permMat_unitary (π : Bits 2 → Bits 2) (hπ : Function.Involutive π) :
    (permMat π).conjTranspose * permMat π = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (π a)]
  · by_cases h : a = b
    · subst h; simp
    · have : π a ≠ π b := fun e => h (hπ.injective e)
      simp [this, h]
  · intro c _ hc; simp [hc]
  · simp

/-- Two distinct wires as an embedding of `Fin 2`. -/
def pairEmb {W : ℕ} (c t : Fin W) (h : c ≠ t) : Fin 2 ↪ Fin W :=
  ⟨fun k => if k = 0 then c else t, by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [eq_comm]⟩

/-- A two-qubit permutation gate on wires `c, t`. -/
def permGate {W : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W) (h : c ≠ t) : LocalGate W where
  arity := 2
  arity_le := by norm_num
  wires := pairEmb c t h
  matrix := permMat π
  unitary := permMat_unitary π hπ

/-- Lift a gate through an injection of wires; its matrix is unchanged. -/
def liftGate {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) : LocalGate W where
  arity := g.arity
  arity_le := g.arity_le
  wires := g.wires.trans e
  matrix := g.matrix
  unitary := g.unitary

/-- Area 1 of a doubled register: the first `W'` wires. -/
def emb1 {w : ℕ} (W' : ℕ) (hW : w ≤ W') : Fin w ↪ Fin (W' + W') :=
  (Fin.castLEEmb hW).trans (Fin.castAddEmb W')

/-- Area 2 of a doubled register: the last `W'` wires. -/
def emb2 {w : ℕ} (W' : ℕ) (hW : w ≤ W') : Fin w ↪ Fin (W' + W') :=
  (Fin.castLEEmb hW).trans (Fin.natAddEmb W')

theorem castAdd_ne_natAdd (W' : ℕ) (j k : Fin W') :
    Fin.castAdd W' j ≠ Fin.natAdd W' k := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- CNOT from wire `j` of area 1 to wire `j` of area 2. -/
def cnotGate (W' : ℕ) (j : Fin W') : LocalGate (W' + W') :=
  permGate cnotMap cnotMap_involutive (Fin.castAdd W' j) (Fin.natAdd W' j)
    (castAdd_ne_natAdd W' j j)

/-- SWAP of wire `j` of area 1 with wire `j` of area 2. -/
def swapGate (W' : ℕ) (j : Fin W') : LocalGate (W' + W') :=
  permGate swapMap swapMap_involutive (Fin.castAdd W' j) (Fin.natAdd W' j)
    (castAdd_ne_natAdd W' j j)

/-- `W'` CNOT gates copying area 1 into area 2, in increasing wire order. -/
def cnotLayer (W' : ℕ) : List (LocalGate (W' + W')) := List.ofFn (cnotGate W')

/-- `W'` SWAP gates exchanging areas 1 and 2, in increasing wire order. -/
def swapLayer (W' : ℕ) : List (LocalGate (W' + W')) := List.ofFn (swapGate W')

/-- Output wires of the doubled circuit: first the copy that was swapped into area 2, then the
copy in area 1. -/
def doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Fin (o + o) ↪ Fin (W' + W') :=
  ⟨Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)), by
    intro x y
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) y <;>
      intro hxy <;>
      simp only [Fin.append_left, Fin.append_right] at hxy
    · have := (emb2 W' hW).injective hxy
      rw [C.outputWire.injective this]
    · exfalso
      have h1 := congrArg Fin.val hxy
      have h2 := (C.outputWire k).isLt
      simp [emb1, emb2] at h1
      omega
    · exfalso
      have h1 := congrArg Fin.val hxy
      have h2 := (C.outputWire j).isLt
      simp [emb1, emb2] at h1
      omega
    · have := (emb1 W' hW).injective hxy
      rw [C.outputWire.injective this]⟩

/-- Run `C` twice on one classical input: copy the (padded) register, run `C` on area 1, swap the
areas, run `C` on area 1 again.  For a basis input the output is the tensor square of `C`'s output. -/
def doubleCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') : Circuit i (o + o) where
  width := W' + W'
  inputWire := C.inputWire.trans (emb1 W' hW)
  outputWire := doubleOut C W' hW
  gates := cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
    C.gates.map (liftGate (emb1 W' hW))

/-- Measure first: copy the (padded) register into a fresh area that is discarded, then run `C`. -/
def measCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') : Circuit i o where
  width := W' + W'
  inputWire := C.inputWire.trans (emb1 W' hW)
  outputWire := C.outputWire.trans (emb1 W' hW)
  gates := cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))

/-- Keep only the first half of the output wires. -/
def marginalCircuit {i o : ℕ} (C : Circuit i (o + o)) : Circuit i o where
  width := C.width
  inputWire := C.inputWire
  outputWire := (Fin.castAddEmb o).trans C.outputWire
  gates := C.gates

end QC
end InvariantMoneySecurity.Decomposition

-- ===== Solutions/QM/Sem.lean =====
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition
namespace QC

/-! ## Generic: agreement off an embedding, gluing -/

/-- `A` and `B` agree off the range of `e`. -/
def semAgree {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) : Prop :=
  ∀ j, j ∉ Set.range e → A j = B j

instance semAgreeDec {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) : Decidable (semAgree e A B) :=
  Classical.dec _

theorem semAgree_comm {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) :
    semAgree e A B ↔ semAgree e B A :=
  ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩

theorem semAgree_trans {w W : ℕ} {e : Fin w ↪ Fin W} {A B C : Bits W}
    (h1 : semAgree e A B) (h2 : semAgree e B C) : semAgree e A C :=
  fun j hj => (h1 j hj).trans (h2 j hj)

theorem semExt_comp {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) :
    Function.extend e c A ∘ e = c := by
  funext k; exact e.injective.extend_apply c A k

theorem semExt_off {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) (j : Fin W)
    (hj : j ∉ Set.range e) : Function.extend e c A j = A j :=
  Function.extend_apply' c A j (by simpa [Set.mem_range] using hj)

theorem semAgree_ext {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) :
    semAgree e A (Function.extend e c A) :=
  fun j hj => (semExt_off e c A j hj).symm

theorem semEq_ext_iff {w W : ℕ} (e : Fin w ↪ Fin W) (B : Bits W) (c : Bits w) (A : Bits W) :
    B = Function.extend e c A ↔ B ∘ e = c ∧ semAgree e A B := by
  constructor
  · rintro rfl; exact ⟨semExt_comp e c A, semAgree_ext e c A⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      rw [e.injective.extend_apply, ← h1]; rfl
    · rw [semExt_off e c A j hj, h2 j hj]

/-- Summing over strings agreeing with `A` off `e` = summing over the values on `e`. -/
theorem semSum_agree {w W : ℕ} (e : Fin w ↪ Fin W) (A : Bits W) (F : Bits W → ℂ) :
    (∑ B, if semAgree e A B then F B else 0) = ∑ c : Bits w, F (Function.extend e c A) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun c => Function.extend e c A) (fun B => B ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro c _; simp [semAgree_ext]
  · intro _ _; simp
  · intro c _; exact semExt_comp e c A
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    exact ((semEq_ext_iff e B (B ∘ e) A).2 ⟨rfl, hB⟩).symm
  · intro _ _; rfl

/-! ## Lifted matrices -/

/-- `X ⊗ 1` along an embedding of wires. -/
def liftM {w W : ℕ} (e : Fin w ↪ Fin W) (X : Matrix (Bits w) (Bits w) ℂ) :
    Matrix (Bits W) (Bits W) ℂ :=
  fun A B => if semAgree e A B then X (A ∘ e) (B ∘ e) else 0

theorem liftM_mul {w W : ℕ} (e : Fin w ↪ Fin W) (X Y : Matrix (Bits w) (Bits w) ℂ) :
    liftM e X * liftM e Y = liftM e (X * Y) := by
  ext A B
  simp only [Matrix.mul_apply, liftM]
  by_cases hAB : semAgree e A B
  · rw [if_pos hAB]
    have : ∀ C, ((if semAgree e A C then X (A ∘ e) (C ∘ e) else 0) *
        (if semAgree e C B then Y (C ∘ e) (B ∘ e) else 0)) =
        if semAgree e A C then X (A ∘ e) (C ∘ e) * Y (C ∘ e) (B ∘ e) else 0 := by
      intro C
      by_cases hAC : semAgree e A C
      · have hCB : semAgree e C B :=
          semAgree_trans ((semAgree_comm e A C).1 hAC) hAB
        simp [hAC, hCB]
      · simp [hAC]
    simp_rw [this]
    rw [semSum_agree e A (fun C => X (A ∘ e) (C ∘ e) * Y (C ∘ e) (B ∘ e))]
    simp only [semExt_comp]
  · rw [if_neg hAB]
    apply Finset.sum_eq_zero
    intro C _
    by_cases hAC : semAgree e A C
    · have hCB : ¬ semAgree e C B := fun h => hAB (semAgree_trans hAC h)
      simp [hCB]
    · simp [hAC]

theorem liftM_one {w W : ℕ} (e : Fin w ↪ Fin W) : liftM e 1 = 1 := by
  ext A B
  simp only [liftM, Matrix.one_apply]
  by_cases hAB : A = B
  · subst hAB; simp [semAgree]
  · rw [if_neg hAB]
    by_cases h : semAgree e A B
    · rw [if_pos h, if_neg]
      intro h2; apply hAB; funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hj; exact congrFun h2 k
      · exact h j hj
    · rw [if_neg h]


theorem liftM_trans {u w W : ℕ} (f : Fin u ↪ Fin w) (e : Fin w ↪ Fin W)
    (X : Matrix (Bits u) (Bits u) ℂ) : liftM (f.trans e) X = liftM e (liftM f X) := by
  ext A B
  simp only [liftM]
  have key : semAgree (f.trans e) A B ↔ semAgree e A B ∧ semAgree f (A ∘ e) (B ∘ e) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j ?_, fun k hk => h (e k) ?_⟩
      · rintro ⟨m, rfl⟩; exact hj ⟨f m, rfl⟩
      · rintro ⟨m, hm⟩; exact hk ⟨m, e.injective hm⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hje : j ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hje
        exact h2 k (by rintro ⟨m, rfl⟩; exact hj ⟨m, rfl⟩)
      · exact h1 j hje
  by_cases h1 : semAgree e A B
  · by_cases h2 : semAgree f (A ∘ e) (B ∘ e)
    · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun h => h2 (key.1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]

theorem gate_operator_eq {W : ℕ} (g : LocalGate W) : g.operator = liftM g.wires g.matrix := by
  ext A B
  simp only [LocalGate.operator, liftM]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem liftGate_operator {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) :
    (liftGate e g).operator = liftM e g.operator := by
  rw [gate_operator_eq, gate_operator_eq, ← liftM_trans]; rfl

/-! ## Operators of gate lists -/

/-- Operator of a gate list (chronological order). -/
def semOp {W : ℕ} (gs : List (LocalGate W)) : Matrix (Bits W) (Bits W) ℂ :=
  gs.foldl (fun U g => g.operator * U) 1

theorem semFoldl {W : ℕ} (gs : List (LocalGate W)) (U0 : Matrix (Bits W) (Bits W) ℂ) :
    gs.foldl (fun U g => g.operator * U) U0 = semOp gs * U0 := by
  induction gs generalizing U0 with
  | nil => simp [semOp]
  | cons g gs ih =>
    simp only [List.foldl_cons, semOp]
    rw [ih, ih (g.operator * 1), Matrix.mul_one, Matrix.mul_assoc]

theorem semOp_cons {W : ℕ} (g : LocalGate W) (gs : List (LocalGate W)) :
    semOp (g :: gs) = semOp gs * g.operator := by
  simp only [semOp, List.foldl_cons]
  rw [semFoldl, Matrix.mul_one]; rfl

theorem semOp_append {W : ℕ} (l1 l2 : List (LocalGate W)) :
    semOp (l1 ++ l2) = semOp l2 * semOp l1 := by
  simp only [semOp, List.foldl_append]
  rw [semFoldl]; rfl

theorem semOp_map_lift {w W : ℕ} (e : Fin w ↪ Fin W) (gs : List (LocalGate w)) :
    semOp (gs.map (liftGate e)) = liftM e (semOp gs) := by
  induction gs with
  | nil => simp [semOp, liftM_one]
  | cons g gs ih =>
    rw [List.map_cons, semOp_cons, semOp_cons, ih, liftGate_operator, liftM_mul]

theorem circuit_operator_eq {i o : ℕ} (C : Circuit i o) : C.operator = semOp C.gates := rfl

/-! ## Permutation matrices -/

/-- The matrix `|σ B⟩⟨B|` summed over `B`. -/
def permM {W : ℕ} (σ : Bits W → Bits W) : Matrix (Bits W) (Bits W) ℂ :=
  fun A B => if A = σ B then 1 else 0

theorem permM_mul {W : ℕ} (σ τ : Bits W → Bits W) : permM σ * permM τ = permM (σ ∘ τ) := by
  ext A B
  simp only [Matrix.mul_apply, permM, Function.comp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (τ B)]
  simp

theorem mul_permM_apply {W : ℕ} (X : Matrix (Bits W) (Bits W) ℂ) (σ : Bits W → Bits W)
    (A B : Bits W) : (X * permM σ) A B = X A (σ B) := by
  simp only [Matrix.mul_apply, permM, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (σ B)]
  simp

theorem permM_id {W : ℕ} : permM (id : Bits W → Bits W) = 1 := by
  ext A B; simp [permM, Matrix.one_apply]

/-- Action of a two-qubit permutation gate on basis strings. -/
def gateAct {W : ℕ} (π : Bits 2 → Bits 2) (c t : Fin W) (h : c ≠ t) (s : Bits W) : Bits W :=
  Function.extend (pairEmb c t h) (π (s ∘ pairEmb c t h)) s

theorem permGate_operator {W : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W) (h : c ≠ t) :
    (permGate π hπ c t h).operator = permM (gateAct π c t h) := by
  rw [gate_operator_eq]
  ext A B
  simp only [liftM, permM, gateAct, permGate, permMat]
  have key := semEq_ext_iff (pairEmb c t h) A (π (B ∘ pairEmb c t h)) B
  rw [semAgree_comm] at key
  simp only [key]
  by_cases h1 : semAgree (pairEmb c t h) A B <;>
    by_cases h2 : A ∘ pairEmb c t h = π (B ∘ pairEmb c t h) <;> simp [h1, h2] <;> assumption

theorem pairEmb_zero {W : ℕ} (c t : Fin W) (h : c ≠ t) : pairEmb c t h 0 = c := rfl

theorem pairEmb_one {W : ℕ} (c t : Fin W) (h : c ≠ t) : pairEmb c t h 1 = t := rfl

theorem gateAct_apply {W : ℕ} (π : Bits 2 → Bits 2) (c t : Fin W) (h : c ≠ t) (s : Bits W)
    (J : Fin W) :
    gateAct π c t h s J =
      if J = c then π (s ∘ pairEmb c t h) 0 else if J = t then π (s ∘ pairEmb c t h) 1 else s J := by
  unfold gateAct
  by_cases hc : J = c
  · rw [if_pos hc, hc]
    exact (pairEmb c t h).injective.extend_apply _ _ 0
  · rw [if_neg hc]
    by_cases ht : J = t
    · rw [if_pos ht, ht]
      exact (pairEmb c t h).injective.extend_apply _ _ 1
    · rw [if_neg ht]
      apply semExt_off
      rintro ⟨k, hk⟩
      fin_cases k
      · exact hc (by rw [← hk]; exact pairEmb_zero c t h)
      · exact ht (by rw [← hk]; exact pairEmb_one c t h)

theorem comp_pairEmb {W : ℕ} (c t : Fin W) (h : c ≠ t) (s : Bits W) :
    s ∘ pairEmb c t h = fun k => if k = 0 then s c else s t := by
  funext k; fin_cases k <;> rfl

/-! ## The CNOT and SWAP layers -/

theorem semNatAdd_ne_castAdd (W' : ℕ) (j k : Fin W') : Fin.natAdd W' j ≠ Fin.castAdd W' k :=
  fun h => castAdd_ne_natAdd W' k j h.symm

theorem cnotAct_apply (W' : ℕ) (j : Fin W') (s : Bits (W' + W')) (J : Fin (W' + W')) :
    gateAct cnotMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s J =
      if J = Fin.natAdd W' j then xor (s (Fin.castAdd W' j)) (s (Fin.natAdd W' j)) else s J := by
  rw [gateAct_apply, comp_pairEmb]
  by_cases hc : J = Fin.castAdd W' j
  · rw [if_pos hc, if_neg (by rw [hc]; exact castAdd_ne_natAdd W' j j), hc]; rfl
  · rw [if_neg hc]
    by_cases ht : J = Fin.natAdd W' j
    · rw [if_pos ht, if_pos ht]; rfl
    · rw [if_neg ht, if_neg ht]

theorem swapAct_apply (W' : ℕ) (j : Fin W') (s : Bits (W' + W')) (J : Fin (W' + W')) :
    gateAct swapMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s J =
      if J = Fin.castAdd W' j then s (Fin.natAdd W' j)
      else if J = Fin.natAdd W' j then s (Fin.castAdd W' j) else s J := by
  rw [gateAct_apply, comp_pairEmb]
  by_cases hc : J = Fin.castAdd W' j
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]
    by_cases ht : J = Fin.natAdd W' j
    · rw [if_pos ht, if_pos ht]; rfl
    · rw [if_neg ht, if_neg ht]

/-- Partial CNOT layer action (wires in `l`). -/
def cnL {W' : ℕ} (l : List (Fin W')) (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (leftBits s)
    (fun k => if k ∈ l then xor (s (Fin.natAdd W' k)) (s (Fin.castAdd W' k)) else s (Fin.natAdd W' k))

/-- Partial SWAP layer action (wires in `l`). -/
def swL {W' : ℕ} (l : List (Fin W')) (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (fun k => if k ∈ l then s (Fin.natAdd W' k) else s (Fin.castAdd W' k))
    (fun k => if k ∈ l then s (Fin.castAdd W' k) else s (Fin.natAdd W' k))

theorem appendBits_castAdd {a b : ℕ} (x : Bits a) (y : Bits b) (k : Fin a) :
    appendBits x y (Fin.castAdd b k) = x k := by simp [-Fin.natAdd_eq_addNat, appendBits]

theorem appendBits_natAdd {a b : ℕ} (x : Bits a) (y : Bits b) (k : Fin b) :
    appendBits x y (Fin.natAdd a k) = y k := by simp [-Fin.natAdd_eq_addNat, appendBits]

theorem cnL_nil {W' : ℕ} : (cnL ([] : List (Fin W'))) = id := by
  funext s J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J <;>
    simp [-Fin.natAdd_eq_addNat, cnL, appendBits_castAdd, appendBits_natAdd, leftBits]

theorem swL_nil {W' : ℕ} : (swL ([] : List (Fin W'))) = id := by
  funext s J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J <;>
    simp [-Fin.natAdd_eq_addNat, swL, appendBits_castAdd, appendBits_natAdd]

theorem cnL_step {W' : ℕ} (j : Fin W') (l : List (Fin W')) (hj : j ∉ l) (s : Bits (W' + W')) :
    cnL l (gateAct cnotMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s) =
      cnL (j :: l) s := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp [-Fin.natAdd_eq_addNat, cnL, appendBits_castAdd, leftBits, cnotAct_apply, castAdd_ne_natAdd]
  · simp only [cnL, appendBits_natAdd, cnotAct_apply, semNatAdd_ne_castAdd, if_false,
      List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, Bool.xor_comm]
    · have : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, this, castAdd_ne_natAdd]

theorem swL_step {W' : ℕ} (j : Fin W') (l : List (Fin W')) (hj : j ∉ l) (s : Bits (W' + W')) :
    swL l (gateAct swapMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s) =
      swL (j :: l) s := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [swL, appendBits_castAdd, swapAct_apply, List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, semNatAdd_ne_castAdd]
    · have h1 : Fin.castAdd W' k ≠ Fin.castAdd W' j := fun h => hk (Fin.castAdd_inj.1 h)
      have h2 : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, h1, h2, castAdd_ne_natAdd, semNatAdd_ne_castAdd]
  · simp only [swL, appendBits_natAdd, swapAct_apply, List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, semNatAdd_ne_castAdd]
    · have h1 : Fin.castAdd W' k ≠ Fin.castAdd W' j := fun h => hk (Fin.castAdd_inj.1 h)
      have h2 : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, h1, h2, castAdd_ne_natAdd, semNatAdd_ne_castAdd]

theorem cnot_foldl {W' : ℕ} (l : List (Fin W')) (hl : l.Nodup) (τ : Bits (W' + W') → Bits (W' + W')) :
    (l.map (cnotGate W')).foldl (fun U g => g.operator * U) (permM τ) = permM (cnL l ∘ τ) := by
  induction l generalizing τ with
  | nil => simp [-Fin.natAdd_eq_addNat, cnL_nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.foldl_cons, cnotGate, permGate_operator, permM_mul, ih hl.2]
    congr 1
    funext s
    exact cnL_step j l hl.1 (τ s)

theorem swap_foldl {W' : ℕ} (l : List (Fin W')) (hl : l.Nodup) (τ : Bits (W' + W') → Bits (W' + W')) :
    (l.map (swapGate W')).foldl (fun U g => g.operator * U) (permM τ) = permM (swL l ∘ τ) := by
  induction l generalizing τ with
  | nil => simp [-Fin.natAdd_eq_addNat, swL_nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.foldl_cons, swapGate, permGate_operator, permM_mul, ih hl.2]
    congr 1
    funext s
    exact swL_step j l hl.1 (τ s)

/-- Full CNOT layer: area 2 ^= area 1. -/
def cnAll {W' : ℕ} (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (leftBits s) (fun k => xor (s (Fin.natAdd W' k)) (s (Fin.castAdd W' k)))

/-- Full SWAP layer: exchange the areas. -/
def swAll {W' : ℕ} (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (rightBits s) (leftBits s)

theorem semOp_cnotLayer (W' : ℕ) : semOp (cnotLayer W') = permM (cnAll (W' := W')) := by
  rw [semOp, cnotLayer, List.ofFn_eq_map, ← permM_id, cnot_foldl _ (List.nodup_finRange W')]
  congr 1
  funext s
  simp [-Fin.natAdd_eq_addNat, cnL, cnAll]

theorem semOp_swapLayer (W' : ℕ) : semOp (swapLayer W') = permM (swAll (W' := W')) := by
  rw [semOp, swapLayer, List.ofFn_eq_map, ← permM_id, swap_foldl _ (List.nodup_finRange W')]
  congr 1
  funext s
  simp only [Function.comp_apply, id]
  unfold swL
  simp only [List.mem_finRange, if_true]; rfl

/-! ## Initializer and the run formula -/

/-- The basis string prepared by the initializer on classical input `a`. -/
def vstr {i o : ℕ} (C : Circuit i o) (a : Bits i) : Bits C.width :=
  Function.extend C.inputWire a (fun _ => false)

theorem initializer_eq {i o : ℕ} (C : Circuit i o) (A : Bits C.width) (a : Bits i) :
    C.initializer A a = if A = vstr C a then 1 else 0 := by
  have key := semEq_ext_iff C.inputWire A a (fun _ => false)
  unfold Circuit.initializer vstr
  simp only [semAgree] at key
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; rw [key]; exact ⟨h1.1, fun j hj => (h1.2 j hj).symm⟩
  · exfalso; apply h1; rw [key] at h2; exact ⟨h2.1, fun j hj => (h2.2 j hj).symm⟩
  · rfl

theorem mul_initializer_apply {i o : ℕ} (C : Circuit i o)
    (X : Matrix (Bits C.width) (Bits C.width) ℂ) (A : Bits C.width) (a : Bits i) :
    (X * C.initializer) A a = X A (vstr C a) := by
  simp only [Matrix.mul_apply, initializer_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (vstr C a)]; simp

theorem semSandwich {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (ρ : Matrix β β ℂ)
    (A B : α) : (M * ρ * M.conjTranspose) A B = ∑ a, ∑ b, M A a * ρ a b * star (M B b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Explicit form of `Circuit.run`. -/
theorem run_eq {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits o) :
    C.run ρ x y = ∑ A, ∑ B, if (A ∘ C.outputWire = x ∧ B ∘ C.outputWire = y ∧
        ∀ j, j ∉ Set.range C.outputWire → A j = B j) then
      ∑ a, ∑ b, C.operator A (vstr C a) * ρ a b * star (C.operator B (vstr C b)) else 0 := by
  have hσ : C.operator * (C.initializer * ρ * C.initializer.conjTranspose) *
      C.operator.conjTranspose = (C.operator * C.initializer) * ρ *
      (C.operator * C.initializer).conjTranspose := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold Circuit.run
  rw [hσ]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [semSandwich]
  simp only [mul_initializer_apply]

theorem appendBits_left_right {a b : ℕ} (X : Bits (a + b)) :
    appendBits (leftBits X) (rightBits X) = X := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · rw [appendBits_castAdd]; rfl
  · rw [appendBits_natAdd]; rfl

theorem eq_appendBits_iff {a b : ℕ} (X : Bits (a + b)) (x : Bits a) (z : Bits b) :
    X = appendBits x z ↔ leftBits X = x ∧ rightBits X = z := by
  constructor
  · rintro rfl
    exact ⟨funext fun k => appendBits_castAdd x z k, funext fun k => appendBits_natAdd x z k⟩
  · rintro ⟨rfl, rfl⟩; exact (appendBits_left_right X).symm

theorem run_marginalCircuit {i o : ℕ} (C : Circuit i (o + o)) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (marginalCircuit C).run ρ = firstMarginal (C.run ρ) := by
  ext x y
  simp only [firstMarginal]
  rw [run_eq]
  simp_rw [run_eq]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  symm
  set S := ∑ a, ∑ b, C.operator A (vstr C a) * ρ a b * star (C.operator B (vstr C b)) with hS
  have hS' : (∑ a, ∑ b, (marginalCircuit C).operator A (vstr (marginalCircuit C) a) * ρ a b *
      star ((marginalCircuit C).operator B (vstr (marginalCircuit C) b))) = S := rfl
  rw [hS']
  set ow := C.outputWire
  have hl : ∀ X : Bits C.width, X ∘ (marginalCircuit C).outputWire = leftBits (X ∘ ow) := fun X => rfl
  rw [Finset.sum_eq_single (rightBits (A ∘ ow))]
  · congr 1
    apply propext
    rw [eq_appendBits_iff, eq_appendBits_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4⟩
      refine ⟨h1, h2, fun j hj => ?_⟩
      by_cases hjr : j ∈ Set.range ow
      · obtain ⟨J, rfl⟩ := hjr
        revert hj
        refine Fin.addCases (fun k => ?_) (fun k => ?_) J
        · intro hj; exact absurd ⟨k, rfl⟩ hj
        · intro _
          have := congrFun h3 k
          simp only [rightBits, Function.comp_apply] at this
          exact this.symm
      · exact h4 j hjr
    · rintro ⟨h1, h2, h4⟩
      have hR : rightBits (B ∘ ow) = rightBits (A ∘ ow) := by
        funext k
        simp only [rightBits, Function.comp_apply]
        refine (h4 _ ?_).symm
        rintro ⟨m, hm⟩
        have := ow.injective hm
        exact semNatAdd_ne_castAdd o k m this.symm
      refine ⟨⟨h1, rfl⟩, ⟨h2, hR⟩, fun j hj => h4 j ?_⟩
      rintro ⟨m, rfl⟩; exact hj ⟨_, rfl⟩
  · intro z _ hz
    rw [if_neg]
    rintro ⟨h1, -⟩
    rw [eq_appendBits_iff] at h1
    exact hz h1.2.symm
  · simp

/-! ## Padding and the doubled register -/

/-- Pad a `w`-bit string with zeros to `W'` bits. -/
def pad {w W' : ℕ} (hW : w ≤ W') (c : Bits w) : Bits W' :=
  Function.extend (Fin.castLEEmb hW) c (fun _ => false)

theorem pad_castLE {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (k : Fin w) :
    pad hW c (Fin.castLE hW k) = c k :=
  (Fin.castLEEmb hW).injective.extend_apply c _ k

theorem pad_off {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (k : Fin W')
    (hk : ∀ m : Fin w, Fin.castLE hW m ≠ k) : pad hW c k = false :=
  semExt_off (Fin.castLEEmb hW) c _ k (by rintro ⟨m, hm⟩; exact hk m hm)

theorem pad_inj {w W' : ℕ} (hW : w ≤ W') {c d : Bits w} (h : pad hW c = pad hW d) : c = d := by
  funext k; rw [← pad_castLE hW c k, ← pad_castLE hW d k, h]

theorem castLE_or {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    (∃ m : Fin w, Fin.castLE hW m = k) ∨ ∀ m : Fin w, Fin.castLE hW m ≠ k := by
  by_cases h : ∃ m : Fin w, Fin.castLE hW m = k
  · exact Or.inl h
  · exact Or.inr (fun m hm => h ⟨m, hm⟩)

theorem emb1_apply {w W' : ℕ} (hW : w ≤ W') (k : Fin w) :
    emb1 W' hW k = Fin.castAdd W' (Fin.castLE hW k) := rfl

theorem emb2_apply {w W' : ℕ} (hW : w ≤ W') (k : Fin w) :
    emb2 W' hW k = Fin.natAdd W' (Fin.castLE hW k) := rfl

theorem app_emb1 {w W' : ℕ} (hW : w ≤ W') (P Q : Bits W') (k : Fin w) :
    appendBits P Q (emb1 W' hW k) = P (Fin.castLE hW k) := by
  rw [emb1_apply, appendBits_castAdd]

theorem app_emb2 {w W' : ℕ} (hW : w ≤ W') (P Q : Bits W') (k : Fin w) :
    appendBits P Q (emb2 W' hW k) = Q (Fin.castLE hW k) := by
  rw [emb2_apply, appendBits_natAdd]

theorem app_pad_comp_emb1 {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (Q : Bits W') :
    appendBits (pad hW c) Q ∘ emb1 W' hW = c := by
  funext k; simp only [Function.comp_apply, app_emb1, pad_castLE]

theorem app_pad_comp_emb2 {w W' : ℕ} (hW : w ≤ W') (P : Bits W') (c : Bits w) :
    appendBits P (pad hW c) ∘ emb2 W' hW = c := by
  funext k; simp only [Function.comp_apply, app_emb2, pad_castLE]

theorem castAdd_mem_range_emb1 {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    Fin.castAdd W' k ∈ Set.range (emb1 W' hW) ↔ ∃ m : Fin w, Fin.castLE hW m = k := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, Fin.castAdd_inj.1 hm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩

theorem natAdd_not_mem_range_emb1 {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    Fin.natAdd W' k ∉ Set.range (emb1 W' hW) := by
  rintro ⟨m, hm⟩; exact castAdd_ne_natAdd W' _ _ hm

theorem ext_emb1_app_pad {w W' : ℕ} (hW : w ≤ W') (c1 c : Bits w) (Q : Bits W') :
    Function.extend (emb1 W' hW) c1 (appendBits (pad hW c) Q) = appendBits (pad hW c1) Q := by
  symm
  rw [semEq_ext_iff]
  refine ⟨app_pad_comp_emb1 hW c1 Q, fun J hJ => ?_⟩
  revert hJ
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · intro hJ
    rw [castAdd_mem_range_emb1] at hJ
    rw [appendBits_castAdd, appendBits_castAdd, pad_off hW c k (fun m hm => hJ ⟨m, hm⟩),
      pad_off hW c1 k (fun m hm => hJ ⟨m, hm⟩)]
  · intro _
    rw [appendBits_natAdd, appendBits_natAdd]

theorem liftM_pad {w W' : ℕ} (hW : w ≤ W') (U : Matrix (Bits w) (Bits w) ℂ) (A : Bits (W' + W'))
    (c : Bits w) (Q : Bits W') :
    liftM (emb1 W' hW) U A (appendBits (pad hW c) Q) =
      ∑ c1, if A = appendBits (pad hW c1) Q then U c1 c else 0 := by
  have hc : ∀ c1, (A = appendBits (pad hW c1) Q) ↔
      (A ∘ emb1 W' hW = c1 ∧ semAgree (emb1 W' hW) (appendBits (pad hW c) Q) A) := by
    intro c1
    rw [← ext_emb1_app_pad hW c1 c Q, semEq_ext_iff]
  simp only [liftM, app_pad_comp_emb1]
  by_cases hA : semAgree (emb1 W' hW) A (appendBits (pad hW c) Q)
  · rw [if_pos hA]
    rw [Finset.sum_eq_single (A ∘ emb1 W' hW)]
    · rw [if_pos ((hc _).2 ⟨rfl, (semAgree_comm _ _ _).1 hA⟩)]
    · intro c1 _ hne
      rw [if_neg]; intro h; exact hne ((hc c1).1 h).1.symm
    · simp
  · rw [if_neg hA]
    symm; apply Finset.sum_eq_zero
    intro c1 _
    rw [if_neg]; intro h; exact hA ((semAgree_comm _ _ _).1 ((hc c1).1 h).2)

/-- The padded initial string of the doubled register. -/
def vstr2 {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) : Bits (W' + W') :=
  appendBits (pad hW (vstr C a)) (fun _ => false)

theorem vstr2_eq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr2 C W' hW a = Function.extend (⇑(C.inputWire.trans (emb1 W' hW))) a (fun _ => false) := by
  unfold vstr2
  rw [semEq_ext_iff]
  constructor
  · funext m
    show appendBits _ _ (emb1 W' hW (C.inputWire m)) = a m
    rw [app_emb1, pad_castLE]
    exact congrFun (semExt_comp C.inputWire a _) m
  · intro J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, vstr, semExt_off]
        rintro ⟨m', rfl⟩; exact hJ ⟨m', rfl⟩
      · rw [pad_off hW _ k hk]
    · intro _; rw [appendBits_natAdd]

theorem vstr_meas {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr (measCircuit C W' hW) a = vstr2 C W' hW a := by
  rw [vstr2_eq]; rfl

theorem vstr_double {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr (doubleCircuit C W' hW) a = vstr2 C W' hW a := by
  rw [vstr2_eq]; rfl

theorem cnAll_app {W' : ℕ} (P : Bits W') :
    cnAll (appendBits P (fun _ => false)) = appendBits P P := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [cnAll, appendBits_castAdd, leftBits]
  · simp only [cnAll, appendBits_natAdd, appendBits_castAdd, Bool.false_xor]

theorem swAll_app {W' : ℕ} (P Q : Bits W') : swAll (appendBits P Q) = appendBits Q P := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [swAll, appendBits_castAdd, rightBits, appendBits_natAdd]
  · simp only [swAll, appendBits_natAdd, leftBits, appendBits_castAdd]

/-- Operator of the measure-first circuit, typed on the doubled register. -/
def measOp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Matrix (Bits (W' + W')) (Bits (W' + W')) ℂ := (measCircuit C W' hW).operator

/-- Operator of the doubled circuit, typed on the doubled register. -/
def doubleOp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Matrix (Bits (W' + W')) (Bits (W' + W')) ℂ := (doubleCircuit C W' hW).operator

theorem meas_operator {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    measOp C W' hW = liftM (emb1 W' hW) C.operator * permM cnAll := by
  unfold measOp
  rw [circuit_operator_eq]
  show semOp (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))) = _
  rw [semOp_append, semOp_map_lift, semOp_cnotLayer]; rfl

theorem double_operator {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    doubleOp C W' hW =
      (liftM (emb1 W' hW) C.operator * permM swAll) * (liftM (emb1 W' hW) C.operator * permM cnAll) := by
  unfold doubleOp
  rw [circuit_operator_eq]
  show semOp (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
    C.gates.map (liftGate (emb1 W' hW))) = _
  rw [semOp_append, semOp_append, semOp_append, semOp_map_lift, semOp_cnotLayer, semOp_swapLayer,
    ← circuit_operator_eq]
  simp only [Matrix.mul_assoc]

theorem meas_entry {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (A : Bits (measCircuit C W' hW).width) (a : Bits i) :
    (measCircuit C W' hW).operator A (vstr (measCircuit C W' hW) a) =
      measOp C W' hW A (vstr2 C W' hW a) := by
  rw [vstr_meas]; rfl

theorem double_entry {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (A : Bits (doubleCircuit C W' hW).width) (a : Bits i) :
    (doubleCircuit C W' hW).operator A (vstr (doubleCircuit C W' hW) a) =
      doubleOp C W' hW A (vstr2 C W' hW a) := by
  rw [vstr_double]; rfl

/-- Final vector of the measure-first circuit. -/
theorem psi_meas {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (A : Bits (W' + W'))
    (a : Bits i) :
    measOp C W' hW A (vstr2 C W' hW a) =
      ∑ c1, if A = appendBits (pad hW c1) (pad hW (vstr C a)) then C.operator c1 (vstr C a) else 0 := by
  rw [meas_operator, mul_permM_apply, vstr2, cnAll_app, liftM_pad]

/-- Final vector of the doubled circuit. -/
theorem psi_double {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (A : Bits (W' + W'))
    (a : Bits i) :
    doubleOp C W' hW A (vstr2 C W' hW a) =
      ∑ q : Bits C.width × Bits C.width,
        if A = appendBits (pad hW q.1) (pad hW q.2) then
          C.operator q.1 (vstr C a) * C.operator q.2 (vstr C a) else 0 := by
  rw [double_operator, Matrix.mul_apply]
  simp only [mul_permM_apply, vstr2, cnAll_app, liftM_pad, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [swAll_app, liftM_pad, Finset.sum_mul, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-! ## Summation helpers -/

theorem semSum4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ A, ∑ B, ∑ a, ∑ b, f A B a b) = ∑ a, ∑ b, ∑ A, ∑ B, f A B a b := by
  calc (∑ A, ∑ B, ∑ a, ∑ b, f A B a b) = ∑ A, ∑ a, ∑ B, ∑ b, f A B a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ A, ∑ a, ∑ b, ∑ B, f A B a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ a, ∑ A, ∑ b, ∑ B, f A B a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ A, ∑ B, f A B a b := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem semSumInd {κ : Type} [Fintype κ] {W : ℕ} (P : κ → Bits W) (h : κ → ℂ) (g : Bits W → ℂ) :
    (∑ A, (∑ q, if A = P q then h q else 0) * g A) = ∑ q, h q * g (P q) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem semSumIndStar {κ : Type} [Fintype κ] {W : ℕ} (P : κ → Bits W) (h : κ → ℂ)
    (g : Bits W → ℂ) :
    (∑ B, star (∑ q, if B = P q then h q else 0) * g B) = ∑ q, star (h q) * g (P q) := by
  have : ∀ B, star (∑ q, if B = P q then h q else 0) = ∑ q, if B = P q then star (h q) else 0 := by
    intro B; rw [star_sum]; refine Finset.sum_congr rfl (fun q _ => ?_); split_ifs <;> simp
  simp_rw [this]
  exact semSumInd P (fun q => star (h q)) g

theorem semIteSum2 {α β : Type} [Fintype α] [Fintype β] (c : Prop) [Decidable c] (X : α → β → ℂ) :
    (if c then ∑ a, ∑ b, X a b else 0) = ∑ a, ∑ b, if c then X a b else 0 := by
  split_ifs <;> simp

theorem ketbra_basis_collapse {α : Type} [Fintype α] [DecidableEq α] (a : α) (f g : α → ℂ) :
    (∑ a', ∑ b', f a' * ketbra (basisVector a) a' b' * g b') = f a * g a := by
  simp only [ketbra, basisVector]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem appendBits_eq_iff' {a b : ℕ} (u : Bits a) (v : Bits b) (X : Bits (a + b)) :
    appendBits u v = X ↔ u = leftBits X ∧ v = rightBits X := by
  rw [eq_comm, eq_appendBits_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

theorem vstr_inj {i o : ℕ} (C : Circuit i o) {a b : Bits i} (h : vstr C a = vstr C b) : a = b := by
  have ha := semExt_comp C.inputWire a (fun _ => false)
  have hb := semExt_comp C.inputWire b (fun _ => false)
  unfold vstr at h
  rw [← ha, ← hb, h]

/-! ## Output conditions on padded strings -/

theorem meas_out_comp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (c : Bits C.width)
    (Q : Bits W') :
    appendBits (pad hW c) Q ∘ (C.outputWire.trans (emb1 W' hW)) = c ∘ C.outputWire := by
  funext j
  show appendBits _ _ (emb1 W' hW (C.outputWire j)) = _
  rw [app_emb1, pad_castLE]; rfl

theorem meas_agree {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (c d u u' : Bits C.width) :
    (∀ J, J ∉ Set.range (C.outputWire.trans (emb1 W' hW)) →
        appendBits (pad hW c) (pad hW u) J = appendBits (pad hW d) (pad hW u') J) ↔
      ((∀ k, k ∉ Set.range C.outputWire → c k = d k) ∧ u = u') := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h (emb1 W' hW k) (by
        rintro ⟨m, hm⟩
        exact hk ⟨m, (emb1 W' hW).injective hm⟩)
      rwa [app_emb1, app_emb1, pad_castLE, pad_castLE] at this
    · apply pad_inj hW
      funext k
      have := h (Fin.natAdd W' k) (by
        rintro ⟨m, hm⟩; exact castAdd_ne_natAdd W' _ _ hm)
      rwa [appendBits_natAdd, appendBits_natAdd] at this
  · rintro ⟨h1, rfl⟩ J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd, appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h1 m (by rintro ⟨j, rfl⟩; exact hJ ⟨j, rfl⟩)
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]
    · intro _; rw [appendBits_natAdd, appendBits_natAdd]

theorem double_out_comp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (c1 c2 : Bits C.width) :
    appendBits (pad hW c1) (pad hW c2) ∘ doubleOut C W' hW =
      appendBits (c2 ∘ C.outputWire) (c1 ∘ C.outputWire) := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · rw [Function.comp_apply, appendBits_castAdd]
    show appendBits _ _ (Fin.append _ _ (Fin.castAdd o k)) = _
    rw [Fin.append_left, app_emb2, pad_castLE]; rfl
  · rw [Function.comp_apply, appendBits_natAdd]
    show appendBits _ _ (Fin.append _ _ (Fin.natAdd o k)) = _
    rw [Fin.append_right, app_emb1, pad_castLE]; rfl

theorem doubleOut_castAdd {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (k : Fin o) :
    doubleOut C W' hW (Fin.castAdd o k) = emb2 W' hW (C.outputWire k) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)) (Fin.castAdd o k) = _
  exact Fin.append_left _ _ k

theorem doubleOut_natAdd {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (k : Fin o) :
    doubleOut C W' hW (Fin.natAdd o k) = emb1 W' hW (C.outputWire k) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)) (Fin.natAdd o k) = _
  exact Fin.append_right _ _ k

theorem emb1_mem_doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (m : Fin C.width) :
    emb1 W' hW m ∈ Set.range (doubleOut C W' hW) ↔ m ∈ Set.range C.outputWire := by
  constructor
  · rintro ⟨J, hJ⟩
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [doubleOut_castAdd] at hJ
      exact absurd hJ.symm (castAdd_ne_natAdd W' _ _)
    · intro hJ
      rw [doubleOut_natAdd] at hJ
      exact ⟨k, (emb1 W' hW).injective hJ⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Fin.natAdd o k, ?_⟩
    rw [doubleOut_natAdd]

theorem emb2_mem_doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (m : Fin C.width) :
    emb2 W' hW m ∈ Set.range (doubleOut C W' hW) ↔ m ∈ Set.range C.outputWire := by
  constructor
  · rintro ⟨J, hJ⟩
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [doubleOut_castAdd] at hJ
      exact ⟨k, (emb2 W' hW).injective hJ⟩
    · intro hJ
      rw [doubleOut_natAdd] at hJ
      exact absurd hJ (castAdd_ne_natAdd W' _ _)
  · rintro ⟨k, rfl⟩
    refine ⟨Fin.castAdd o k, ?_⟩
    rw [doubleOut_castAdd]

theorem double_agree {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (c1 c2 d1 d2 : Bits C.width) :
    (∀ J, J ∉ Set.range (doubleOut C W' hW) →
        appendBits (pad hW c1) (pad hW c2) J = appendBits (pad hW d1) (pad hW d2) J) ↔
      ((∀ k, k ∉ Set.range C.outputWire → c1 k = d1 k) ∧
        (∀ k, k ∉ Set.range C.outputWire → c2 k = d2 k)) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h (emb1 W' hW k) (by rw [emb1_mem_doubleOut]; exact hk)
      rwa [app_emb1, app_emb1, pad_castLE, pad_castLE] at this
    · have := h (emb2 W' hW k) (by rw [emb2_mem_doubleOut]; exact hk)
      rwa [app_emb2, app_emb2, pad_castLE, pad_castLE] at this
  · rintro ⟨h1, h2⟩ J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd, appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h1 m (fun hm => hJ ((emb1_mem_doubleOut C W' hW m).2 hm))
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]
    · intro hJ
      rw [appendBits_natAdd, appendBits_natAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h2 m (fun hm => hJ ((emb2_mem_doubleOut C W' hW m).2 hm))
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]

/-! ## Collapsing the indicator sums -/

theorem semSumG {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W) (P' : κ' → Bits W)
    (h : κ → ℂ) (h' : κ' → ℂ) (G : Bits W → Bits W → ℂ) :
    (∑ A, ∑ B, (∑ c, if A = P c then h c else 0) * G A B *
        star (∑ d, if B = P' d then h' d else 0)) =
      ∑ c, ∑ d, h c * G (P c) (P' d) * star (h' d) := by
  calc (∑ A, ∑ B, (∑ c, if A = P c then h c else 0) * G A B *
        star (∑ d, if B = P' d then h' d else 0))
        = ∑ A, (∑ c, if A = P c then h c else 0) *
            ∑ B, star (∑ d, if B = P' d then h' d else 0) * G A B := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun B _ => by ring)
    _ = ∑ A, (∑ c, if A = P c then h c else 0) * ∑ d, star (h' d) * G A (P' d) := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [semSumIndStar P' h' (G A)]
    _ = ∑ c, h c * ∑ d, star (h' d) * G (P c) (P' d) :=
          semSumInd P h (fun A => ∑ d, star (h' d) * G A (P' d))
    _ = ∑ c, ∑ d, h c * G (P c) (P' d) * star (h' d) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)

theorem semSumIte {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W)
    (P' : κ' → Bits W) (h : κ → ℂ) (h' : κ' → ℂ) (R : Bits W → Bits W → Prop)
    [∀ A B, Decidable (R A B)] (r : ℂ) :
    (∑ A, ∑ B, if R A B then (∑ c, if A = P c then h c else 0) * r *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      ∑ c, ∑ d, if R (P c) (P' d) then h c * r * star (h' d) else 0 := by
  have e1 : ∀ A B, (if R A B then (∑ c, if A = P c then h c else 0) * r *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      (∑ c, if A = P c then h c else 0) * (if R A B then r else 0) *
        star (∑ d, if B = P' d then h' d else 0) := by
    intro A B; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => e1 A B))]
  rw [semSumG P P' h h' (fun A B => if R A B then r else 0)]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  split_ifs <;> simp

theorem semSumIte1 {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W)
    (P' : κ' → Bits W) (h : κ → ℂ) (h' : κ' → ℂ) (R : Bits W → Bits W → Prop)
    [∀ A B, Decidable (R A B)] :
    (∑ A, ∑ B, if R A B then (∑ c, if A = P c then h c else 0) *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      ∑ c, ∑ d, if R (P c) (P' d) then h c * star (h' d) else 0 := by
  have := semSumIte P P' h h' R 1
  simp only [mul_one] at this
  exact this

theorem semSum4' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem semIteMulIte (P Q : Prop) [Decidable P] [Decidable Q] (X Y : ℂ) :
    (if P then X else 0) * (if Q then Y else 0) = if P ∧ Q then X * Y else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem semIteCongr (P Q : Prop) [Decidable P] [Decidable Q] (X Y : ℂ) (hPQ : P ↔ Q)
    (hXY : X = Y) : (if P then X else 0) = if Q then Y else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (hPQ.1 hP), hXY]
  · rw [if_neg hP, if_neg (fun hQ => hP (hPQ.2 hQ))]

/-! ## Run formulas -/

theorem meas_run_formula {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits o) :
    (measCircuit C W' hW).run ρ x y = ∑ A : Bits (W' + W'), ∑ B : Bits (W' + W'),
      if (A ∘ (C.outputWire.trans (emb1 W' hW)) = x ∧ B ∘ (C.outputWire.trans (emb1 W' hW)) = y ∧
        ∀ j, j ∉ Set.range (C.outputWire.trans (emb1 W' hW)) → A j = B j) then
      ∑ a, ∑ b, measOp C W' hW A (vstr2 C W' hW a) * ρ a b *
        star (measOp C W' hW B (vstr2 C W' hW b)) else 0 := by
  rw [run_eq]
  simp only [meas_entry]
  rfl

theorem double_run_formula {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits (o + o)) :
    (doubleCircuit C W' hW).run ρ x y = ∑ A : Bits (W' + W'), ∑ B : Bits (W' + W'),
      if (A ∘ (doubleOut C W' hW) = x ∧ B ∘ (doubleOut C W' hW) = y ∧
        ∀ j, j ∉ Set.range (doubleOut C W' hW) → A j = B j) then
      ∑ a, ∑ b, doubleOp C W' hW A (vstr2 C W' hW a) * ρ a b *
        star (doubleOp C W' hW B (vstr2 C W' hW b)) else 0 := by
  rw [run_eq]
  simp only [double_entry]
  rfl

theorem run_basis {i o : ℕ} (C : Circuit i o) (a : Bits i) (x y : Bits o) :
    C.run (ketbra (basisVector a)) x y = ∑ A, ∑ B, if (A ∘ C.outputWire = x ∧
        B ∘ C.outputWire = y ∧ ∀ j, j ∉ Set.range C.outputWire → A j = B j) then
      C.operator A (vstr C a) * star (C.operator B (vstr C a)) else 0 := by
  rw [run_eq]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  split_ifs
  · exact ketbra_basis_collapse a (fun a' => C.operator A (vstr C a'))
      (fun b' => star (C.operator B (vstr C b')))
  · rfl

theorem run_measCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (measCircuit C W' hW).run ρ = C.run (dephase ρ) := by
  ext x y
  rw [meas_run_formula, run_eq]
  simp only [semIteSum2]
  refine (semSum4 _).trans (Eq.trans ?_ (semSum4 _).symm)
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  simp only [psi_meas]
  rw [semSumIte]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have hv : vstr C a = vstr C b ↔ a = b := ⟨vstr_inj C, congrArg _⟩
  simp only [dephase, meas_out_comp, meas_agree, hv]
  split_ifs <;> first | (exfalso; tauto) | (subst_vars; rfl) | simp

theorem run_doubleCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (a : Bits i) :
    (doubleCircuit C W' hW).run (ketbra (basisVector a)) =
      kronSplit (C.run (ketbra (basisVector a))) (C.run (ketbra (basisVector a))) := by
  ext x y
  rw [double_run_formula]
  have hc : ∀ A B : Bits (W' + W'), (∑ a', ∑ b', doubleOp C W' hW A (vstr2 C W' hW a') *
      ketbra (basisVector a) a' b' * star (doubleOp C W' hW B (vstr2 C W' hW b'))) =
      doubleOp C W' hW A (vstr2 C W' hW a) * star (doubleOp C W' hW B (vstr2 C W' hW a)) :=
    fun A B => ketbra_basis_collapse a (fun a' => doubleOp C W' hW A (vstr2 C W' hW a'))
      (fun b' => star (doubleOp C W' hW B (vstr2 C W' hW b')))
  simp only [hc]
  simp only [psi_double]
  rw [semSumIte1]
  simp only [kronSplit, run_basis, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [semSum4']
  refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ =>
    Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun v2 _ => ?_))))
  simp only [double_out_comp, appendBits_eq_iff', double_agree]
  rw [semIteMulIte]
  apply semIteCongr
  · tauto
  · simp only [star_mul']; ring

end QC
end InvariantMoneySecurity.Decomposition

-- ===== Solutions/QM/TMDefs.lean =====
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition
namespace QC

/-! Block view of circuit codes: every field of a serialized circuit is a unary number
`codeNat m = true^m false`, so a well-formed code is `(natSeq s).flatMap codeNat`. -/

/-- The unary fields of one gate: its field length, arity and wires. -/
def gateBlocks (g : ℕ × List ℕ) : List ℕ :=
  (g.1 + 1 + (g.2.map (· + 1)).sum) :: g.1 :: g.2

/-- All unary fields of a circuit shape, in serialization order. -/
def natSeq (s : CircuitShape) : List ℕ :=
  [s.1, s.2.1, s.2.2.1] ++ s.2.2.2.1 ++ s.2.2.2.2.1 ++ [s.2.2.2.2.2.length] ++
    s.2.2.2.2.2.flatMap gateBlocks

/-- Canonical serialization of a circuit shape. -/
def ser (s : CircuitShape) : List Bool := (natSeq s).flatMap codeNat

/-- Well-formed shapes: the wire lists have the announced lengths. -/
def ShapeWF (s : CircuitShape) : Prop :=
  s.2.2.2.1.length = s.1 ∧ s.2.2.2.2.1.length = s.2.1 ∧ ∀ g ∈ s.2.2.2.2.2, g.2.length = g.1

/-- Maximal runs of `true`, each terminated by a `false`; an unterminated final run is dropped. -/
def blocksAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | c, true :: bs => blocksAux (c + 1) bs
  | c, false :: bs => c :: blocksAux 0 bs

/-- Maximal runs of `true`, each terminated by a `false`. -/
def blocks (bs : List Bool) : List ℕ := blocksAux 0 bs

end QC
end InvariantMoneySecurity.Decomposition

-- ===== Solutions/QM/TMGlueProof.lean =====
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition
namespace QC

open Turing.MultiTapeTM

theorem tma_readNat_code (n : ℕ) (t : List Bool) : readNat (codeNat n ++ t) = some (n, t) := by
  induction n with
  | zero => simp [codeNat, readNat]
  | succ n ih =>
    simp only [codeNat, List.append_assoc, List.singleton_append] at ih ⊢
    simp [List.replicate_succ, readNat, ih]

theorem tma_readNat_eq {bs : List Bool} {n : ℕ} {t : List Bool} (h : readNat bs = some (n, t)) :
    bs = codeNat n ++ t := by
  induction bs generalizing n with
  | nil => simp [readNat] at h
  | cons b bs ih =>
    cases b with
    | false => simp [readNat] at h; obtain ⟨rfl, rfl⟩ := h; simp [codeNat]
    | true =>
      simp only [readNat] at h
      cases hr : readNat bs with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨m, t'⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hr]; simp [codeNat, List.replicate_succ]

theorem tma_readNats_code (L : List ℕ) (t : List Bool) :
    readNats L.length (L.flatMap codeNat ++ t) = some (L, t) := by
  induction L with
  | nil => simp [readNats]
  | cons a L ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readNats]
    simp [tma_readNat_code, ih]

theorem tma_readNats_eq {k : ℕ} {bs : List Bool} {L : List ℕ} {t : List Bool}
    (h : readNats k bs = some (L, t)) : bs = L.flatMap codeNat ++ t ∧ L.length = k := by
  induction k generalizing bs L with
  | zero => simp [readNats] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    simp only [readNats] at h
    cases h1 : readNat bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨a, t1⟩ := p
      cases h2 : readNats k t1 with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨L', t2⟩ := q
        simp [h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e, hl⟩ := ih h2
        rw [tma_readNat_eq h1, e]; simp [hl]


theorem tma_len_flat (L : List ℕ) : (L.flatMap codeNat).length = (L.map (· + 1)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [codeNat, ih]; omega

theorem tma_readBits_code (f t : List Bool) :
    readBits (codeNat f.length ++ f ++ t) = some (f, t) := by
  simp [readBits, List.append_assoc, tma_readNat_code]

theorem tma_readBits_eq {bs f t : List Bool} (h : readBits bs = some (f, t)) :
    bs = codeNat f.length ++ f ++ t := by
  simp only [readBits] at h
  cases h1 : readNat bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨k, tl⟩ := p
    simp only [h1] at h
    by_cases hk : k ≤ tl.length
    · simp [hk] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [tma_readNat_eq h1]
      simp [List.length_take, Nat.min_eq_left hk, List.append_assoc]
    · simp [hk] at h

theorem tma_gate_flat (g : ℕ × List ℕ) :
    (gateBlocks g).flatMap codeNat =
      codeNat (codeNat g.1 ++ g.2.flatMap codeNat).length ++ (codeNat g.1 ++ g.2.flatMap codeNat) := by
  obtain ⟨a, js⟩ := g
  simp only [gateBlocks, List.flatMap_cons, List.length_append, tma_len_flat]
  simp [codeNat]

theorem tma_readGates_code (gs : List (ℕ × List ℕ)) (hwf : ∀ g ∈ gs, g.2.length = g.1)
    (t : List Bool) :
    readGates gs.length ((gs.flatMap gateBlocks).flatMap codeNat ++ t) = some (gs, t) := by
  induction gs with
  | nil => simp [readGates]
  | cons g gs ih =>
    obtain ⟨a, js⟩ := g
    have hj : js.length = a := hwf (a, js) List.mem_cons_self
    have ih' := ih (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
    simp only [List.flatMap_cons, List.flatMap_append, List.length_cons, List.append_assoc]
    rw [tma_gate_flat]
    simp only [List.append_assoc, readGates]
    have hb := tma_readBits_code (codeNat a ++ js.flatMap codeNat)
      ((gs.flatMap gateBlocks).flatMap codeNat ++ t)
    simp only [List.append_assoc] at hb
    rw [hb]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tma_readNat_code]
    simp only [Option.bind_some]
    have := tma_readNats_code js []
    rw [hj, List.append_nil] at this
    rw [this]
    simp [ih']

theorem tma_readGates_eq {k : ℕ} {bs : List Bool} {gs : List (ℕ × List ℕ)} {t : List Bool}
    (h : readGates k bs = some (gs, t)) :
    bs = (gs.flatMap gateBlocks).flatMap codeNat ++ t ∧ gs.length = k ∧
      ∀ g ∈ gs, g.2.length = g.1 := by
  induction k generalizing bs gs with
  | zero => simp [readGates] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    simp only [readGates] at h
    cases h1 : readBits bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨fld, tl⟩ := p
      cases h2 : readNat fld with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨a, w⟩ := q
        cases h3 : readNats a w with
        | none => simp [h1, h2, h3] at h
        | some r =>
          obtain ⟨js, rest⟩ := r
          by_cases hr : rest = []
          · subst hr
            cases h4 : readGates k tl with
            | none => simp [h1, h2, h3, h4] at h
            | some u =>
              obtain ⟨gs', fin⟩ := u
              simp [h1, h2, h3, h4] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨e4, l4, w4⟩ := ih h4
              obtain ⟨e3, l3⟩ := tma_readNats_eq h3
              have e2 := tma_readNat_eq h2
              have e1 := tma_readBits_eq h1
              refine ⟨?_, by simp [l4], ?_⟩
              · rw [e1, e4, e2, e3]
                simp only [List.flatMap_cons, List.flatMap_append, List.append_nil]
                rw [tma_gate_flat]; simp [List.append_assoc]
              · intro g hg
                simp at hg
                rcases hg with rfl | hg
                · simpa using l3
                · exact w4 g hg
          · simp [h1, h2, h3, hr] at h

theorem tma_ser_eq (i o w : ℕ) (iw ow : List ℕ) (gs : List (ℕ × List ℕ)) :
    ser (i, o, w, iw, ow, gs) = codeNat i ++ (codeNat o ++ (codeNat w ++ (iw.flatMap codeNat ++
      (ow.flatMap codeNat ++ (codeNat gs.length ++ ((gs.flatMap gateBlocks).flatMap codeNat ++ [])))))) := by
  simp [ser, natSeq, List.flatMap_append, List.append_assoc]

theorem readCircuit_ser (s : CircuitShape) (hs : ShapeWF s) : readCircuit (ser s) = some s := by
  obtain ⟨i, o, w, iw, ow, gs⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  simp only at h1 h2 h3
  rw [tma_ser_eq]
  simp only [readCircuit]
  simp only [tma_readNat_code, Option.bind_eq_bind, Option.bind_some]
  rw [← h1, tma_readNats_code]; simp only [Option.bind_some]
  rw [← h2, tma_readNats_code]; simp only [Option.bind_some]
  rw [tma_readNat_code]; simp only [Option.bind_some]
  rw [tma_readGates_code gs h3]
  simp [h1, h2]

theorem readCircuit_eq_some {bs : List Bool} {s : CircuitShape}
    (h : readCircuit bs = some s) : bs = ser s ∧ ShapeWF s := by
  simp only [readCircuit] at h
  cases e1 : readNat bs with
  | none => simp [e1] at h
  | some p1 =>
  obtain ⟨i, s1⟩ := p1
  cases e2 : readNat s1 with
  | none => simp [e1, e2] at h
  | some p2 =>
  obtain ⟨o, s2⟩ := p2
  cases e3 : readNat s2 with
  | none => simp [e1, e2, e3] at h
  | some p3 =>
  obtain ⟨w, s3⟩ := p3
  cases e4 : readNats i s3 with
  | none => simp [e1, e2, e3, e4] at h
  | some p4 =>
  obtain ⟨iw, s4⟩ := p4
  cases e5 : readNats o s4 with
  | none => simp [e1, e2, e3, e4, e5] at h
  | some p5 =>
  obtain ⟨ow, s5⟩ := p5
  cases e6 : readNat s5 with
  | none => simp [e1, e2, e3, e4, e5, e6] at h
  | some p6 =>
  obtain ⟨k, s6⟩ := p6
  cases e7 : readGates k s6 with
  | none => simp [e1, e2, e3, e4, e5, e6, e7] at h
  | some p7 =>
  obtain ⟨gs, s7⟩ := p7
  by_cases h7 : s7 = []
  · subst h7
    simp [e1, e2, e3, e4, e5, e6, e7] at h
    subst h
    obtain ⟨f7, l7, w7⟩ := tma_readGates_eq e7
    obtain ⟨f5, l5⟩ := tma_readNats_eq e5
    obtain ⟨f4, l4⟩ := tma_readNats_eq e4
    refine ⟨?_, l4, l5, w7⟩
    rw [tma_ser_eq, tma_readNat_eq e1, tma_readNat_eq e2, tma_readNat_eq e3, f4, f5,
      tma_readNat_eq e6, f7, l7]
  · simp [e1, e2, e3, e4, e5, e6, e7, h7] at h

theorem shape_wf {i o : ℕ} (C : Circuit i o) : ShapeWF C.shape := by
  refine ⟨by simp [Circuit.shape], by simp [Circuit.shape], ?_⟩
  intro g hg
  simp [Circuit.shape] at hg
  obtain ⟨a, _, rfl⟩ := hg
  simp

theorem tma_blocksAux_code (c : ℕ) (m : ℕ) (rest : List Bool) :
    blocksAux c (codeNat m ++ rest) = (c + m) :: blocksAux 0 rest := by
  induction m generalizing c with
  | zero => simp [codeNat, blocksAux]
  | succ m ih =>
    have := ih (c + 1)
    simp only [codeNat, List.append_assoc, List.singleton_append] at this ⊢
    simp only [List.replicate_succ, List.cons_append, blocksAux]
    rw [this]; congr 1; omega

theorem blocks_flatMap_codeNat (L : List ℕ) (rest : List Bool) :
    blocks (L.flatMap codeNat ++ rest) = L ++ blocks rest := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [blocks] at ih ⊢
    simp only [List.flatMap_cons, List.append_assoc, tma_blocksAux_code, zero_add, ih,
      List.cons_append]


theorem tma_ptc_of_plain {f : List Bool → List Bool} (h : ComputableInPolyTime f encBits encBits) :
    QAlgorithms.Complexity.PolyTimeComputable f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2 h

theorem tma_ptc_comp {f g : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (hg : QAlgorithms.Complexity.PolyTimeComputable g) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => g (f x)) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hg
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime a b

theorem tma_ptc_tee {f : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => x ++ f x) := by
  obtain ⟨a⟩ := hf
  obtain ⟨T⟩ := Turing.TM2ComputableInPolyTime.tee a
  exact ⟨{ toTM2ComputableAux := T.toTM2ComputableAux, time := T.time, outputsFun := T.outputsFun }⟩

def tma_hmap (b : Bool) : List Bool := if b then [true, true] else [false]

theorem tma_enc_blocksAux (c : ℕ) (bs : List Bool) :
    encList encUnary (blocksAux c (bs ++ [false])) =
      (List.replicate c true ++ bs ++ [false]).flatMap tma_hmap := by
  induction bs generalizing c with
  | nil =>
    simp [blocksAux, frame]
    induction c with
    | zero => simp [tma_hmap]
    | succ c ih => simp [List.replicate_succ, tma_hmap, ih]
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [List.cons_append, blocksAux]
      rw [ih (c + 1)]
      simp [List.replicate_succ', List.append_assoc]
    | false =>
      simp only [List.cons_append, blocksAux, encList_cons]
      rw [ih 0]
      simp [frame, List.append_assoc, tma_hmap]
      induction c with
      | zero => simp
      | succ c ih2 => simp [List.replicate_succ, tma_hmap, ih2]

theorem tma_hmap_pt : ComputableTidilyInPolyTime (fun bs : List Bool => (bs ++ [false]).flatMap tma_hmap)
    encBits encBits := by
  have hl : ComputableTidilyInPolyTime (fun bs : List Bool => bs ++ [false]) encBits
      (encList encBool) := ComputableTidilyInPolyTime.bitsToList.comp (by fun_prop)
  have hf : ComputableTidilyInPolyTime (fun p : List Bool × Bool => tma_hmap p.2)
      (encPair encBits encBool) encBits :=
    (ComputableTidilyInPolyTime.of_finite tma_hmap).comp (ComputableTidilyInPolyTime.snd _ _)
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput hl hf

theorem tma_blocks_pt : ComputableTidilyInPolyTime (fun bs : List Bool => blocks (bs ++ [false]))
    encBits (encList encUnary) :=
  ComputableTidilyInPolyTime.append tma_hmap_pt (ComputableTidilyInPolyTime.const ([] : List Bool))
    (enc₂ := encBits) (fun bs => by simp [blocks, tma_enc_blocksAux])

theorem tma_idx_pt : ComputableTidilyInPolyTime (fun y : List Bool => y.idxOf false) encBits encUnary :=
  ComputableTidilyInPolyTime.idxOfWithInput (encA := encBool) ComputableTidilyInPolyTime.bitsToList
    (ComputableTidilyInPolyTime.const false)

theorem tma_ser_pt : ComputableTidilyInPolyTime (fun L : List ℕ => L.flatMap codeNat)
    (encList encUnary) encBits := by
  have hf : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => codeNat p.2)
      (encPair (encList encUnary) encUnary) encBits := by
    unfold codeNat; fun_prop
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id' hf

theorem tma_drop_pt {g : List Bool → ℕ} (hg : ComputableTidilyInPolyTime g encBits encUnary) :
    ComputableTidilyInPolyTime (fun y : List Bool => y.drop (g y)) encBits encBits :=
  ComputableTidilyInPolyTime.bitsDropWithInput ComputableTidilyInPolyTime.id' hg

theorem tma_succ_pt {g : List Bool → ℕ} (hg : ComputableTidilyInPolyTime g encBits encUnary) (k : ℕ) :
    ComputableTidilyInPolyTime (fun y => g y + k) encBits encUnary := by
  fun_prop

def tma_K (G : ℕ × List ℕ → List ℕ) (y : List Bool) : List Bool :=
  (G (y.idxOf false, blocks (unframe (y.drop (y.idxOf false + 1)) ++ [false]))).flatMap codeNat

theorem tma_K_pt (G : ℕ × List ℕ → List ℕ)
    (hG : ComputableInPolyTime G (encPair encUnary (encList encUnary)) (encList encUnary)) :
    ComputableTidilyInPolyTime (tma_K G) encBits encBits := by
  have h1 := tma_drop_pt (tma_succ_pt tma_idx_pt 1)
  have h2 := ComputableTidilyInPolyTime.unframe.comp h1
  have h3 := tma_blocks_pt.comp h2
  have h4 := tma_idx_pt.prod h3
  have h5 := hG.tidy.comp h4
  exact tma_ser_pt.comp h5

theorem tma_unframe_frame_append (w v : List Bool) : unframe (frame w ++ v) = w := by
  induction w with
  | nil => cases v <;> simp [frame, unframe]
  | cons b w ih => simp [frame, unframe] at ih ⊢; exact ih

theorem tma_frame_ptc {f : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => x ++ frame (f x)) := by
  apply tma_ptc_tee (f := fun x => frame (f x))
  apply tma_ptc_comp hf
  exact tma_ptc_of_plain (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.bitsFrame encBits))

theorem tma_idx_codeNat (n : ℕ) (v : List Bool) : (codeNat n ++ v).idxOf false = n := by
  simp only [codeNat, List.append_assoc, List.singleton_append]
  exact List.idxOf_false_replicate_append n v

theorem ptc_uniform_transform (f : List Bool → List Bool)
    (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (G : ℕ × List ℕ → List ℕ)
    (hG : ComputableInPolyTime G (encPair encUnary (encList encUnary)) (encList encUnary)) :
    ∃ F : List Bool → List Bool, QAlgorithms.Complexity.PolyTimeComputable F ∧
      ∀ n, F (codeNat n) = (G (n, blocks (f (codeNat n) ++ [false]))).flatMap codeNat := by
  refine ⟨fun x => tma_K G (x ++ frame (f x)), ?_, ?_⟩
  · exact tma_ptc_comp (tma_frame_ptc hf) (tma_ptc_of_plain (ComputableInPolyTime.of_tidy (tma_K_pt G hG)))
  · intro n
    simp only [tma_K, tma_idx_codeNat]
    have : List.drop (n + 1) (codeNat n ++ frame (f (codeNat n))) = frame (f (codeNat n)) := by
      have h := List.drop_left (l₁ := codeNat n) (l₂ := frame (f (codeNat n)))
      rwa [show (codeNat n).length = n + 1 by simp [codeNat]] at h
    rw [this]
    have h2 := tma_unframe_frame_append (f (codeNat n)) []
    rw [List.append_nil] at h2
    rw [h2]

def tma_N2 (y : List Bool) : ℕ := (y.drop (y.idxOf false + 1)).idxOf false

def tma_K2 (H : (ℕ × ℕ) × List Bool → List Bool) (y : List Bool) : List Bool :=
  H ((y.idxOf false, tma_N2 y), unframe (y.drop (y.idxOf false + tma_N2 y + 2)))

theorem tma_K2_pt (H : (ℕ × ℕ) × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encPair (encPair encUnary encUnary) encBits) encBits) :
    ComputableTidilyInPolyTime (tma_K2 H) encBits encBits := by
  have hn := tma_idx_pt
  have ht : ComputableTidilyInPolyTime tma_N2 encBits encUnary :=
    tma_idx_pt.comp (tma_drop_pt (tma_succ_pt tma_idx_pt 1))
  have hs : ComputableTidilyInPolyTime (fun y : List Bool => y.idxOf false + tma_N2 y + 2)
      encBits encUnary := by fun_prop
  have h1 := ComputableTidilyInPolyTime.unframe.comp (tma_drop_pt hs)
  exact hH.tidy.comp ((hn.prod ht).prod h1)

theorem ptc_effective_transform (f : List Bool → List Bool)
    (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (H : (ℕ × ℕ) × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encPair (encPair encUnary encUnary) encBits) encBits) :
    ∃ F : List Bool → List Bool, QAlgorithms.Complexity.PolyTimeComputable F ∧
      ∀ n t, F (codeNat n ++ codeNat t) = H ((n, t), f (codeNat n ++ codeNat t)) := by
  refine ⟨fun x => tma_K2 H (x ++ frame (f x)), ?_, ?_⟩
  · exact tma_ptc_comp (tma_frame_ptc hf)
      (tma_ptc_of_plain (ComputableInPolyTime.of_tidy (tma_K2_pt H hH)))
  · intro n t
    set E := f (codeNat n ++ codeNat t)
    have hy : codeNat n ++ codeNat t ++ frame E = codeNat n ++ (codeNat t ++ frame E) := by
      simp [List.append_assoc]
    have hd1 : List.drop (n + 1) (codeNat n ++ (codeNat t ++ frame E)) = codeNat t ++ frame E := by
      have h := List.drop_left (l₁ := codeNat n) (l₂ := codeNat t ++ frame E)
      rwa [show (codeNat n).length = n + 1 by simp [codeNat]] at h
    have hd2 : List.drop (n + t + 2) (codeNat n ++ (codeNat t ++ frame E)) = frame E := by
      have h := List.drop_left (l₁ := codeNat n ++ codeNat t) (l₂ := frame E)
      rw [show (codeNat n ++ codeNat t).length = n + t + 2 by simp [codeNat]; omega,
        List.append_assoc] at h
      exact h
    have hN : tma_N2 (codeNat n ++ (codeNat t ++ frame E)) = t := by
      simp only [tma_N2, tma_idx_codeNat, hd1]
    have h2 := tma_unframe_frame_append E []
    rw [List.append_nil] at h2
    show tma_K2 H (codeNat n ++ codeNat t ++ frame E) = H ((n, t), E)
    rw [hy]
    simp only [tma_K2, tma_idx_codeNat, hN, hd2, h2]

end QC
end InvariantMoneySecurity.Decomposition

-- ===== Solutions/QM/TM.lean =====
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition
namespace QC

open Turing.MultiTapeTM

/-! ## Field extraction from a block list -/

/-- Number of inputs. -/
def tmbI (L : List ℕ) : ℕ := L.getD 0 0
/-- Number of outputs. -/
def tmbO (L : List ℕ) : ℕ := L.getD 1 0
/-- Width. -/
def tmbW (L : List ℕ) : ℕ := L.getD 2 0
/-- Input wires. -/
def tmbIW (L : List ℕ) : List ℕ := (L.drop 3).take (tmbI L)
/-- Output wires. -/
def tmbOW (L : List ℕ) : List ℕ := (L.drop (3 + tmbI L)).take (tmbO L)
/-- Gate count. -/
def tmbK (L : List ℕ) : ℕ := L.getD (3 + tmbI L + tmbO L) 0
/-- Gate blocks (the final terminator block is dropped). -/
def tmbG (L : List ℕ) : List ℕ :=
  (L.drop (4 + tmbI L + tmbO L)).take (L.length - (5 + tmbI L + tmbO L))

theorem tmb_fields (s : CircuitShape) (hs : ShapeWF s) :
    tmbI (natSeq s ++ [0]) = s.1 ∧ tmbO (natSeq s ++ [0]) = s.2.1 ∧
    tmbW (natSeq s ++ [0]) = s.2.2.1 ∧ tmbIW (natSeq s ++ [0]) = s.2.2.2.1 ∧
    tmbOW (natSeq s ++ [0]) = s.2.2.2.2.1 ∧
    tmbK (natSeq s ++ [0]) = s.2.2.2.2.2.length ∧
    tmbG (natSeq s ++ [0]) = s.2.2.2.2.2.flatMap gateBlocks := by
  obtain ⟨i, o, w, iw, ow, gs⟩ := s
  obtain ⟨hi, ho, -⟩ := hs
  simp only at hi ho
  subst hi ho
  have hL : natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0] =
      iw.length :: ow.length :: w :: (iw ++ (ow ++ (gs.length :: (gs.flatMap gateBlocks ++ [0])))) := by
    simp [natSeq]
  have hI : tmbI (natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0]) = iw.length := by
    rw [hL]; rfl
  have hO : tmbO (natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0]) = ow.length := by
    rw [hL]; rfl
  refine ⟨hI, hO, by rw [hL]; rfl, ?_, ?_, ?_, ?_⟩
  · unfold tmbIW; rw [hI, hL]; simp
  · unfold tmbOW; rw [hI, hO, hL]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [show 3 + iw.length = iw.length + 3 by omega, ← List.drop_drop]
    simp
  · unfold tmbK; rw [hI, hO, hL]
    simp only [List.getD_eq_getElem?_getD]
    rw [show 3 + iw.length + ow.length = (iw.length + (ow.length + 0)) + 3 by omega]
    simp [List.getElem?_append_right]
  · unfold tmbG; rw [hI, hO, hL]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    rw [show 4 + iw.length + ow.length = (iw.length + (ow.length + 1)) + 3 by omega]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
    simp only [List.drop_succ_cons, List.drop_zero]
    have key : ∀ m, m = (List.flatMap gateBlocks gs).length →
        List.take m (List.flatMap gateBlocks gs ++ [0]) = List.flatMap gateBlocks gs := by
      intro m hm; subst hm; exact List.take_left
    apply key
    simp
    omega

/-! ## Polynomial-time certificates for the block transformers -/

@[fun_prop] theorem tmb_constU {γ : Type} {encIn : γ ↪ List Bool} (k : ℕ) :
    ComputableTidilyInPolyTime (fun _ : γ => k) encIn encUnary := ComputableTidilyInPolyTime.const k

@[fun_prop] theorem tmb_getD {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ} {idx : γ → ℕ}
    (hl : ComputableTidilyInPolyTime list encIn (encList encUnary))
    (hi : ComputableTidilyInPolyTime idx encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (list x).getD (idx x) 0) encIn encUnary :=
  (ComputableTidilyInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
    (hl.prod hi)

theorem tmbI_pt : ComputableTidilyInPolyTime tmbI (encList encUnary) encUnary := by
  unfold tmbI; fun_prop
theorem tmbO_pt : ComputableTidilyInPolyTime tmbO (encList encUnary) encUnary := by
  unfold tmbO; fun_prop
theorem tmbW_pt : ComputableTidilyInPolyTime tmbW (encList encUnary) encUnary := by
  unfold tmbW; fun_prop

section
variable {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ}

@[fun_prop] theorem tmbI_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbI (list x)) encIn encUnary := tmbI_pt.comp h
@[fun_prop] theorem tmbO_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbO (list x)) encIn encUnary := tmbO_pt.comp h
@[fun_prop] theorem tmbW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbW (list x)) encIn encUnary := tmbW_pt.comp h
end

theorem tmbIW_pt : ComputableTidilyInPolyTime tmbIW (encList encUnary) (encList encUnary) := by
  unfold tmbIW; fun_prop
theorem tmbOW_pt : ComputableTidilyInPolyTime tmbOW (encList encUnary) (encList encUnary) := by
  unfold tmbOW; fun_prop
theorem tmbK_pt : ComputableTidilyInPolyTime tmbK (encList encUnary) encUnary := by
  unfold tmbK; fun_prop
theorem tmbG_pt : ComputableTidilyInPolyTime tmbG (encList encUnary) (encList encUnary) := by
  unfold tmbG; fun_prop

/-- Blocks of the `W` two-wire gates on wires `(j, W + j)`. -/
def tmbCB (W : ℕ) : List ℕ := (List.range W).flatMap (fun j => gateBlocks (2, [j, W + j]))

theorem tmbCB_eq (W : ℕ) : tmbCB W =
    (List.range W).flatMap (fun j => [2 + 1 + ((j + 1) + ((W + j + 1) + 0)), 2, j, W + j]) := by
  simp [tmbCB, gateBlocks]

theorem tmbCB_pt : ComputableTidilyInPolyTime tmbCB encUnary (encList encUnary) := by
  have : tmbCB = fun W =>
      (List.range W).flatMap (fun j => [2 + 1 + ((j + 1) + ((W + j + 1) + 0)), 2, j, W + j]) := by
    funext W; exact tmbCB_eq W
  rw [this]; fun_prop

section
variable {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ}

@[fun_prop] theorem tmbIW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbIW (list x)) encIn (encList encUnary) := tmbIW_pt.comp h
@[fun_prop] theorem tmbOW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbOW (list x)) encIn (encList encUnary) := tmbOW_pt.comp h
@[fun_prop] theorem tmbK_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbK (list x)) encIn encUnary := tmbK_pt.comp h
@[fun_prop] theorem tmbG_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbG (list x)) encIn (encList encUnary) := tmbG_pt.comp h
@[fun_prop] theorem tmbCB_pt' {W : γ → ℕ} (h : ComputableTidilyInPolyTime W encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => tmbCB (W x)) encIn (encList encUnary) := tmbCB_pt.comp h
end

/-- Block transformer of the doubled circuit. -/
def tmbGdouble (q : Polynomial ℕ) (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2 + tmbO p.2, q.eval p.1 + q.eval p.1] ++ tmbIW p.2 ++
    ((tmbOW p.2).map (fun x => q.eval p.1 + x) ++ tmbOW p.2) ++
    [q.eval p.1 + tmbK p.2 + q.eval p.1 + tmbK p.2] ++
    (tmbCB (q.eval p.1) ++ tmbG p.2 ++ tmbCB (q.eval p.1) ++ tmbG p.2)

/-- Block transformer of the measure-first circuit. -/
def tmbGmeas (q : Polynomial ℕ) (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2, q.eval p.1 + q.eval p.1] ++ tmbIW p.2 ++ tmbOW p.2 ++
    [q.eval p.1 + tmbK p.2] ++ (tmbCB (q.eval p.1) ++ tmbG p.2)

/-- Block transformer of the marginal circuit. -/
def tmbGmarg (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2 / 2, tmbW p.2] ++ tmbIW p.2 ++ (tmbOW p.2).take (tmbO p.2 / 2) ++
    [tmbK p.2] ++ tmbG p.2

theorem tmbGdouble_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbGdouble q)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGdouble; fun_prop

theorem tmbGmeas_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbGmeas q)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGmeas; fun_prop

theorem tmbGmarg_pt : ComputableInPolyTime tmbGmarg
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGmarg; fun_prop

/-! ## Shapes of the constructed circuits -/

/-- Shape of one gate, as in `Circuit.shape`. -/
def tmbGsh {w : ℕ} (g : LocalGate w) : ℕ × List ℕ := (g.arity, List.ofFn fun j => (g.wires j).val)

theorem tmb_shape_eq {i o : ℕ} (C : Circuit i o) : C.shape =
    (i, o, C.width, List.ofFn (fun j => (C.inputWire j).val),
      List.ofFn (fun j => (C.outputWire j).val), C.gates.map tmbGsh) := rfl

@[simp] theorem tmb_emb1_val {w : ℕ} (W' : ℕ) (hW : w ≤ W') (j : Fin w) :
    (emb1 W' hW j).val = j.val := by simp [emb1]

@[simp] theorem tmb_emb2_val {w : ℕ} (W' : ℕ) (hW : w ≤ W') (j : Fin w) :
    (emb2 W' hW j).val = W' + j.val := by simp [emb2, Nat.add_comm]

theorem tmb_gsh_lift {w : ℕ} (W' : ℕ) (hW : w ≤ W') (g : LocalGate w) :
    tmbGsh (liftGate (emb1 W' hW) g) = tmbGsh g := by
  unfold tmbGsh liftGate
  congr 1

theorem tmb_gsh_cnot (W' : ℕ) (j : Fin W') :
    tmbGsh (cnotGate W' j) = (2, [j.val, W' + j.val]) := by
  have h0 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 0 = c := fun _ _ _ => rfl
  have h1 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 1 = t := fun _ _ _ => rfl
  have h2 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h (Fin.succ 0) = t :=
    fun _ _ _ => rfl
  unfold tmbGsh cnotGate permGate
  simp only [List.ofFn_succ, List.ofFn_zero, h0, h1, h2]
  simp [Nat.add_comm]

theorem tmb_gsh_swap (W' : ℕ) (j : Fin W') :
    tmbGsh (swapGate W' j) = (2, [j.val, W' + j.val]) := by
  have h0 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 0 = c := fun _ _ _ => rfl
  have h1 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 1 = t := fun _ _ _ => rfl
  have h2 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h (Fin.succ 0) = t :=
    fun _ _ _ => rfl
  unfold tmbGsh swapGate permGate
  simp only [List.ofFn_succ, List.ofFn_zero, h0, h1, h2]
  simp [Nat.add_comm]

theorem tmb_cnotLayer_blocks (W' : ℕ) :
    ((cnotLayer W').map tmbGsh).flatMap gateBlocks = tmbCB W' := by
  unfold cnotLayer tmbCB
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_map,
    List.flatMap_map]
  congr 1

theorem tmb_swapLayer_blocks (W' : ℕ) :
    ((swapLayer W').map tmbGsh).flatMap gateBlocks = tmbCB W' := by
  unfold swapLayer tmbCB
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_map,
    List.flatMap_map]
  congr 1

theorem tmb_lift_blocks {w : ℕ} (W' : ℕ) (hW : w ≤ W') (gs : List (LocalGate w)) :
    (gs.map (liftGate (emb1 W' hW))).map tmbGsh = gs.map tmbGsh := by
  simp [List.map_map, Function.comp_def, tmb_gsh_lift]

theorem tmb_doubleOut_left {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (j : Fin o) :
    doubleOut C W' hW (Fin.castAdd o j) = emb2 W' hW (C.outputWire j) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j))
    (Fin.castAdd o j) = _
  simp

theorem tmb_doubleOut_right {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (j : Fin o) :
    doubleOut C W' hW (Fin.natAdd o j) = emb1 W' hW (C.outputWire j) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j))
    (Fin.natAdd o j) = _
  rw [Fin.append_right]

theorem tmb_doubleOut_ofFn {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (List.ofFn fun j => ((doubleOut C W' hW) j).val) =
      (List.ofFn fun j => (C.outputWire j).val).map (fun x => W' + x) ++
        List.ofFn fun j => (C.outputWire j).val := by
  rw [List.ofFn_add, List.map_ofFn]
  congr 1
  · apply List.ofFn_inj.mpr; funext j
    have : (Fin.castLE (Nat.le_add_right o o) j : Fin (o + o)) = Fin.castAdd o j := rfl
    simp only [Function.comp_apply]
    rw [this, tmb_doubleOut_left, tmb_emb2_val]
  · apply List.ofFn_inj.mpr; funext j
    rw [tmb_doubleOut_right, tmb_emb1_val]

theorem tmb_double_shape {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (doubleCircuit C W' hW).shape =
      (i, o + o, W' + W', List.ofFn (fun j => (C.inputWire j).val),
        (List.ofFn fun j => (C.outputWire j).val).map (fun x => W' + x) ++
          List.ofFn fun j => (C.outputWire j).val,
        (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
          C.gates.map (liftGate (emb1 W' hW))).map tmbGsh) := by
  rw [tmb_shape_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
  · show (List.ofFn fun j => ((emb1 W' hW) (C.inputWire j)).val) = _
    simp
  · show (List.ofFn fun j => ((doubleOut C W' hW) j).val) = _
    exact tmb_doubleOut_ofFn C W' hW

theorem tmb_double_natSeq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    natSeq (doubleCircuit C W' hW).shape =
      [i, o + o, W' + W'] ++ C.shape.2.2.2.1 ++
        (C.shape.2.2.2.2.1.map (fun x => W' + x) ++ C.shape.2.2.2.2.1) ++
        [W' + C.shape.2.2.2.2.2.length + W' + C.shape.2.2.2.2.2.length] ++
        (tmbCB W' ++ C.shape.2.2.2.2.2.flatMap gateBlocks ++ tmbCB W' ++
          C.shape.2.2.2.2.2.flatMap gateBlocks) := by
  rw [tmb_double_shape, tmb_shape_eq]
  simp only [natSeq, List.map_append, List.flatMap_append, List.length_append, List.length_map,
    tmb_lift_blocks, tmb_cnotLayer_blocks, tmb_swapLayer_blocks]
  simp [cnotLayer, swapLayer]

theorem tmb_meas_natSeq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    natSeq (measCircuit C W' hW).shape =
      [i, o, W' + W'] ++ C.shape.2.2.2.1 ++ C.shape.2.2.2.2.1 ++
        [W' + C.shape.2.2.2.2.2.length] ++
        (tmbCB W' ++ C.shape.2.2.2.2.2.flatMap gateBlocks) := by
  have hsh : (measCircuit C W' hW).shape =
      (i, o, W' + W', List.ofFn (fun j => (C.inputWire j).val),
        List.ofFn (fun j => (C.outputWire j).val),
        (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))).map tmbGsh) := by
    rw [tmb_shape_eq]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
    · show (List.ofFn fun j => ((emb1 W' hW) (C.inputWire j)).val) = _
      simp
    · show (List.ofFn fun j => ((emb1 W' hW) (C.outputWire j)).val) = _
      simp
  rw [hsh, tmb_shape_eq]
  simp only [natSeq, List.map_append, List.flatMap_append, List.length_append, List.length_map,
    tmb_lift_blocks, tmb_cnotLayer_blocks]
  simp [cnotLayer]

theorem tmb_marg_natSeq {i o : ℕ} (C : Circuit i (o + o)) :
    natSeq (marginalCircuit C).shape =
      [i, o, C.width] ++ C.shape.2.2.2.1 ++ C.shape.2.2.2.2.1.take o ++
        [C.shape.2.2.2.2.2.length] ++ C.shape.2.2.2.2.2.flatMap gateBlocks := by
  have hsh : (marginalCircuit C).shape =
      (i, o, C.width, List.ofFn (fun j => (C.inputWire j).val),
        (List.ofFn (fun j => (C.outputWire j).val)).take o, C.gates.map tmbGsh) := by
    rw [tmb_shape_eq]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
    show (List.ofFn fun j => (C.outputWire (Fin.castAdd o j)).val) = _
    rw [List.ofFn_add, List.take_left']
    · rfl
    · simp
  rw [hsh, tmb_shape_eq]
  rfl

theorem tmb_Gdouble_eq (q : Polynomial ℕ) (n : ℕ) {i o : ℕ} (C : Circuit i o)
    (hW : C.width ≤ q.eval n) :
    tmbGdouble q (n, natSeq C.shape ++ [0]) = natSeq (doubleCircuit C (q.eval n) hW).shape := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_double_natSeq]
  simp only [tmbGdouble, h1, h2, h4, h5, h6, h7]
  rfl

theorem tmb_Gmeas_eq (q : Polynomial ℕ) (n : ℕ) {i o : ℕ} (C : Circuit i o)
    (hW : C.width ≤ q.eval n) :
    tmbGmeas q (n, natSeq C.shape ++ [0]) = natSeq (measCircuit C (q.eval n) hW).shape := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_meas_natSeq]
  simp only [tmbGmeas, h1, h2, h4, h5, h6, h7]
  rfl

theorem tmb_Gmarg_eq (n : ℕ) {i o : ℕ} (C : Circuit i (o + o)) :
    tmbGmarg (n, natSeq C.shape ++ [0]) = natSeq (marginalCircuit C).shape := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_marg_natSeq]
  simp only [tmbGmarg, h1, h2, h3, h4, h5, h6, h7]
  have : C.shape.2.1 = o + o := rfl
  have h2o : (o + o) / 2 = o := by omega
  rw [this, h2o]
  rfl

/-! ## Gate entries of the constructed circuits -/

/-- Entry list of every CNOT gate (the enumeration order of `Finset.univ.toList` is opaque). -/
def tmbCnotE : List ℝ := (cnotGate 1 0).entries
/-- Entry list of every SWAP gate. -/
def tmbSwapE : List ℝ := (swapGate 1 0).entries

theorem tmb_cnot_entries (W' : ℕ) (j : Fin W') : (cnotGate W' j).entries = tmbCnotE := rfl
theorem tmb_swap_entries (W' : ℕ) (j : Fin W') : (swapGate W' j).entries = tmbSwapE := rfl
theorem tmb_lift_entries {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) :
    (liftGate e g).entries = g.entries := rfl

theorem tmb_perm_entries01 {W' : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W') (h : c ≠ t) : ∀ r ∈ (permGate π hπ c t h).entries, r = 0 ∨ r = 1 := by
  intro r hr
  simp only [LocalGate.entries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨a, -, b, -, hr⟩ := hr
  simp only [permGate, permMat] at hr
  rcases hr with hr | hr <;> split_ifs at hr <;> simp_all

theorem tmb_cnotE01 : ∀ r ∈ tmbCnotE, r = 0 ∨ r = 1 := tmb_perm_entries01 _ _ _ _ _
theorem tmb_swapE01 : ∀ r ∈ tmbSwapE, r = 0 ∨ r = 1 := tmb_perm_entries01 _ _ _ _ _

/-- Exact dyadic approximation of a 0/1 entry. -/
def tmbApprox (t : ℕ) (r : ℝ) : ℤ := if r = 1 then 2 ^ t else 0

theorem tmb_forall2_approx (t : ℕ) (L : List ℝ) (hL : ∀ r ∈ L, r = 0 ∨ r = 1) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t)
      (L.map (tmbApprox t)) L := by
  rw [List.forall₂_map_left_iff]
  apply List.forall₂_same.mpr
  intro r hr
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  rcases hL r hr with h | h <;> subst h <;> simp [tmbApprox, hpos]

theorem tmb_forall2_rep (t W : ℕ) (L : List ℝ) (hL : ∀ r ∈ L, r = 0 ∨ r = 1) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t)
      (List.replicate W (L.map (tmbApprox t))).flatten (List.replicate W L).flatten := by
  induction W with
  | zero => simp
  | succ W ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact List.rel_append (tmb_forall2_approx t L hL) ih

theorem tmb_layer_entries (W' : ℕ) :
    (cnotLayer W').flatMap LocalGate.entries = (List.replicate W' tmbCnotE).flatten ∧
    (swapLayer W').flatMap LocalGate.entries = (List.replicate W' tmbSwapE).flatten := by
  constructor
  · unfold cnotLayer
    rw [List.flatMap_def, List.map_ofFn]
    simp [Function.comp_def, tmb_cnot_entries, List.ofFn_const]
  · unfold swapLayer
    rw [List.flatMap_def, List.map_ofFn]
    simp [Function.comp_def, tmb_swap_entries, List.ofFn_const]

theorem tmb_lifted_entries {w W : ℕ} (e : Fin w ↪ Fin W) (gs : List (LocalGate w)) :
    (gs.map (liftGate e)).flatMap LocalGate.entries = gs.flatMap LocalGate.entries := by
  rw [List.flatMap_map]; rfl

theorem tmb_double_entries {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (doubleCircuit C W' hW).entries = (List.replicate W' tmbCnotE).flatten ++ C.entries ++
      (List.replicate W' tmbSwapE).flatten ++ C.entries := by
  simp only [Circuit.entries, doubleCircuit, List.flatMap_append, tmb_lifted_entries,
    (tmb_layer_entries W').1, (tmb_layer_entries W').2]

theorem tmb_meas_entries {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (measCircuit C W' hW).entries = (List.replicate W' tmbCnotE).flatten ++ C.entries := by
  simp only [Circuit.entries, measCircuit, List.flatMap_append, tmb_lifted_entries,
    (tmb_layer_entries W').1]

/-! ## Codes of the dyadic approximations -/

theorem tmb_digits_two_pow (t : ℕ) : Nat.digits 2 (2 ^ t) = List.replicate t 0 ++ [1] := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.digits_def' (by norm_num) (by positivity)]
    rw [show 2 ^ (t + 1) % 2 = 0 by simp [Nat.pow_succ], show 2 ^ (t + 1) / 2 = 2 ^ t by
      simp [Nat.pow_succ], ih]
    simp [List.replicate_succ]

theorem tmb_codeInt_pow (t : ℕ) : codeInt ((2 : ℤ) ^ t) =
    [false] ++ (List.replicate (t + 1) true ++ [false] ++ (List.replicate t false ++ [true])) := by
  have h1 : ((2 : ℤ) ^ t).natAbs = 2 ^ t := by simp [Int.natAbs_pow]
  have h2 : ¬ ((2 : ℤ) ^ t < 0) := by push Not; positivity
  simp only [codeInt, codeBits, h1, tmb_digits_two_pow, h2, decide_false]
  simp [List.map_replicate]

theorem tmb_codeInt_zero : codeInt (0 : ℤ) = [false, false] := by
  simp [codeInt, codeBits]

/-- Codes of the approximations of a constant entry list at precision `t`. -/
def tmbCodes (L : List ℝ) (t : ℕ) : List Bool := (L.map fun r => codeInt (tmbApprox t r)).flatten

theorem tmbCodes_pt (L : List ℝ) : ComputableTidilyInPolyTime (tmbCodes L) encUnary encBits := by
  unfold tmbCodes
  apply ComputableTidilyInPolyTime.bitsFlatten
  apply ComputableTidilyInPolyTime.mapConst
  intro r _
  by_cases hr : r = 1
  · have : (fun t => codeInt (tmbApprox t r)) = fun t =>
        [false] ++ (List.replicate (t + 1) true ++ [false] ++ (List.replicate t false ++ [true])) := by
      funext t; simp [tmbApprox, hr, tmb_codeInt_pow]
    rw [this]; fun_prop
  · have : (fun t => codeInt (tmbApprox t r)) = fun _ => [false, false] := by
      funext t; simp [tmbApprox, hr, tmb_codeInt_zero]
    rw [this]; exact ComputableTidilyInPolyTime.const _

@[fun_prop] theorem tmbCodes_pt' {γ : Type} {encIn : γ ↪ List Bool} (L : List ℝ) {t : γ → ℕ}
    (h : ComputableTidilyInPolyTime t encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => tmbCodes L (t x)) encIn encBits := (tmbCodes_pt L).comp h

/-- Post-processor for the doubled circuit's entry codes. -/
def tmbHdouble (q : Polynomial ℕ) (p : (ℕ × ℕ) × List Bool) : List Bool :=
  (List.replicate (q.eval p.1.1) (tmbCodes tmbCnotE p.1.2)).flatten ++ p.2 ++
    (List.replicate (q.eval p.1.1) (tmbCodes tmbSwapE p.1.2)).flatten ++ p.2

/-- Post-processor for the measure-first circuit's entry codes. -/
def tmbHmeas (q : Polynomial ℕ) (p : (ℕ × ℕ) × List Bool) : List Bool :=
  (List.replicate (q.eval p.1.1) (tmbCodes tmbCnotE p.1.2)).flatten ++ p.2

theorem tmbHdouble_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbHdouble q)
    (encPair (encPair encUnary encUnary) encBits) encBits := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbHdouble; fun_prop

theorem tmbHmeas_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbHmeas q)
    (encPair (encPair encUnary encUnary) encBits) encBits := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbHmeas; fun_prop

theorem tmb_codes_rep (L : List ℝ) (t W : ℕ) :
    (((List.replicate W (L.map (tmbApprox t))).flatten).map codeInt).flatten =
      (List.replicate W (tmbCodes L t)).flatten := by
  induction W with
  | zero => simp
  | succ W ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.flatten_append, ih,
      tmbCodes, List.map_map]
    rfl

/-! ## The three QPT constructions -/

theorem tmb_forall2_toReal (t : ℕ) {Z : List ℤ} {E : List ℝ}
    (h : List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E) :
    List.Forall₂ (fun a r => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem tmb_forall2_ofReal (t : ℕ) {Z : List ℤ} {E : List ℝ}
    (h : List.Forall₂ (fun a r => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E := by
  induction Z generalizing E with
  | nil => cases h; exact List.Forall₂.nil
  | cons a Z ih =>
    cases h with
    | cons hab hrest => exact List.Forall₂.cons hab (ih hrest)

theorem tmb_blocks_ser (sh : CircuitShape) : blocks (ser sh ++ [false]) = natSeq sh ++ [0] := by
  rw [ser, blocks_flatMap_codeNat]; rfl

theorem qpt_double_circuit {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ (W' : ℕ → ℕ) (hW : ∀ n, (B.circuit n).width ≤ W' n) (A : QPT i (fun n => o n + o n)),
      ∀ n, A.circuit n = doubleCircuit (B.circuit n) (W' n) (hW n) := by
  obtain ⟨q, hq⟩ := B.bound
  have hW : ∀ n, (B.circuit n).width ≤ q.eval n := fun n => (hq n).1
  refine ⟨fun n => q.eval n, hW,
    { circuit := fun n => doubleCircuit (B.circuit n) (q.eval n) (hW n)
      bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · refine ⟨q + q + q + q, fun n => ⟨?_, ?_⟩⟩
    · simp only [doubleCircuit, Polynomial.eval_add]; omega
    · have := (hq n).2
      simp only [doubleCircuit, cnotLayer, swapLayer, List.length_append, List.length_map,
        List.length_ofFn, Polynomial.eval_add]
      omega
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB (tmbGdouble q) (tmbGdouble_pt q)
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (doubleCircuit (B.circuit n) (q.eval n) (hW n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser,
      tmb_Gdouble_eq q n (B.circuit n) (hW n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    obtain ⟨F, hF, hFeq⟩ := ptc_effective_transform fB hfB (tmbHdouble q) (tmbHdouble_pt q)
    refine ⟨fun n t => (List.replicate (q.eval n) (tmbCnotE.map (tmbApprox t))).flatten ++ zB n t ++
      (List.replicate (q.eval n) (tmbSwapE.map (tmbApprox t))).flatten ++ zB n t, F, hF, ?_, ?_⟩
    · intro n t
      rw [hFeq, hfeq]
      simp only [tmbHdouble, List.map_append, List.flatten_append, tmb_codes_rep]
    · intro n t
      show List.Forall₂ _ _ (doubleCircuit (B.circuit n) (q.eval n) (hW n)).entries
      have hz := tmb_forall2_ofReal t (hfz n t)
      apply tmb_forall2_toReal
      rw [tmb_double_entries]
      exact List.rel_append (List.rel_append (List.rel_append
        (tmb_forall2_rep t _ _ tmb_cnotE01) hz) (tmb_forall2_rep t _ _ tmb_swapE01))
        hz

theorem qpt_meas_circuit {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ (W' : ℕ → ℕ) (hW : ∀ n, (B.circuit n).width ≤ W' n) (A : QPT i o),
      ∀ n, A.circuit n = measCircuit (B.circuit n) (W' n) (hW n) := by
  obtain ⟨q, hq⟩ := B.bound
  have hW : ∀ n, (B.circuit n).width ≤ q.eval n := fun n => (hq n).1
  refine ⟨fun n => q.eval n, hW,
    { circuit := fun n => measCircuit (B.circuit n) (q.eval n) (hW n)
      bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · refine ⟨q + q, fun n => ⟨?_, ?_⟩⟩
    · simp only [measCircuit, Polynomial.eval_add]; omega
    · have := (hq n).2
      simp only [measCircuit, cnotLayer, List.length_append, List.length_map,
        List.length_ofFn, Polynomial.eval_add]
      omega
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB (tmbGmeas q) (tmbGmeas_pt q)
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (measCircuit (B.circuit n) (q.eval n) (hW n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser,
      tmb_Gmeas_eq q n (B.circuit n) (hW n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    obtain ⟨F, hF, hFeq⟩ := ptc_effective_transform fB hfB (tmbHmeas q) (tmbHmeas_pt q)
    refine ⟨fun n t => (List.replicate (q.eval n) (tmbCnotE.map (tmbApprox t))).flatten ++ zB n t,
      F, hF, ?_, ?_⟩
    · intro n t
      rw [hFeq, hfeq]
      simp only [tmbHmeas, List.map_append, List.flatten_append, tmb_codes_rep]
    · intro n t
      show List.Forall₂ _ _ (measCircuit (B.circuit n) (q.eval n) (hW n)).entries
      have hz := tmb_forall2_ofReal t (hfz n t)
      apply tmb_forall2_toReal
      rw [tmb_meas_entries]
      exact List.rel_append (tmb_forall2_rep t _ _ tmb_cnotE01) hz

theorem qpt_marginal_circuit {i o : ℕ → ℕ} (B : QPT i (fun n => o n + o n)) :
    ∃ A : QPT i o, ∀ n, A.circuit n = marginalCircuit (B.circuit n) := by
  refine ⟨{ circuit := fun n => marginalCircuit (B.circuit n)
            bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · obtain ⟨q, hq⟩ := B.bound
    exact ⟨q, fun n => hq n⟩
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB tmbGmarg tmbGmarg_pt
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (marginalCircuit (B.circuit n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser, tmb_Gmarg_eq n (B.circuit n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    exact ⟨zB, fB, hfB, hfeq, fun n t => hfz n t⟩

end QC
end InvariantMoneySecurity.Decomposition

-- ===== Solutions/QM/Fin_qpt_double.lean =====
set_option autoImplicit false
noncomputable section

open InvariantMoneySecurity.Decomposition in
theorem solution {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ A : QPT i (fun n => o n + o n), ∀ n (a : Bits (i n)),
      A.run n (ketbra (basisVector a)) =
        kronSplit (B.run n (ketbra (basisVector a))) (B.run n (ketbra (basisVector a))) := by
  obtain ⟨W', hW, A, hA⟩ := QC.qpt_double_circuit B
  refine ⟨A, fun n a => ?_⟩
  show (A.circuit n).run _ = _
  rw [hA n]
  exact QC.run_doubleCircuit _ _ _ _

