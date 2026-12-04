-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:59:10.584247+00:00
-- url     : https://prove2.me/submissions/4c682f5e-9d5c-4bf9-81da-e72e7a924be7

import Mathlib
import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction
import Theorems.hex_b2.hex_9b.Thm_TightPQRepetition_Main_lemma_3_8
import Theorems.hex_e3.hex_d5.Thm_TightPQRepetition_Main_corollary_3_10

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L56
open QAlgorithms Matrix TightPQRepetition.Main.RedCtx
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Unitarity and projectors (adapted from the accepted solution of Lemma 5.7) -/

theorem embedOp_unitary {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : Mᴴ * M = 1)
    (w : Fin k ↪ Fin n) : (embedOp M w)ᴴ * embedOp M w = 1 := by
  ext y z
  have hM' : ∀ a b, ∑ u, star (M u a) * M u b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hM a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply,
    Matrix.one_apply]
  by_cases B : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have key : ∀ x : Qubits n, (∀ a : Fin n, a ∉ Set.range w → x a = z a) ↔
        (∀ a : Fin n, a ∉ Set.range w → x a = y a) := by
      intro x
      constructor
      · intro h a ha; rw [h a ha, B a ha]
      · intro h a ha; rw [h a ha, B a ha]
    have e1 : ∀ x : Qubits n, star (if ∀ a : Fin n, a ∉ Set.range w → x a = y a then M (x ∘ ⇑w) (y ∘ ⇑w) else 0) *
        (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then M (x ∘ ⇑w) (z ∘ ⇑w) else 0) =
        if ∀ a : Fin n, a ∉ Set.range w → x a = y a then star (M (x ∘ ⇑w) (y ∘ ⇑w)) * M (x ∘ ⇑w) (z ∘ ⇑w) else 0 := by
      intro x
      by_cases h : ∀ a : Fin n, a ∉ Set.range w → x a = y a
      · rw [if_pos h, if_pos h, if_pos ((key x).2 h)]
      · rw [if_neg h, if_neg h]; simp
    simp only [e1]
    rw [← Finset.sum_filter]
    have hb : ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ∀ a : Fin n, a ∉ Set.range w → x a = y a),
        star (M (x ∘ ⇑w) (y ∘ ⇑w)) * M (x ∘ ⇑w) (z ∘ ⇑w) =
        ∑ u : Qubits k, star (M u (y ∘ ⇑w)) * M u (z ∘ ⇑w) := by
      refine Finset.sum_bij (fun x _ => x ∘ ⇑w) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx x' hx' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        funext a
        by_cases ha : a ∈ Set.range w
        · obtain ⟨i, rfl⟩ := ha
          exact congrFun h i
        · rw [hx a ha, hx' a ha]
      · intro u _
        refine ⟨fun a => if h : ∃ i, w i = a then u h.choose else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have : ¬ ∃ i, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
          simp [this]
        · funext i
          have h : ∃ j, w j = w i := ⟨i, rfl⟩
          simp only [Function.comp, h, dite_true]
          rw [w.injective h.choose_spec]
      · intro x _; rfl
    rw [hb, hM']
    have : (y ∘ ⇑w = z ∘ ⇑w) ↔ y = z := by
      constructor
      · intro h; funext a
        by_cases ha : a ∈ Set.range w
        · obtain ⟨i, rfl⟩ := ha
          exact congrFun h i
        · exact B a ha
      · intro h; rw [h]
    simp only [this]
  · have hz : ∀ x : Qubits n, star (if ∀ a : Fin n, a ∉ Set.range w → x a = y a then M (x ∘ ⇑w) (y ∘ ⇑w) else 0) *
        (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then M (x ∘ ⇑w) (z ∘ ⇑w) else 0) = 0 := by
      intro x
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → x a = y a
      · by_cases h2 : ∀ a : Fin n, a ∉ Set.range w → x a = z a
        · exact absurd (fun a ha => (h1 a ha).symm.trans (h2 a ha)) B
        · rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
    simp only [hz, Finset.sum_const_zero]
    have : y ≠ z := fun h => B (fun a _ => by rw [h])
    simp [this]

theorem mem_unitary_of_star_mul {n : Type*} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ)
    (h : aᴴ * a = 1) : a ∈ unitary (Matrix n n ℂ) :=
  ⟨h, mul_eq_one_comm.1 h⟩

theorem circuit_unitary_mem {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ unitary (Matrix (Qubits n) (Qubits n) ℂ) := by
  unfold Circuit.unitary
  apply Submonoid.list_prod_mem
  intro a ha
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨g, _, rfl⟩ := ha
  apply mem_unitary_of_star_mul
  apply embedOp_unitary
  have h := g.mem.2
  have h2 : g.gate.mat ∈ Matrix.unitaryGroup (Qubits g.gate.arity) ℂ := h
  exact (Matrix.mem_unitaryGroup_iff'.1 h2)

theorem flipMask_not_mem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (ha : a ∉ w) :
    flipMask w x a = false := by
  unfold flipMask
  rw [List.any_eq_false]
  intro p hp
  have := List.of_mem_zip hp
  have h1 : p.1 ≠ a := fun h => ha (h ▸ this.1)
  simp [h1]

theorem op_apply {n : ℕ} (s : RoundStep n) (x : Bits) (a b : Qubits n) :
    s.op x a b = s.circ.unitary a (fun i => xor (b i) (flipMask s.inW x i)) := by
  unfold RoundStep.op loadX
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp
variable (x : RedCtx)

theorem fullQuery_congr (rv : x.RVer) (e : Bits) (ℓ : ℕ) (w w' : x.Wq)
    (h : ∀ a < ℓ, x.zAt w a = x.zAt w' a) : x.fullQuery rv e ℓ w = x.fullQuery rv e ℓ w' := by
  unfold fullQuery internalMsg
  congr 2
  apply List.ofFn_inj.2
  funext i
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [h a (List.mem_range.1 ha)]

theorem mask_key (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (ℓ : Fin x.m) (e : Bits)
    (w' w'' : x.Wq) :
    (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w') i)) =
      (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w'') i)) ↔
    w' = w'' := by
  constructor
  · intro h
    have hoff : ∀ a, a ∉ (x.B.stepAt ℓ).inW → w' a = w'' a := by
      intro a ha
      have := congrFun h a
      simpa [flipMask_not_mem _ _ a ha] using this
    have hz : ∀ a < (ℓ : ℕ), x.zAt w' a = x.zAt w'' a := by
      intro a ha
      unfold zAt
      apply List.map_congr_left
      intro b hb
      apply hoff
      exact (hN.2.2.2.2 ℓ a ℓ.2 (by omega) (by omega) b hb).2.1
    have hq := fullQuery_congr x rv e ℓ w' w'' hz
    rw [hq] at h
    funext i
    have := congrFun h i
    revert this
    cases w' i <;> cases w'' i <;> cases flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv e ℓ w'') i <;> simp
  · intro h; subst h; rfl

theorem uVer_unitary (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (ℓ : Fin x.m) :
    (x.uVer rv ℓ)ᴴ * x.uVer rv ℓ = 1 := by
  have hU := (Unitary.mem_iff.1 (circuit_unitary_mem (x.B.stepAt ℓ).circ)).1
  have hU' : ∀ a b : Qubits x.B.n, ∑ u, star ((x.B.stepAt ℓ).circ.unitary u a) *
      (x.B.stepAt ℓ).circ.unitary u b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext ⟨w', y'⟩ ⟨w'', y''⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uVer, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h2 : y' = y''
  · subst h2
    rw [Fintype.sum_prod_type]
    simp only [op_apply]
    simp only [Prod.mk.injEq, and_true]
    have : ∀ a : x.Wq, ∑ y : x.RE, star (if y = y' then (x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w') i)) else 0) *
        (if y = y' then (x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w'') i)) else 0) =
        star ((x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w') i))) *
        ((x.B.stepAt ℓ).circ.unitary a
          (fun i => xor (w'' i) (flipMask (x.B.stepAt ℓ).inW (x.fullQuery rv (toBits (y'.2 ℓ)) ℓ w'') i))) := by
      intro a
      rw [Finset.sum_eq_single y']
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [Finset.sum_congr rfl (fun a _ => this a), hU']
    exact if_congr (mask_key x hN rv ℓ _ w' w'') rfl rfl
  · have hne : ¬ ((w', y') = (w'', y'')) := fun h => h2 (Prod.mk.inj h).2
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    rintro ⟨a, y⟩ _
    by_cases h1 : y = y'
    · have : y ≠ y'' := fun h => h2 (h1 ▸ h)
      simp [this]
    · simp [h1]


theorem uChain_unitary (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (rnd : ℕ) :
    (x.uChain rv rnd)ᴴ * x.uChain rv rnd = 1 := by
  have : x.uChain rv rnd ∈ unitary (Matrix x.Sp x.Sp ℂ) := by
    unfold uChain
    apply Submonoid.list_prod_mem
    intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨ℓ, _, rfl⟩ := ha
    exact mem_unitary_of_star_mul _ (uVer_unitary x hN rv ℓ)
  exact (Unitary.mem_iff.1 this).1

theorem piVer_proj (rv : x.RVer) : (x.piVer rv)ᴴ = x.piVer rv ∧ x.piVer rv * x.piVer rv = x.piVer rv := by
  unfold piVer
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> simp
    · simp [hij, Ne.symm hij]
  · rw [Matrix.diagonal_mul_diagonal]
    apply congrArg
    funext s
    split_ifs <;> simp

theorem piAcc_proj (hN : x.B.IsNormalForm x.m) (rv : x.RVer) (rnd : ℕ) :
    (x.piAcc rv rnd)ᴴ = x.piAcc rv rnd ∧ x.piAcc rv rnd * x.piAcc rv rnd = x.piAcc rv rnd := by
  have hu := uChain_unitary x hN rv rnd
  have hu' : x.uChain rv rnd * (x.uChain rv rnd)ᴴ = 1 := mul_eq_one_comm.1 hu
  obtain ⟨h1, h2⟩ := piVer_proj x rv
  unfold piAcc
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1, Matrix.mul_assoc]
  · calc (x.uChain rv rnd)ᴴ * x.piVer rv * x.uChain rv rnd * ((x.uChain rv rnd)ᴴ * x.piVer rv * x.uChain rv rnd)
        = (x.uChain rv rnd)ᴴ * x.piVer rv * (x.uChain rv rnd * (x.uChain rv rnd)ᴴ) * x.piVer rv * x.uChain rv rnd := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hu', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (x.piVer rv), h2]

section rot
variable {S : Type} [Fintype S] [DecidableEq S]

theorem cNot_unitary (P : Matrix S S ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) :
    cNot P ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  have hs : star (cNot P) = cNot P := by
    refine Matrix.ext fun i j => ?_
    have h1' : star P = P := h1
    have h3 : star (1 - P) = 1 - P := by rw [star_sub, star_one, h1']
    fin_cases i <;> fin_cases j <;> simp [cNot, Matrix.conjTranspose_apply, h1', h3]
  have hm : cNot P * cNot P = 1 := by
    have h4 : (1 - P) * (1 - P) + P * P = 1 := by noncomm_ring; rw [h2]; abel
    have h5 : (1 - P) * P + P * (1 - P) = 0 := by noncomm_ring; rw [h2]; abel
    have h7 : P * P + (1 - P) * (1 - P) = 1 := by rw [add_comm]; exact h4
    have h6 : P * (1 - P) + (1 - P) * P = 0 := by rw [add_comm]; exact h5
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [cNot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h4, h5, h6, h7]
  rw [Unitary.mem_iff, hs]
  exact ⟨hm, hm⟩


theorem gate_unitary (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    g.map (algebraMap ℂ (Matrix S S ℂ)) ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  let f := algebraMap ℂ (Matrix S S ℂ)
  have hs : star (g.map f) = (star g).map f := by
    refine Matrix.ext fun i j => ?_
    exact (algebraMap_star_comm (R := ℂ) (A := Matrix S S ℂ) (g j i)).symm
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg
  have h2 : g * star g = 1 := Matrix.mem_unitaryGroup_iff.1 hg
  have hm : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ, a.map f * b.map f = (a * b).map f := by
    intro a b
    exact ((algebraMap ℂ (Matrix S S ℂ)).mapMatrix.map_mul a b).symm
  rw [Unitary.mem_iff, hs, hm, hm, h1, h2]
  have : (1 : Matrix (Fin 2) (Fin 2) ℂ).map f = 1 := (algebraMap ℂ (Matrix S S ℂ)).mapMatrix.map_one
  exact ⟨this, this⟩

theorem programOp_unitary (PA PB : Matrix S S ℂ) (hA : PAᴴ = PA ∧ PA * PA = PA)
    (hB : PBᴴ = PB ∧ PB * PB = PB) (p : RotationProgram)
    (hg : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    programOp PA PB p ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) := by
  unfold programOp
  apply Submonoid.list_prod_mem
  intro a ha
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  cases i with
  | callA => exact cNot_unitary _ hA.1 hA.2
  | callB => exact cNot_unitary _ hB.1 hB.2
  | gate g => exact gate_unitary g (hg g hi)

/-- Reading a block matrix `ancilla × ancilla` of operators on `S` as a matrix on `S × ancilla`. -/
def flatten (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun p q => M p.2 q.2 p.1 q.1

theorem flatten_mul (M N : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) :
    flatten (M * N) = flatten M * flatten N := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [flatten, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem flatten_star (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) :
    flatten (star M) = (flatten M)ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [flatten, Matrix.conjTranspose_apply]

theorem flatten_one : flatten (1 : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b
    · subst hab; simp [flatten]
    · simp [flatten, hab]
  · simp [flatten, hij, Matrix.one_apply]

theorem flatten_unitary (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ))
    (h : M ∈ unitary (Matrix (Fin 2) (Fin 2) (Matrix S S ℂ))) : (flatten M)ᴴ * flatten M = 1 := by
  rw [← flatten_star, ← flatten_mul, (Unitary.mem_iff.1 h).1, flatten_one]

end rot

theorem pack_length (l : List Bits) : (pack l).length = (l.map fun b => 2 * b.length + 1).sum := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have : pack (a :: l) = packOne a ++ pack l := by simp [pack]
    rw [this, List.length_append, ih]
    simp [packOne, List.length_flatMap]
    ring

theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]

theorem toBits_ofBits (n : ℕ) (b : Bits) (h : b.length = n) : toBits (ofBits n b) = b := by
  unfold toBits ofBits
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [h]

theorem toBits_injective {n : ℕ} : Function.Injective (toBits (n := n)) := List.ofFn_injective
theorem msgAt_length (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (head prev : Bits)
    (hh : head.length = x.V.qLen x.lam rnd) (hp : (rnd : ℕ) = 0 ∨ prev.length = x.E.skLen x.lam)
    (r : x.Rr) (ℓ : Fin x.m) : (x.msgAt rnd head prev r ℓ).length = x.eLen ℓ := by
  have hgen := hE.2.2.2.2.1
  have henc := hE.2.2.2.2.2.1
  have hq : x.eLen ℓ = (pack [zeros (x.E.pkLen x.lam), zeros (x.E.ctLen x.lam (x.V.qLen x.lam ℓ)),
      zeros (if (ℓ : ℕ) = 0 then 0 else x.E.ctLen x.lam (x.E.skLen x.lam))]).length := rfl
  have hvq := hV.2.2.2.1
  have hpl : (if ℓ = rnd then head else zeros (x.V.qLen x.lam ℓ)).length = x.V.qLen x.lam ℓ := by
    split_ifs with h
    · subst h; exact hh
    · exact zeros_length _
  have hsk : (ℓ : ℕ) ≠ 0 → (if ℓ = rnd then prev else
      if h : (ℓ : ℕ) - 1 < x.m then x.skOf (toBits (r ⟨(ℓ : ℕ) - 1, h⟩)) else []).length
        = x.E.skLen x.lam := by
    intro h0
    split_ifs with h h'
    · subst h
      rcases hp with hp | hp
      · exact absurd hp h0
      · exact hp
    · exact (hgen _ _).2
    · exfalso; exact h' (by have := ℓ.2; omega)
  rw [hq]
  unfold msgAt hatMessage
  rw [pack_length, pack_length]
  by_cases h0 : (ℓ : ℕ) = 0
  · rw [h0] at hpl
    simp [h0, zeros_length, hgen, henc, hpl]
  · have := hsk h0
    simp only [h0, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [zeros_length, hgen, henc, hpl, this]

theorem card_part (rnd : Fin x.m) :
    ∑ r : x.Rr, (if (∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) then (1 : ℝ) else 0)
      = (2 : ℝ) ^ (∑ ℓ : Fin x.m, if rnd ≤ ℓ then x.rLen ℓ else 0) := by
  rw [Finset.sum_boole]
  have : Finset.univ.filter (fun r : x.Rr => ∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) =
      Fintype.piFinset (fun ℓ : Fin x.m => if ℓ < rnd then ({fun _ => false} : Finset (Qubits (x.rLen ℓ)))
        else Finset.univ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h ℓ
      by_cases hl : ℓ < rnd
      · simp [hl, h ℓ hl]
      · simp [hl]
    · intro h ℓ hl
      have := h ℓ
      simpa [hl] using this
  rw [this, Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro ℓ _
  by_cases hl : ℓ < rnd
  · simp [hl, not_le.2 hl]
  · simp [hl, not_lt.1 hl]

theorem encState_sum (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (head prev : Bits)
    (hh : head.length = x.V.qLen x.lam rnd) (hp : (rnd : ℕ) = 0 ∨ prev.length = x.E.skLen x.lam) :
    ∑ y : x.RE, x.encState rnd head prev y * conj (x.encState rnd head prev y) = 1 := by
  set S := ∑ ℓ : Fin x.m, if rnd ≤ ℓ then x.rLen ℓ else 0 with hS
  set a : ℝ := (((Real.sqrt 2) ^ S)⁻¹ : ℝ) with ha
  have ha2 : a ^ 2 = ((2 : ℝ) ^ S)⁻¹ := by
    rw [ha, inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  let C : x.RE → Prop := fun p =>
    (∀ ℓ : Fin x.m, ℓ < rnd → p.1 ℓ = (fun _ => false) ∧ p.2 ℓ = (fun _ => false)) ∧
        (∀ ℓ : Fin x.m, rnd ≤ ℓ → toBits (p.2 ℓ) = x.msgAt rnd head prev p.1 ℓ)
  have h1 : ∀ y : x.RE, x.encState rnd head prev y * conj (x.encState rnd head prev y) =
      ((if C y then a ^ 2 else 0 : ℝ) : ℂ) := by
    intro y
    have : x.encState rnd head prev y = if C y then (a : ℂ) else 0 := rfl
    rw [this]
    by_cases hC : C y
    · simp [hC, ← Complex.ofReal_mul, sq]
    · simp [hC]
  simp only [h1]
  rw [← Complex.ofReal_sum]
  let e0 : x.Rr → x.Ee := fun r ℓ =>
    if ℓ < rnd then (fun _ => false) else ofBits (x.eLen ℓ) (x.msgAt rnd head prev r ℓ)
  have hC : ∀ r e, C (r, e) ↔ ((∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) ∧ e = e0 r) := by
    intro r e
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun ℓ hl => (h1 ℓ hl).1, ?_⟩
      funext ℓ
      by_cases hl : ℓ < rnd
      · simp only [e0, hl, if_true]
        exact (h1 ℓ hl).2
      · simp only [e0, hl, if_false]
        apply toBits_injective
        rw [toBits_ofBits _ _ (msgAt_length x hE hV rnd head prev hh hp r ℓ)]
        exact h2 ℓ (not_lt.1 hl)
    · rintro ⟨h1, rfl⟩
      refine ⟨fun ℓ hl => ⟨h1 ℓ hl, by simp [e0, hl]⟩, fun ℓ hl => ?_⟩
      simp only [e0, not_lt.2 hl, if_false]
      exact toBits_ofBits _ _ (msgAt_length x hE hV rnd head prev hh hp r ℓ)
  have hsum : ∑ y : x.RE, (if C y then (1 : ℝ) else 0) = (2 : ℝ) ^ S := by
    rw [Fintype.sum_prod_type, ← card_part x rnd]
    apply Finset.sum_congr rfl
    intro r _
    simp only [hC]
    by_cases hD : ∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false
    · rw [if_pos hD]
      have : ∀ e : x.Ee, (if ((∀ ℓ : Fin x.m, ℓ < rnd → r ℓ = fun _ => false) ∧ e = e0 r) then (1 : ℝ) else 0)
          = if e = e0 r then 1 else 0 := by
        intro e; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_ite_eq']
      simp
    · simp [hD]
  have : ∀ y : x.RE, (if C y then a ^ 2 else 0 : ℝ) = a ^ 2 * (if C y then 1 else 0) := by
    intro y; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, hsum, ha2]
  have h2 : (2 : ℝ) ^ S ≠ 0 := by positivity
  rw [inv_mul_cancel₀ h2]
  simp

theorem projRE_proj (φ : EuclideanSpace ℂ x.RE) (h : ∑ y : x.RE, φ y * conj (φ y) = 1) :
    (x.projRE φ)ᴴ = x.projRE φ ∧ x.projRE φ * x.projRE φ = x.projRE φ := by
  constructor
  · ext s s'
    by_cases hs : s.1 = s'.1
    · simp [projRE, Matrix.conjTranspose_apply, hs, mul_comm]
    · simp [projRE, Matrix.conjTranspose_apply, hs, Ne.symm hs]
  · ext ⟨w, y⟩ ⟨w', y'⟩
    simp only [Matrix.mul_apply, projRE, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    by_cases hw : w = w'
    · subst hw
      rw [Finset.sum_eq_single w]
      · simp only [if_true]
        have : ∀ z : x.RE, φ y * conj (φ z) * (φ z * conj (φ y')) = φ y * conj (φ y') * (φ z * conj (φ z)) := by
          intro z; ring
        simp only [this, ← Finset.mul_sum, h, mul_one]
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro z _
        simp [Ne.symm hb]
      · simp
    · rw [if_neg hw]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro z _
      by_cases h1 : w = b
      · subst h1; simp [hw]
      · simp [h1]

theorem epsQ_pos (hl : 1 ≤ x.lam) : 0 < x.epsQ ∧ x.epsQ < 1 := by
  unfold epsQ
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem delta_pos (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) : 0 < x.delta ∧ x.delta < 1 := by
  have hk : (1 : ℝ) ≤ x.k := by exact_mod_cast h.one_le.trans h.le_k
  have hm : (1 : ℝ) ≤ x.m := by exact_mod_cast h.rounds
  have hν := h.nu_pos
  have hνk := h.nu_le
  have hmu : 0 < x.mu := by unfold mu; positivity
  have hN : 1 ≤ x.N := by
    unfold N
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    have := Nat.ceil_eq_zero.1 h0
    have h1 : (0 : ℝ) < 20 * (x.k : ℝ) * x.lam / x.ν := by
      have : (1 : ℝ) ≤ x.lam := by exact_mod_cast hl
      positivity
    linarith
  have hN' : (1 : ℝ) ≤ x.N := by exact_mod_cast hN
  have hmu1 : x.mu ≤ 1 / 10 := by
    unfold mu
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < x.k) (by linarith : (0:ℝ) < x.m)]
  constructor
  · unfold delta; positivity
  · unfold delta
    rw [div_lt_one (by positivity)]
    nlinarith

theorem rot_unitary (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (PB PA : Matrix x.Sp x.Sp ℂ)
    (hA : PAᴴ = PA ∧ PA * PA = PA) (hB : PBᴴ = PB ∧ PB * PB = PB) :
    (x.rot PB PA)ᴴ * x.rot PB PA = 1 := by
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c h hl
  have hg := (h.rotation _ _ e1 e2 d1 d2).1
  have : x.rot PB PA = flatten (programOp PA PB (x.prog x.epsQ x.delta)) := rfl
  rw [this]
  convert flatten_unitary _ (programOp_unitary PA PB hA hB _ hg)

theorem conjOp_inv (A ρ : Matrix x.Tp x.Tp ℂ) (h : Aᴴ * A = 1) : conjOp Aᴴ (conjOp A ρ) = ρ := by
  unfold conjOp
  rw [Matrix.conjTranspose_conjTranspose]
  calc Aᴴ * (A * ρ * Aᴴ) * A = (Aᴴ * A) * ρ * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h]; simp


/-! ### Rank-one states -/

section rk
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `|u⟩⟨u|`. -/
def rk (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ := vecMulVec u.ofLp (star u.ofLp)

/-- `A u`. -/
noncomputable def ap (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

lemma weight_rk (u : EuclideanSpace ℂ ι) : RedCtx.weight (rk u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold RedCtx.weight rk Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma conjOp_rk (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    RedCtx.conjOp A (rk u) = rk (ap A u) := by
  unfold RedCtx.conjOp rk ap
  rw [mul_vecMulVec, vecMulVec_mul, WithLp.ofLp_toLp, star_mulVec]

lemma rk_psd (u : EuclideanSpace ℂ ι) : (rk u).PosSemidef := posSemidef_vecMulVec_self_star _

lemma conj_psd (A : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (h : ρ.PosSemidef) :
    (RedCtx.conjOp A ρ).PosSemidef := h.mul_mul_conjTranspose_same A

lemma weight_nonneg {ρ : Matrix ι ι ℂ} (h : ρ.PosSemidef) : 0 ≤ RedCtx.weight ρ :=
  (Complex.le_def.1 h.trace_nonneg).1

lemma weight_conj (A ρ : Matrix ι ι ℂ) :
    RedCtx.weight (RedCtx.conjOp A ρ) = (Aᴴ * A * ρ).trace.re := by
  unfold RedCtx.weight RedCtx.conjOp
  rw [Matrix.trace_mul_cycle]

lemma weight_unitary (A ρ : Matrix ι ι ℂ) (h : Aᴴ * A = 1) :
    RedCtx.weight (RedCtx.conjOp A ρ) = RedCtx.weight ρ := by
  rw [weight_conj, h, Matrix.one_mul]
  rfl

lemma weight_proj (P ρ : Matrix ι ι ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) :
    RedCtx.weight (RedCtx.conjOp P ρ) + RedCtx.weight (RedCtx.conjOp (1 - P) ρ)
      = RedCtx.weight ρ := by
  have h3 : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, h1]
  have h4 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero]
  rw [weight_conj, weight_conj, h1, h2, h3, h4, ← Complex.add_re, ← trace_add, ← Matrix.add_mul,
    add_sub_cancel, Matrix.one_mul]
  rfl

lemma norm_ap_unitary (A : Matrix ι ι ℂ) (h : Aᴴ * A = 1) (u : EuclideanSpace ℂ ι) :
    ‖ap A u‖ = ‖u‖ := by
  have := weight_unitary A (rk u) h
  rw [conjOp_rk, weight_rk, weight_rk] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma norm_ap_proj (P : Matrix ι ι ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) (u : EuclideanSpace ℂ ι) :
    ‖ap P u‖ ≤ ‖u‖ := by
  have := weight_proj P (rk u) h1 h2
  rw [conjOp_rk, conjOp_rk, weight_rk, weight_rk, weight_rk] at this
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [sq_nonneg ‖ap (1 - P) u‖]

lemma rk_polar (a c : EuclideanSpace ℂ ι) (t : ℝ) (ht : t ≠ 0) :
    rk a = ((1 : ℝ) : ℂ) • rk c + ((1 : ℝ) : ℂ) •
      ((((1 / 4 : ℝ)) : ℂ) • rk ((t : ℂ) • (a + c) + (t : ℂ)⁻¹ • (a - c)) +
        (((-(1 / 4) : ℝ)) : ℂ) • rk ((t : ℂ) • (a + c) - (t : ℂ)⁻¹ • (a - c))) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  ext i j
  simp only [rk, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, star_add, star_sub, star_mul', star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, map_inv₀]
  push_cast
  field_simp
  ring

/-- A linear, positive, weight non-increasing map to classical laws contracts the distance of two
pure states. -/
lemma pure_dist {O : Type} [Fintype O] (T : Matrix ι ι ℂ → O → ℝ)
    (lin : ∀ (s t : ℝ) ρ σ, T ((s : ℂ) • ρ + (t : ℂ) • σ) = s • T ρ + t • T σ)
    (pos : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef →
      (∀ o, 0 ≤ T ρ o) ∧ ∑ o, T ρ o ≤ RedCtx.weight ρ)
    (a c : EuclideanSpace ℂ ι) :
    ∑ o, |T (rk c) o - T (rk a) o| ≤ ‖a + c‖ * ‖a - c‖ := by
  have hnn : 0 ≤ ‖a + c‖ * ‖a - c‖ := by positivity
  by_cases hD : a - c = 0
  · rw [sub_eq_zero] at hD
    simpa [hD] using hnn
  by_cases hS : a + c = 0
  · have : rk c = rk a := by
      have hc : c = -a := eq_neg_of_add_eq_zero_right hS
      subst hc
      ext i j
      simp [rk, vecMulVec_apply]
    simpa [this] using hnn
  have hS' : 0 < ‖a + c‖ := norm_pos_iff.2 hS
  have hD' : 0 < ‖a - c‖ := norm_pos_iff.2 hD
  set t : ℝ := Real.sqrt (‖a - c‖ / ‖a + c‖) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hD' hS')
  have ht2 : t ^ 2 = ‖a - c‖ / ‖a + c‖ := Real.sq_sqrt (by positivity)
  set u := (t : ℂ) • (a + c) + (t : ℂ)⁻¹ • (a - c) with hu
  set v := (t : ℂ) • (a + c) - (t : ℂ)⁻¹ • (a - c) with hv
  have key : T (rk a) = (1 : ℝ) • T (rk c) + (1 : ℝ) •
      ((1 / 4 : ℝ) • T (rk u) + (-(1 / 4) : ℝ) • T (rk v)) := by
    conv_lhs => rw [rk_polar a c t ht0.ne']
    rw [lin, lin]
  have hpu := pos _ (rk_psd u)
  have hpv := pos _ (rk_psd v)
  rw [weight_rk] at hpu hpv
  have step : ∀ o, |T (rk c) o - T (rk a) o| ≤ (1 / 4) * (T (rk u) o + T (rk v) o) := by
    intro o
    have h := congrFun key o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have h1 := hpu.1 o
    have h2 := hpv.1 o
    rw [abs_le]
    constructor <;> linarith
  have hpar : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (t ^ 2 * ‖a + c‖ ^ 2 + (t ^ 2)⁻¹ * ‖a - c‖ ^ 2) := by
    have := parallelogram_law_with_norm ℂ ((t : ℂ) • (a + c)) ((t : ℂ)⁻¹ • (a - c))
    rw [← hu, ← hv] at this
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at this
    rw [this]
    rw [← inv_pow]
    ring
  calc ∑ o, |T (rk c) o - T (rk a) o|
      ≤ ∑ o, (1 / 4) * (T (rk u) o + T (rk v) o) := Finset.sum_le_sum fun o _ => step o
    _ = (1 / 4) * (∑ o, T (rk u) o + ∑ o, T (rk v) o) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have := hpu.2
        have := hpv.2
        linarith
    _ = ‖a + c‖ * ‖a - c‖ := by
        rw [hpar, ht2]
        field_simp
        ring

end rk

/-! ### The tail of the hybrids is a quantum instrument -/

variable (x : RedCtx)

lemma weight_lin {ι : Type} [Fintype ι] (s t : ℝ) (ρ σ : Matrix ι ι ℂ) :
    RedCtx.weight ((s : ℂ) • ρ + (t : ℂ) • σ)
      = s * RedCtx.weight ρ + t * RedCtx.weight σ := by
  simp [RedCtx.weight, trace_add, trace_smul, Complex.mul_re]

lemma conj_lin {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (s t : ℂ) (ρ σ : Matrix ι ι ℂ) :
    RedCtx.conjOp A (s • ρ + t • σ) = s • RedCtx.conjOp A ρ + t • RedCtx.conjOp A σ := by
  simp [RedCtx.conjOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma discard_lin (s t : ℂ) (ρ σ : Matrix x.Tp x.Tp ℂ) :
    x.discardRE (s • ρ + t • σ) = s • x.discardRE ρ + t • x.discardRE σ := by
  ext a b
  simp [RedCtx.discardRE, Finset.sum_add_distrib, Finset.mul_sum]

lemma append_lin (s t : ℂ) (ρ σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE) :
    x.appendRE (s • ρ + t • σ) φ = s • x.appendRE ρ φ + t • x.appendRE σ φ := by
  ext a b
  simp [RedCtx.appendRE]
  ring

lemma abort_lin (s t a b : ℝ) :
    x.abortLaw (s * a + t * b) = s • x.abortLaw a + t • x.abortLaw b := by
  funext o
  cases o <;> simp [RedCtx.abortLaw, Pi.single_apply]

lemma single_lin (o0 : x.Out) (s t a b : ℝ) :
    (Pi.single (some o0) (s * a + t * b) : x.Law)
      = s • Pi.single (some o0) a + t • Pi.single (some o0) b := by
  funext o
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

lemma tail_lin (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (s t : ℝ) (ρ σ : Matrix x.Tp x.Tp ℂ),
      x.tail rq rv f rnd acc ans ((s : ℂ) • ρ + (t : ℂ) • σ)
        = s • x.tail rq rv f rnd acc ans ρ + t • x.tail rq rv f rnd acc ans σ := by
  induction f with
  | zero => intro _ _ _ s t _ _; simp [RedCtx.tail]
  | succ f ih =>
    intro rnd acc ans s t ρ σ
    simp only [RedCtx.tail]
    simp only [conj_lin, weight_lin, abort_lin]
    rw [smul_add, smul_add, add_add_add_comm]
    congr 1
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp only [discard_lin, append_lin, conj_lin, ih]
      module
    · exact single_lin x _ _ _ _ _

lemma lift_mul (A B : Matrix x.Sp x.Sp ℂ) : x.lift (A * B) = x.lift A * x.lift B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change (if i = j then (A * B) a b else 0)
    = ∑ q : x.Sp × Fin 2, (if i = q.2 then A a q.1 else 0) * (if q.2 = j then B q.1 b else 0)
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h
    simp [Matrix.mul_apply]
  · simp [h]

lemma lift_one : x.lift 1 = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : i = j <;> simp [h1, h2]

lemma lift_star (A : Matrix x.Sp x.Sp ℂ) : (x.lift A)ᴴ = x.lift Aᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, conjTranspose_apply, apply_ite star, star_zero,
    @eq_comm _ j i]

lemma lift_sum {κ : Type} (s : Finset κ) (A : κ → Matrix x.Sp x.Sp ℂ) :
    x.lift (∑ k ∈ s, A k) = ∑ k ∈ s, x.lift (A k) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [RedCtx.lift, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

lemma lift_proj (P : Matrix x.Sp x.Sp ℂ) (h : Pᴴ = P ∧ P * P = P) :
    (x.lift P)ᴴ = x.lift P ∧ x.lift P * x.lift P = x.lift P := by
  rw [lift_star, ← lift_mul, h.1, h.2]
  exact ⟨rfl, rfl⟩

lemma lift_unitary (P : Matrix x.Sp x.Sp ℂ) (h : Pᴴ * P = 1) :
    (x.lift P)ᴴ * x.lift P = 1 := by
  rw [lift_star, ← lift_mul, h, lift_one]

lemma meas_sum (rnd : Fin x.m) :
    ∑ a : Qubits (x.rLen rnd), ∑ b : Qubits (x.eLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      (x.measOp rnd a b c)ᴴ * x.measOp rnd a b c = 1 := by
  set reset : x.Sp → x.Sp := fun s => (s.1, (Function.update s.2.1 rnd (fun _ => false),
          Function.update s.2.2 rnd (fun _ => false))) with hreset
  set C : Qubits (x.rLen rnd) → Qubits (x.eLen rnd) → Qubits (x.B.outLen rnd) → x.Sp → Prop :=
    fun a b c s => s.2.1 rnd = a ∧ s.2.2 rnd = b ∧ x.zAt s.1 rnd = toBits c with hC
  have hM : ∀ a b c s' s, x.measOp rnd a b c s' s = if C a b c s ∧ s' = reset s then 1 else 0 := by
    intro a b c s' s
    simp only [RedCtx.measOp, Matrix.of_apply, hC, hreset, and_assoc]
  have inj : ∀ a b c s t, C a b c s → C a b c t → reset s = reset t → s = t := by
    intro a b c s t hs ht h
    obtain ⟨w, r, e⟩ := s
    obtain ⟨w', r', e'⟩ := t
    simp only [hreset, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have key : ∀ {β : Fin x.m → Type} (f g : (i : Fin x.m) → β i) (z : β rnd),
        Function.update f rnd z = Function.update g rnd z → f rnd = g rnd → f = g := by
      intro β f g z hu hr
      funext i
      by_cases hi : i = rnd
      · subst hi; exact hr
      · have := congrFun hu i
        simpa [Function.update_of_ne hi] using this
    have e1 : r = r' := key r r' _ h2 (hs.1.trans ht.1.symm)
    have e2 : e = e' := key e e' _ h3 (hs.2.1.trans ht.2.1.symm)
    rw [h1, e1, e2]
  have entry : ∀ a b c s t, ((x.measOp rnd a b c)ᴴ * x.measOp rnd a b c) s t
      = if s = t ∧ C a b c s then 1 else 0 := by
    intro a b c s t
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, hM]
    rw [Finset.sum_eq_single (reset s)]
    · by_cases hs : C a b c s
      · by_cases hst : s = t
        · subst hst; simp [hs]
        · have : ¬ (C a b c t ∧ reset s = reset t) := fun h => hst (inj a b c s t hs h.1 h.2)
          simp [hs, hst, this]
      · simp [hs]
    · intro y _ hy
      simp [hy]
    · simp
  ext s t
  simp only [Matrix.sum_apply, entry]
  rw [Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp only [true_and, if_true]
    have hlen : (x.zAt s.1 rnd).length = x.B.outLen rnd := by
      simp [RedCtx.zAt, Strategy.outLen]
    have hc : ∀ c : Qubits (x.B.outLen rnd), x.zAt s.1 rnd = toBits c ↔
        c = ofBits (x.B.outLen rnd) (x.zAt s.1 rnd) := by
      intro c
      constructor
      · intro h
        apply toBits_injective
        rw [toBits_ofBits _ _ hlen, h]
      · rintro rfl
        rw [toBits_ofBits _ _ hlen]
    simp only [hC, hc, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_const_zero, Finset.mem_univ, if_true]
  · simp [hst]

lemma weight_meas (rnd : Fin x.m) (σ : Matrix x.Tp x.Tp ℂ) :
    ∑ a : Qubits (x.rLen rnd), ∑ b : Qubits (x.eLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      RedCtx.weight (RedCtx.conjOp (x.lift (x.measOp rnd a b c)) σ) = RedCtx.weight σ := by
  simp only [weight_conj, lift_star, ← lift_mul, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul,
    ← lift_sum]
  rw [meas_sum, lift_one, Matrix.one_mul]
  rfl

lemma discard_psd {ρ : Matrix x.Tp x.Tp ℂ} (h : ρ.PosSemidef) : (x.discardRE ρ).PosSemidef := by
  have : x.discardRE ρ = ∑ y : x.RE, ρ.submatrix (fun a : x.WO => ((a.1, y), a.2))
      (fun a : x.WO => ((a.1, y), a.2)) := by
    ext a b
    simp [RedCtx.discardRE, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ fun y _ => h.submatrix _

lemma append_psd {σ : Matrix x.WO x.WO ℂ} (h : σ.PosSemidef) (φ : EuclideanSpace ℂ x.RE) :
    (x.appendRE σ φ).PosSemidef := by
  set M : Matrix x.Tp x.WO ℂ := Matrix.of fun p a => if a = (p.1.1, p.2) then φ p.1.2 else 0 with hM
  have : x.appendRE σ φ = M * σ * Mᴴ := by
    ext p q
    simp only [RedCtx.appendRE, hM, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply,
      apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, RCLike.star_def]
    ring
  rw [this]
  exact h.mul_mul_conjTranspose_same M

lemma sum_split (F : x.Tp → ℂ) :
    ∑ p : x.Tp, F p = ∑ a : x.WO, ∑ y : x.RE, F ((a.1, y), a.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]

lemma weight_discard (ρ : Matrix x.Tp x.Tp ℂ) :
    RedCtx.weight (x.discardRE ρ) = RedCtx.weight ρ := by
  unfold RedCtx.weight
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [sum_split x (fun p => ρ p p)]
  rfl

lemma weight_append (σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE)
    (hφ : ∑ y, φ y * conj (φ y) = 1) :
    RedCtx.weight (x.appendRE σ φ) = RedCtx.weight σ := by
  unfold RedCtx.weight
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [sum_split x (fun p => x.appendRE σ φ p p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ y : x.RE, x.appendRE σ φ ((a.1, y), a.2) ((a.1, y), a.2)
      = σ a a * (φ y * conj (φ y)) := by
    intro y
    simp only [RedCtx.appendRE, Matrix.of_apply, Prod.mk.eta]
    ring
  simp only [this, ← Finset.mul_sum, hφ, mul_one]

lemma sum_abort (w : ℝ) : ∑ o, x.abortLaw w o = w := by
  simp [RedCtx.abortLaw]

lemma abort_nonneg (w : ℝ) (hw : 0 ≤ w) (o) : 0 ≤ x.abortLaw w o := by
  simp only [RedCtx.abortLaw, Pi.single_apply]
  split_ifs <;> simp [hw]

lemma tail_pos (c0 : ℝ) (h : x.Standing c0) (hl : 1 ≤ x.lam) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (ρ : Matrix x.Tp x.Tp ℂ),
      ρ.PosSemidef → (∀ o, 0 ≤ x.tail rq rv f rnd acc ans ρ o) ∧
        ∑ o, x.tail rq rv f rnd acc ans ρ o ≤ RedCtx.weight ρ := by
  induction f with
  | zero =>
    intro _ _ _ ρ hρ
    simp [RedCtx.tail, weight_nonneg hρ]
  | succ f ih =>
    intro rnd acc ans ρ hρ
    set Q := x.lift (x.piAcc rv rnd) with hQ
    have hQp := lift_proj x _ (piAcc_proj x h.normal rv rnd)
    have hU := lift_unitary x _ (uVer_unitary x h.normal rv rnd)
    set σ := RedCtx.conjOp (x.lift (x.uVer rv rnd)) (RedCtx.conjOp Q ρ) with hσ
    have hσp : σ.PosSemidef := conj_psd _ (conj_psd _ hρ)
    have htot : RedCtx.weight (RedCtx.conjOp (1 - Q) ρ) + RedCtx.weight σ = RedCtx.weight ρ := by
      rw [hσ, weight_unitary _ _ hU, add_comm]
      exact weight_proj _ _ hQp.1 hQp.2
    have h1 : 0 ≤ RedCtx.weight (RedCtx.conjOp (1 - Q) ρ) := weight_nonneg (conj_psd _ hρ)
    simp only [RedCtx.tail, ← hQ, ← hσ]
    have main : ∀ (a : Qubits (x.rLen rnd)) (b : Qubits (x.eLen rnd))
        (c : Qubits (x.B.outLen rnd)),
        let ρc := RedCtx.conjOp (x.lift (x.measOp rnd a b c)) σ
        let acc' : x.Partial := (Function.update acc.1 rnd a, Function.update acc.2.1 rnd b,
          Function.update acc.2.2 rnd c)
        let sk := x.skOf (toBits a)
        let ans' := ans ++ [x.E.dec x.lam sk (coordMsg 0 (toBits c))]
        let L : x.Law := if h : (rnd : ℕ) + 1 < x.m then
            let nxt : Fin x.m := ⟨(rnd : ℕ) + 1, h⟩
            let ρd := RedCtx.conjOp (x.rot (x.projRE (x.encZero nxt sk)) (x.piAcc rv nxt)) ρc
            let Pl := x.lift (x.projRE (x.encZero nxt sk))
            let φ := x.encState nxt (x.V.query x.lam (toBits rq) nxt ans') sk
            x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pl) ρd)) +
              x.tail rq rv f nxt acc' ans'
                (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
                  (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ))
          else
            Pi.single (some (rq, rv, acc'.1, acc'.2.1, acc'.2.2)) (RedCtx.weight ρc)
        (∀ o, 0 ≤ L o) ∧ ∑ o, L o ≤ RedCtx.weight ρc := by
      intro a b c ρc acc' sk ans' L
      have hρc : ρc.PosSemidef := conj_psd _ hσp
      by_cases hn : (rnd : ℕ) + 1 < x.m
      · simp only [L, dif_pos hn]
        set nxt : Fin x.m := ⟨(rnd : ℕ) + 1, hn⟩ with hnxt
        have hsk : sk.length = x.E.skLen x.lam := (h.scheme.2.2.2.2.1 _ _).2
        have hz : ∑ y, (x.encZero nxt sk) y * conj ((x.encZero nxt sk) y) = 1 :=
          encState_sum x h.scheme h.verifier nxt _ sk (zeros_length _) (Or.inr hsk)
        set φ := x.encState nxt (x.V.query x.lam (toBits rq) nxt ans') sk with hφdef
        have hφ : ∑ y, φ y * conj (φ y) = 1 :=
          encState_sum x h.scheme h.verifier nxt _ sk (h.verifier.2.2.2.1 _ _ _ _) (Or.inr hsk)
        have hPA := piAcc_proj x h.normal rv nxt
        have hPz := projRE_proj x _ hz
        have hR := rot_unitary x c0 h hl _ _ hPA hPz
        have hR' := rot_unitary x c0 h hl _ _ hPA (projRE_proj x _ hφ)
        set ρd := RedCtx.conjOp (x.rot (x.projRE (x.encZero nxt sk)) (x.piAcc rv nxt)) ρc with hρd
        have hρdp : ρd.PosSemidef := conj_psd _ hρc
        set Pl := x.lift (x.projRE (x.encZero nxt sk)) with hPl
        have hPlp := lift_proj x _ hPz
        have hnext : (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
            (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ)).PosSemidef :=
          conj_psd _ (append_psd x (discard_psd x (conj_psd _ hρdp)) φ)
        have hw : RedCtx.weight (RedCtx.conjOp (x.rot (x.projRE φ) (x.piAcc rv nxt))ᴴ
            (x.appendRE (x.discardRE (RedCtx.conjOp Pl ρd)) φ))
            = RedCtx.weight (RedCtx.conjOp Pl ρd) := by
          rw [weight_unitary, weight_append x _ _ hφ, weight_discard]
          rw [conjTranspose_conjTranspose]
          exact mul_eq_one_comm.1 hR'
        obtain ⟨p1, p2⟩ := ih nxt acc' ans' _ hnext
        have ha := weight_nonneg (conj_psd (1 - Pl) hρdp)
        refine ⟨fun o => add_nonneg (abort_nonneg x _ ha o) (p1 o), ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_abort]
        rw [hw] at p2
        have e1 : RedCtx.weight (RedCtx.conjOp Pl ρd) + RedCtx.weight (RedCtx.conjOp (1 - Pl) ρd)
            = RedCtx.weight ρd := weight_proj _ _ hPlp.1 hPlp.2
        have e2 : RedCtx.weight ρd = RedCtx.weight ρc := weight_unitary _ _ hR
        linarith
      · simp only [L, dif_neg hn]
        have hw := weight_nonneg hρc
        refine ⟨fun o => ?_, by simp⟩
        simp only [Pi.single_apply]
        split_ifs <;> simp [hw]
    constructor
    · intro o
      rw [Pi.add_apply]
      refine add_nonneg (abort_nonneg x _ h1 o) ?_
      simp only [Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => (main a b c).1 o
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_abort]
      rw [← htot]
      refine add_le_add le_rfl ?_
      rw [← weight_meas x rnd σ]
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun c _ => (main a b c).2

/-! ### The rotation error -/

section abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

open scoped InnerProductSpace

lemma jordan_sum (PA : H →L[ℂ] H) {κ : Type} [Fintype κ] (S : κ → Submodule ℂ H)
    (horth : ∀ i j, i ≠ j → S i ⟂ S j) (htot : iSup S = ⊤) (v : κ → H) (hv : ∀ j, v j ∈ S j)
    (hact : ∀ j, ∀ y ∈ S j, PA y = ⟪v j, y⟫_ℂ • v j) (y : H) :
    PA y = ∑ j, ⟪v j, y⟫_ℂ • v j := by
  have hy : y ∈ iSup S := by rw [htot]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem i z hz =>
    rw [Finset.sum_eq_single i]
    · exact hact i z hz
    · intro k _ hk
      have : ⟪v k, z⟫_ℂ = 0 :=
        Submodule.isOrtho_iff_inner_eq.1 (horth k i hk) _ (hv k) _ hz
      rw [this, zero_smul]
    · simp
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, inner_add_right, add_smul, Finset.sum_add_distrib]

lemma rot_error (PA PB : H →L[ℂ] H) (hA : IsHermitianProjector PA) (hB : IsHermitianProjector PB)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : H →L[ℂ] H)
    (hU : ∀ J : JordanDecomposition PA PB, IsRotationUnitary J ε δ U)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hmem : PB ψ = ψ) :
    ‖U (PA ψ) - PB (U (PA ψ))‖ ^ 2 ≤ δ ^ 2 + 2 * ε := by
  obtain ⟨J⟩ := lemma_3_8 PA PB hA hB
  have hrot := hU J
  have hv : ∀ j, J.v j ∈ J.S j := fun j => by
    rw [J.span_v j]; exact Submodule.subset_span (by simp)
  have hw : ∀ j, J.w j ∈ J.S j := fun j => by
    rw [J.span_w j]; exact Submodule.subset_span (by simp)
  have sumA := jordan_sum PA J.S J.orthogonal J.total J.v hv J.act_A
  have sumB := jordan_sum PB J.S J.orthogonal J.total J.w hw J.act_B
  have normv : ∀ j, ‖J.v j‖ = 1 ∨ J.v j = 0 := by
    intro j
    rcases J.dim j with h1 | h2
    · rcases (J.one_dim j h1).1 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · exact Or.inl (J.two_dim j h2).1
  set p : ℝ := ‖PA ψ‖ ^ 2 with hp
  by_cases hp0 : PA ψ = 0
  · rw [hp0]
    simp only [map_zero, sub_self, norm_zero]
    nlinarith [sq_nonneg δ]
  have hn : 0 < ‖PA ψ‖ := norm_pos_iff.2 hp0
  have hp_pos : 0 < p := by positivity
  have hAA : ∀ y, PA (PA y) = PA y := fun y => by
    have := congrArg (fun T : H →L[ℂ] H => T y) hA.2.eq
    simpa using this
  set υ : H := ((‖PA ψ‖ : ℂ))⁻¹ • PA ψ with hυ
  have hυ1 : ‖υ‖ = 1 := by
    rw [hυ, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  have hυA : PA υ = υ := by rw [hυ, map_smul, hAA]
  have hA_sym : ∀ y z : H, ⟪PA y, z⟫_ℂ = ⟪y, PA z⟫_ℂ := fun y z => hA.1.isSymmetric y z
  have hB_sym : ∀ y z : H, ⟪PB y, z⟫_ℂ = ⟪y, PB z⟫_ℂ := fun y z => hB.1.isSymmetric y z
  have hinner : ∀ j, ⟪J.v j, PA ψ⟫_ℂ = (J.sv j : ℂ) * ⟪J.w j, ψ⟫_ℂ := by
    intro j
    have h1 : PA (J.v j) = J.v j := by
      rw [J.act_A j _ (hv j)]
      rcases normv j with h | h
      · rw [inner_self_eq_norm_sq_to_K, h]; simp
      · simp [h]
    have h2 : PB (J.v j) = (J.sv j : ℂ) • J.w j := by
      rw [J.act_B j _ (hv j), J.overlap]
    rw [← hA_sym, h1]
    conv_lhs => rw [← hmem]
    rw [← hB_sym, h2, inner_smul_left, Complex.conj_ofReal]
  have hbessel : ∑ j, ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 = 1 := by
    have h1 : ⟪ψ, ψ⟫_ℂ = ∑ j, ((‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => arg 3; rw [← hmem, sumB ψ]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ← inner_conj_symm ψ (J.w j), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [inner_self_eq_norm_sq_to_K, hψ, ← Complex.ofReal_sum] at h1
    have h2 : ((1 : ℝ) : ℂ) = ((∑ j, ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1]; simp
    exact (Complex.ofReal_injective h2).symm
  set α : J.idx → ℂ := fun j => ⟪J.v j, υ⟫_ℂ with hα
  have hαsum : υ = ∑ j, α j • J.v j := by
    conv_lhs => rw [← hυA, sumA υ]
  have hlow : ∑ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ δ ^ 2 / p := by
    have : ∀ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ δ ^ 2 / p * ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 := by
      intro j
      split_ifs with hs
      · have e : ‖α j‖ ^ 2 = J.sv j ^ 2 / p * ‖⟪J.w j, ψ⟫_ℂ‖ ^ 2 := by
          simp only [hα, hυ]
          rw [inner_smul_right, hinner, norm_mul, norm_mul, norm_inv, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
            abs_of_nonneg (J.sv_nonneg j), hp]
          field_simp
        rw [e]
        have := J.sv_nonneg j
        gcongr
      · positivity
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    rw [← Finset.mul_sum, hbessel, mul_one]
  have key := corollary_3_10 PA PB hA hB J ε δ (δ ^ 2 / p) hε0 hε1 hδ0 hδ1 U hrot υ hυ1 hυA α
    hαsum hlow
  have hPA : PA ψ = (‖PA ψ‖ : ℂ) • υ := by
    rw [hυ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have hp1 : p ≤ 1 := by
    have : ‖PA ψ‖ ≤ 1 := by
      have h1 : ‖PA ψ‖ ^ 2 ≤ ‖PA ψ‖ * ‖ψ‖ := by
        have : ⟪PA ψ, PA ψ⟫_ℂ = ⟪PA ψ, ψ⟫_ℂ := by rw [hA_sym, hAA, ← hA_sym]
        have h2 := norm_inner_le_norm (𝕜 := ℂ) (PA ψ) ψ
        rw [← this, inner_self_eq_norm_sq_to_K] at h2
        simpa using h2
      rw [hψ, mul_one] at h1
      nlinarith
    rw [hp]
    nlinarith
  have hscale : ‖U (PA ψ) - PB (U (PA ψ))‖ ^ 2 = p * ‖U υ - PB (U υ)‖ ^ 2 := by
    have hh : U (PA ψ) = (‖PA ψ‖ : ℂ) • U υ := by rw [← map_smul, ← hPA]
    rw [hh, PB.map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn, mul_pow]
  rw [hscale]
  calc p * ‖U υ - PB (U υ)‖ ^ 2 ≤ p * (δ ^ 2 / p + 2 * ε) :=
        mul_le_mul_of_nonneg_left key hp_pos.le
    _ = δ ^ 2 + p * (2 * ε) := by field_simp
    _ ≤ δ ^ 2 + 2 * ε := by nlinarith

end abstract

/-! ### One attempt -/

/-- `u ⊗ |0⟩_O`. -/
noncomputable def emb (u : EuclideanSpace ℂ x.Sp) : EuclideanSpace ℂ x.Tp :=
  WithLp.toLp 2 fun p => if p.2 = 0 then u p.1 else 0

lemma norm_emb (u : EuclideanSpace ℂ x.Sp) : ‖emb x u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [emb, Fin.sum_univ_two]

lemma emb_sub (u v : EuclideanSpace ℂ x.Sp) : emb x (u - v) = emb x u - emb x v := by
  ext p
  simp only [emb, PiLp.sub_apply]
  split_ifs <;> simp

lemma lift_emb (A : Matrix x.Sp x.Sp ℂ) (u : EuclideanSpace ℂ x.Sp) :
    ap (x.lift A) (emb x u) = emb x (ap A u) := by
  ext ⟨s, o⟩
  simp only [ap, emb, Matrix.mulVec, dotProduct, RedCtx.lift, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases o <;> simp

lemma rot_emb (PB PA : Matrix x.Sp x.Sp ℂ)
    (h10 : programOp PA PB (x.prog x.epsQ x.delta) 1 0 = 0) (u : EuclideanSpace ℂ x.Sp) :
    ap (x.rot PB PA) (emb x u)
      = emb x (ap (programOp PA PB (x.prog x.epsQ x.delta) 0 0) u) := by
  ext ⟨s, o⟩
  simp only [ap, emb, Matrix.mulVec, dotProduct, RedCtx.rot, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases o <;> simp [h10]

lemma programOp_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (PA PB : A) (p : RotationProgram) (i j : Fin 2) :
    programOp (f PA) (f PB) p i j = f (programOp PA PB p i j) := by
  have hi : ∀ q : RotationInstr, instrOp (f PA) (f PB) q = f.mapMatrix (instrOp PA PB q) := by
    intro q
    cases q with
    | callA =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp [instrOp, cNot]
    | callB =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp [instrOp, cNot]
    | gate g =>
      ext a b
      simp [instrOp]
  have : programOp (f PA) (f PB) p = f.mapMatrix (programOp PA PB p) := by
    unfold programOp
    rw [map_list_prod, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun q _ => hi q
  rw [this]
  rfl

lemma error_bound (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (PA PB : Matrix x.Sp x.Sp ℂ)
    (hA : PAᴴ = PA ∧ PA * PA = PA) (hB : PBᴴ = PB ∧ PB * PB = PB)
    (ψ : EuclideanSpace ℂ x.Sp) (hψ : ‖ψ‖ = 1) (hmem : ap PB ψ = ψ) :
    ‖ap (x.rot PB PA) (emb x (ap PA ψ))
        - ap (x.lift PB) (ap (x.rot PB PA) (emb x (ap PA ψ)))‖ ^ 2
      ≤ x.delta ^ 2 + 2 * x.epsQ := by
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c h hl
  have hrot := (h.rotation _ _ e1 e2 d1 d2).2.2.2.2
  let f := Matrix.toEuclideanCLM (n := x.Sp) (𝕜 := ℂ)
  let g : Matrix x.Sp x.Sp ℂ →ₐ[ℂ] (EuclideanSpace ℂ x.Sp →L[ℂ] EuclideanSpace ℂ x.Sp) :=
    f.toAlgEquiv.toAlgHom
  have gf : ∀ A, g A = f A := fun _ => rfl
  have hproj : ∀ P : Matrix x.Sp x.Sp ℂ, Pᴴ = P ∧ P * P = P → IsHermitianProjector (f P) := by
    intro P hP
    refine ⟨?_, ?_⟩
    · show star (f P) = f P
      rw [← map_star, star_eq_conjTranspose, hP.1]
    · show f P * f P = f P
      rw [← map_mul, hP.2]
  have hr := hrot (EuclideanSpace ℂ x.Sp) (f PA) (f PB) (hproj _ hA) (hproj _ hB)
  have h10 : programOp PA PB (x.prog x.epsQ x.delta) 1 0 = 0 := by
    have := hr.1
    rw [← gf, ← gf, programOp_map g] at this
    exact f.injective (this.trans (map_zero f).symm)
  have hU : f (programOp PA PB (x.prog x.epsQ x.delta) 0 0)
      = programOp (f PA) (f PB) (x.prog x.epsQ x.delta) 0 0 := by
    rw [← gf, ← gf, ← gf, programOp_map g]
  rw [rot_emb x PB PA h10, lift_emb, ← emb_sub, norm_emb]
  have hfap : ∀ (A : Matrix x.Sp x.Sp ℂ) (u), ap A u = f A u := fun _ _ => rfl
  simp only [hfap]
  rw [hU]
  exact rot_error (f PA) (f PB) (hproj _ hA) (hproj _ hB) x.epsQ x.delta e1 e2 d1 d2 _
    (fun J => hr.2.2 J) ψ hψ (by rw [← hfap]; exact hmem)

lemma after_bound (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (r0 : Fin x.m)
    (hr0 : (r0 : ℕ) = 0) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) :
    let φ := x.encState r0 (x.V.query x.lam (toBits rq) r0 []) []
    let ρ := RedCtx.conjOp (x.lift (x.piAcc rv r0)) (x.appendRE x.freshCopy φ)
    ∑ o, |x.afterAccept .h12 r0 rq rv ρ o - x.afterAccept .h13 r0 rq rv ρ o|
      ≤ 3 * (x.delta + 3 / 2 * Real.sqrt x.epsQ) := by
  intro φ ρ
  obtain ⟨e1, e2⟩ := epsQ_pos x hl
  obtain ⟨d1, d2⟩ := delta_pos x c h hl
  have hφ : ∑ y, φ y * conj (φ y) = 1 :=
    encState_sum x h.scheme h.verifier r0 _ [] (h.verifier.2.2.2.1 _ _ _ _) (Or.inl hr0)
  have hA := piAcc_proj x h.normal rv r0
  have hB := projRE_proj x φ hφ
  set PA := x.piAcc rv r0 with hPA
  set PB := x.projRE φ with hPB
  set ψ : EuclideanSpace ℂ x.Sp := WithLp.toLp 2 fun s => x.B.init s.1 * φ s.2 with hψdef
  have hinit : ‖x.B.init‖ = 1 := h.valid.1
  have hψ : ‖ψ‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hφn : ∑ y, ‖φ y‖ ^ 2 = 1 := by
      have : ∀ y, φ y * conj (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [this] at hφ
      exact_mod_cast hφ
    simp only [hψdef, norm_mul, mul_pow, ← Finset.mul_sum, hφn, mul_one, one_pow]
    rw [← EuclideanSpace.norm_sq_eq, hinit, one_pow]
  have hmem : ap PB ψ = ψ := by
    ext ⟨w, y⟩
    simp only [ap, hψdef, Matrix.mulVec, dotProduct, hPB, RedCtx.projRE, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [if_true]
      have : ∀ z, φ y * conj (φ z) * (x.B.init w * φ z)
          = x.B.init w * φ y * (φ z * conj (φ z)) := fun z => by ring
      simp only [this, ← Finset.mul_sum, hφ, mul_one]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hρ0 : x.appendRE x.freshCopy φ = rk (emb x ψ) := by
    ext ⟨⟨w, y⟩, o⟩ ⟨⟨w', y'⟩, o'⟩
    simp only [RedCtx.appendRE, RedCtx.freshCopy, Matrix.of_apply, rk, vecMulVec_apply,
      Pi.star_apply, emb, hψdef]
    by_cases ho : o = 0 <;> by_cases ho' : o' = 0 <;> simp [ho, ho']
    ring
  set a := emb x (ap PA ψ) with ha
  have hρ : ρ = rk a := by
    simp only [ρ, ← hPA]
    rw [hρ0, conjOp_rk, lift_emb]
  set R := x.rot PB PA with hR
  have hRu : Rᴴ * R = 1 := rot_unitary x c h hl _ _ hA hB
  have hRu' : R * Rᴴ = 1 := mul_eq_one_comm.1 hRu
  have hRu'' : (Rᴴ)ᴴ * Rᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hRu'
  set Pp := x.lift PB with hPp
  have hPpp := lift_proj x _ hB
  set b := ap R a with hb
  set d := ap Pp b with hd
  set c' := ap Rᴴ d with hc'
  set T : Matrix x.Tp x.Tp ℂ → x.Law := x.tail rq rv x.m r0 x.noRecord [] with hT
  have h13 : x.afterAccept .h13 r0 rq rv ρ = T (rk a) := by
    have : x.afterAccept .h13 r0 rq rv ρ
        = T (RedCtx.conjOp Rᴴ (RedCtx.conjOp R ρ)) := rfl
    rw [this, conjOp_inv x _ _ hRu, hρ]
  have h12 : x.afterAccept .h12 r0 rq rv ρ
      = x.abortLaw (RedCtx.weight (RedCtx.conjOp (1 - Pp) (RedCtx.conjOp R ρ)))
        + T (RedCtx.conjOp Rᴴ (RedCtx.conjOp Pp (RedCtx.conjOp R ρ))) := rfl
  rw [hρ] at h12
  simp only [conjOp_rk, ← hb, ← hd, ← hc', weight_rk] at h12
  rw [← hρ] at h12
  set e : ℝ := ‖ap (1 - Pp) b‖ ^ 2 with he
  have hsub : ap (1 - Pp) b = b - d := by
    rw [hd]
    ext p
    simp [ap, sub_mulVec]
  have heb : e ≤ x.delta ^ 2 + 2 * x.epsQ := by
    rw [he, hsub]
    exact error_bound x c h hl PA PB hA hB ψ hψ hmem
  have han : ‖a‖ ≤ 1 := by
    rw [ha, norm_emb, ← hψ]
    exact norm_ap_proj PA hA.1 hA.2 ψ
  have hbn : ‖b‖ = ‖a‖ := norm_ap_unitary R hRu a
  have hcn : ‖c'‖ ≤ 1 := by
    rw [hc', norm_ap_unitary _ hRu'']
    exact (norm_ap_proj Pp hPpp.1 hPpp.2 b).trans (hbn ▸ han)
  have hac : ‖a - c'‖ = Real.sqrt e := by
    have h1 : a = ap Rᴴ b := by
      ext p
      simp only [hb, ap, WithLp.ofLp_toLp, mulVec_mulVec, hRu, one_mulVec]
    have h2 : a - c' = ap Rᴴ (b - d) := by
      rw [h1, hc']
      ext p
      simp [ap, mulVec_sub]
    rw [h2, norm_ap_unitary _ hRu'', he, hsub, Real.sqrt_sq (norm_nonneg _)]
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    have hq : (1 - Pp)ᴴ = 1 - Pp ∧ (1 - Pp) * (1 - Pp) = 1 - Pp := by
      refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hPpp.1], ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPpp.2, sub_self,
        sub_zero]
    have : ‖ap (1 - Pp) b‖ ≤ 1 := (norm_ap_proj _ hq.1 hq.2 b).trans (hbn ▸ han)
    rw [he]
    nlinarith [norm_nonneg (ap (1 - Pp) b)]
  have hse : e ≤ Real.sqrt e := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsb : Real.sqrt e ≤ x.delta + 3 / 2 * Real.sqrt x.epsQ := by
    refine (Real.sqrt_le_left (by positivity)).2 (heb.trans ?_)
    have h1 := Real.sq_sqrt e1.le
    have h2 : 0 ≤ x.delta * Real.sqrt x.epsQ := mul_nonneg d1.le (Real.sqrt_nonneg _)
    nlinarith
  have hdist := pure_dist T (tail_lin x rq rv x.m r0 x.noRecord [])
    (tail_pos x c h hl rq rv x.m r0 x.noRecord []) a c'
  have hsum : ‖a + c'‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [h12, h13]
  calc ∑ o, |(x.abortLaw e + T (rk c')) o - T (rk a) o|
      ≤ ∑ o, (x.abortLaw e o + |T (rk c') o - T (rk a) o|) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [Pi.add_apply, add_sub_assoc]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (abort_nonneg x e he0 o)]
    _ = e + ∑ o, |T (rk c') o - T (rk a) o| := by
        rw [Finset.sum_add_distrib, sum_abort]
    _ ≤ Real.sqrt e + 2 * Real.sqrt e := by
        refine add_le_add hse (hdist.trans ?_)
        rw [hac]
        exact mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
    _ ≤ _ := by linarith


/-! ### Averages and negligible functions -/

lemma avg_bound {κ O : Type} [Fintype κ] [Fintype O] (F G : κ → O → ℝ) (B : ℝ)
    (hne : (Fintype.card κ : ℝ) ≠ 0) (h : ∀ k, ∑ o, |F k o - G k o| ≤ B) :
    ∑ o, |(((Fintype.card κ : ℝ))⁻¹ • ∑ k, F k) o - (((Fintype.card κ : ℝ))⁻¹ • ∑ k, G k) o|
      ≤ B := by
  have hc : (0 : ℝ) ≤ ((Fintype.card κ : ℝ))⁻¹ := by positivity
  calc ∑ o, |(((Fintype.card κ : ℝ))⁻¹ • ∑ k, F k) o - (((Fintype.card κ : ℝ))⁻¹ • ∑ k, G k) o|
      ≤ ∑ o, ((Fintype.card κ : ℝ))⁻¹ * ∑ k, |F k o - G k o| := by
        refine Finset.sum_le_sum fun o _ => ?_
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
    _ = ((Fintype.card κ : ℝ))⁻¹ * ∑ k, ∑ o, |F k o - G k o| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Fintype.card κ : ℝ))⁻¹ * ∑ _k : κ, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) hc
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne,
          one_mul]

lemma negl_of_poly (μ : ℕ → ℝ) (P : Polynomial ℕ)
    (h : ∀ n, 0 ≤ μ n ∧ μ n ≤ 3 * ((P.eval n : ℕ) : ℝ) * Real.sqrt (1 / 2) ^ n) : Negligible μ := by
  refine ⟨fun n => (h n).1, fun c => ?_⟩
  set r := Real.sqrt (1 / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos]; norm_num
  set D := P.natDegree
  set C : ℝ := ((P.eval 1 : ℕ) : ℝ) with hC
  have hpoly : ∀ n, ((P.eval n : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ D := by
    intro n
    have : P.eval n ≤ P.eval 1 * (n + 1) ^ D := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [one_pow, mul_one]
      have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact Nat.mul_le_mul le_rfl ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) hi'))
    rw [hC]
    exact_mod_cast this
  have lim : Filter.Tendsto (fun n : ℕ => 3 * C / r * ((((n + 1 : ℕ) : ℝ)) ^ (D + c) * r ^ (n + 1)))
      Filter.atTop (nhds (3 * C / r * 0)) :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one (D + c) hr0.le hr1).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul _
  rw [mul_zero] at lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (lim.eventually_lt_const one_pos)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have e : 3 * C / r * ((((n + 1 : ℕ) : ℝ)) ^ (D + c) * r ^ (n + 1))
      = (3 * (C * ((n : ℝ) + 1) ^ D) * r ^ n) * ((n : ℝ) + 1) ^ c := by
    push_cast
    rw [pow_add, pow_succ r]
    field_simp
  rw [e] at h1
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
  refine (h n).2.trans ?_
  gcongr
  exact hpoly n

/-! ### All attempts -/

lemma attempts_bound (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) (r0 : Fin x.m)
    (hr0 : (r0 : ℕ) = 0) (rq : Qubits (x.V.coins x.lam)) (s : ℕ) :
    ∑ o, |x.attempts .h12 r0 rq s o - x.attempts .h13 r0 rq s o|
      ≤ s * (3 * (x.delta + 3 / 2 * Real.sqrt x.epsQ)) := by
  set β := 3 * (x.delta + 3 / 2 * Real.sqrt x.epsQ) with hβ
  have hβ0 : 0 ≤ β := by
    have := (delta_pos x c h hl).1
    positivity
  induction s with
  | zero => simp [RedCtx.attempts]
  | succ s ih =>
    set φ := x.encState r0 (x.V.query x.lam (toBits rq) r0 []) [] with hφdef
    have hφ : ∑ y, φ y * conj (φ y) = 1 :=
      encState_sum x h.scheme h.verifier r0 _ [] (h.verifier.2.2.2.1 _ _ _ _) (Or.inl hr0)
    set ρ₀ := x.appendRE x.freshCopy φ with hρ₀
    have hinit : ‖x.B.init‖ = 1 := h.valid.1
    have hfresh : x.freshCopy.PosSemidef ∧ RedCtx.weight x.freshCopy = 1 := by
      set v : EuclideanSpace ℂ x.WO := WithLp.toLp 2 fun a => if a.2 = 0 then x.B.init a.1 else 0
        with hv
      have : x.freshCopy = rk v := by
        ext ⟨w, o⟩ ⟨w', o'⟩
        simp only [RedCtx.freshCopy, Matrix.of_apply, rk, vecMulVec_apply, Pi.star_apply, hv]
        by_cases ho : o = 0 <;> by_cases ho' : o' = 0 <;> simp [ho, ho']
      rw [this]
      refine ⟨rk_psd _, ?_⟩
      have hn : ‖v‖ ^ 2 = ‖x.B.init‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [hv, Fin.sum_univ_two]
      rw [weight_rk, hn, hinit, one_pow]
    have hρp : ρ₀.PosSemidef := append_psd x hfresh.1 φ
    have hρw : RedCtx.weight ρ₀ = 1 := by
      rw [hρ₀, weight_append x _ _ hφ, hfresh.2]
    have step : ∀ rv : x.RVer,
        let P := x.lift (x.piAcc rv r0)
        ∑ o, |(RedCtx.weight (RedCtx.conjOp (1 - P) ρ₀) • x.attempts .h12 r0 rq s
              + x.afterAccept .h12 r0 rq rv (RedCtx.conjOp P ρ₀)) o
            - (RedCtx.weight (RedCtx.conjOp (1 - P) ρ₀) • x.attempts .h13 r0 rq s
              + x.afterAccept .h13 r0 rq rv (RedCtx.conjOp P ρ₀)) o|
          ≤ s * β + β := by
      intro rv P
      have hP := lift_proj x _ (piAcc_proj x h.normal rv r0)
      set w := RedCtx.weight (RedCtx.conjOp (1 - P) ρ₀) with hw
      have hw0 : 0 ≤ w := weight_nonneg (conj_psd _ hρp)
      have hw1 : w ≤ 1 := by
        have e : RedCtx.weight (RedCtx.conjOp P ρ₀) + w = RedCtx.weight ρ₀ :=
          weight_proj P ρ₀ hP.1 hP.2
        have := weight_nonneg (conj_psd P hρp)
        linarith
      have haft := after_bound x c h hl r0 hr0 rq rv
      refine le_trans (Finset.sum_le_sum (g := fun o =>
        w * |x.attempts .h12 r0 rq s o - x.attempts .h13 r0 rq s o|
          + |x.afterAccept .h12 r0 rq rv (RedCtx.conjOp P ρ₀) o
              - x.afterAccept .h13 r0 rq rv (RedCtx.conjOp P ρ₀) o|) fun o _ => ?_) ?_
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [add_sub_add_comm, ← mul_sub]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hw0]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add ?_ haft
        exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hw1).trans ih
    have unfold12 : ∀ st : RedCtx.Stage, st ≠ .h0 → x.attempts st r0 rq (s + 1)
        = x.avgVer fun rv =>
          RedCtx.weight (RedCtx.conjOp (1 - x.lift (x.piAcc rv r0)) ρ₀) • x.attempts st r0 rq s
            + x.afterAccept st r0 rq rv (RedCtx.conjOp (x.lift (x.piAcc rv r0)) ρ₀) := by
      intro st hst
      simp only [RedCtx.attempts, if_neg hst, ← hφdef, ← hρ₀]
    rw [unfold12 .h12 (by decide), unfold12 .h13 (by decide)]
    unfold RedCtx.avgVer
    have hcard : (0 : ℝ) < (Fintype.card x.RVer : ℝ) := by
      have : Nonempty x.RVer := ⟨fun _ _ => false⟩
      exact_mod_cast Fintype.card_pos
    refine (avg_bound _ _ ((s : ℝ) * β + β) hcard.ne' step).trans (le_of_eq ?_)
    push_cast
    ring

lemma half_bound (c : ℝ) (h : x.Standing c) (r0 : Fin x.m) (hr0 : (r0 : ℕ) = 0) :
    x.lawTD (x.hybrid .h12 r0) (x.hybrid .h13 r0)
      ≤ x.mu + 3 * (x.N : ℝ) * Real.sqrt x.epsQ := by
  have hmu0 : 0 ≤ x.mu := by
    have := h.nu_pos
    unfold RedCtx.mu
    positivity
  have hrhs : 0 ≤ x.mu + 3 * (x.N : ℝ) * Real.sqrt x.epsQ := by positivity
  by_cases hl : 1 ≤ x.lam
  swap
  · have hlam : x.lam = 0 := by omega
    have hN : x.N = 0 := by simp [RedCtx.N, hlam]
    have : x.hybrid .h12 r0 = x.hybrid .h13 r0 := by
      unfold RedCtx.hybrid
      simp only [hN]
      rfl
    rw [this]
    unfold RedCtx.lawTD
    simpa using hrhs
  set β := 3 * (x.delta + 3 / 2 * Real.sqrt x.epsQ) with hβ
  have hcard : Fintype.card (Qubits (x.V.coins x.lam)) = 2 ^ x.V.coins x.lam := by
    simp [Qubits]
  have hsum : ∑ o, |x.hybrid .h12 r0 o - x.hybrid .h13 r0 o| ≤ x.N * β := by
    unfold RedCtx.hybrid
    have e : ((2 : ℝ) ^ x.V.coins x.lam) = (Fintype.card (Qubits (x.V.coins x.lam)) : ℝ) := by
      rw [hcard]; push_cast; rfl
    rw [e]
    have hne : ((Fintype.card (Qubits (x.V.coins x.lam)) : ℝ)) ≠ 0 := by
      rw [← e]; positivity
    exact avg_bound _ _ _ hne fun rq => attempts_bound x c h hl r0 hr0 rq x.N
  have hN : 3 / 2 * (x.N : ℝ) * x.delta ≤ x.mu := by
    have hmu1 : x.mu ≤ 1 := by
      have hk : (1 : ℝ) ≤ x.k := by exact_mod_cast h.one_le.trans h.le_k
      have hm : (1 : ℝ) ≤ x.m := by exact_mod_cast h.rounds
      have hνk := h.nu_le
      unfold RedCtx.mu
      rw [div_le_one (by positivity)]
      nlinarith
    rcases Nat.eq_zero_or_pos x.N with h0 | h0
    · simp [h0, hmu0]
    have h1 : (1 : ℝ) ≤ x.N := by exact_mod_cast h0
    have e : 3 / 2 * (x.N : ℝ) * x.delta = 3 / 4 * x.mu ^ 2 / x.N := by
      unfold RedCtx.delta
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hmu0]
  have h2 : 0 ≤ (x.N : ℝ) * Real.sqrt x.epsQ := by positivity
  unfold RedCtx.lawTD
  have : (x.N : ℝ) * β = 3 * (x.N : ℝ) * x.delta + 9 / 2 * ((x.N : ℝ) * Real.sqrt x.epsQ) := by
    rw [hβ]; ring
  nlinarith

end TightPQRepetition.Main.Dev.L56

namespace TightPQRepetition.Main
open QAlgorithms

theorem chk_lemma_5_6 (E : EncScheme) (V : Verifier)
    (B : ℕ → Strategy) (k k' t' : ℕ → ℕ) (ν : ℕ → ℝ) (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (h : IsHybridFamily E V B k k' t' ν prog c)
    (r0 : (lam : ℕ) → Fin (redCtx E V B k k' t' ν prog lam).m)
    (hr0 : ∀ lam, ((r0 lam : Fin _) : ℕ) = 0) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      (redCtx E V B k k' t' ν prog lam).lawTD
        ((redCtx E V B k k' t' ν prog lam).hybrid .h12 (r0 lam))
        ((redCtx E V B k k' t' ν prog lam).hybrid .h13 (r0 lam)) ≤
      (redCtx E V B k k' t' ν prog lam).mu + μ lam := by
  obtain ⟨_, hk, _, _, hν, hS⟩ := h
  refine ⟨fun lam => 3 * ((redCtx E V B k k' t' ν prog lam).N : ℝ)
      * Real.sqrt (redCtx E V B k k' t' ν prog lam).epsQ, ?_, fun lam =>
      Dev.L56.half_bound _ c (hS lam) (r0 lam) (hr0 lam)⟩
  obtain ⟨hνpos, q, ⟨Q, hQ⟩, hqpos, hqν⟩ := hν
  obtain ⟨K, hK⟩ := hk
  set P : Polynomial ℕ := 20 * K * Polynomial.X * Q + 1 with hP
  have hN : ∀ lam, (redCtx E V B k k' t' ν prog lam).N ≤ P.eval lam := by
    intro lam
    show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ ≤ P.eval lam
    refine Nat.ceil_le.2 ?_
    have h1 : 20 * (k lam : ℝ) * lam / ν lam ≤ 20 * (k lam : ℝ) * lam * q lam := by
      have hq : (0 : ℝ) < q lam := by exact_mod_cast hqpos lam
      have h2 := hqν lam
      rw [div_le_iff₀ hq] at h2
      rw [div_le_iff₀ (hνpos lam)]
      have h3 : 0 ≤ 20 * (k lam : ℝ) * lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    refine h1.trans ?_
    have h4 : 20 * k lam * lam * q lam ≤ P.eval lam := by
      simp only [hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      refine le_trans ?_ (Nat.le_succ _)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hK lam)) le_rfl) (hQ lam)
    exact_mod_cast h4
  refine Dev.L56.negl_of_poly _ P ?_
  intro lam
  show 0 ≤ 3 * ((redCtx E V B k k' t' ν prog lam).N : ℝ) * Real.sqrt ((1 / 2) ^ lam) ∧
    3 * ((redCtx E V B k k' t' ν prog lam).N : ℝ) * Real.sqrt ((1 / 2) ^ lam)
      ≤ 3 * ((P.eval lam : ℕ) : ℝ) * Real.sqrt (1 / 2) ^ lam
  refine ⟨by positivity, ?_⟩
  have e : Real.sqrt ((1 / 2) ^ lam) = Real.sqrt (1 / 2) ^ lam := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [e]
  gcongr
  exact_mod_cast hN lam

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_5_6 := @TightPQRepetition.Main.chk_lemma_5_6
