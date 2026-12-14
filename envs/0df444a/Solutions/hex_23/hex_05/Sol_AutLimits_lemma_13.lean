-- Prove2me | solution 1 for AutLimits.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:32:18.687089+00:00
-- url     : https://prove2.me/submissions/e650aca6-a9c7-40f7-b718-136fc9b18556

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_23056437

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

@[simp] lemma qubitOf_inl' (i : Q) : qubitOf (Sum.inl i : Q ⊕ Q) = i := rfl
@[simp] lemma qubitOf_inr' (i : Q) : qubitOf (Sum.inr i : Q ⊕ Q) = i := rfl
@[simp] lemma bitType_inl' (i : Q) : bitType (Sum.inl i : Q ⊕ Q) = 0 := rfl
@[simp] lemma bitType_inr' (i : Q) : bitType (Sum.inr i : Q ⊕ Q) = 1 := rfl

/-- Restriction of a binary vector to the qubits satisfying `P`. -/
def projL (P : Q → Prop) [DecidablePred P] : BVec Q →ₗ[ZMod 2] BVec Q where
  toFun v := fun p => if P (qubitOf p) then v p else 0
  map_add' v w := by
    funext p
    by_cases h : P (qubitOf p) <;> simp [h]
  map_smul' c v := by
    funext p
    by_cases h : P (qubitOf p) <;> simp [h]

lemma projL_apply (P : Q → Prop) [DecidablePred P] (v : BVec Q) (p : Q ⊕ Q) :
    projL P v p = if P (qubitOf p) then v p else 0 := rfl

/-- If restriction to the qubits satisfying `P` preserves the stabilizer space of an
indecomposable code, then `P` holds everywhere or nowhere. -/
lemma split_of_proj {k : ℕ} (C : StabilizerCode Q k) (hC : ¬ IsDecomposable C)
    (P : Q → Prop) [DecidablePred P]
    (hA : ∀ v ∈ C.space, projL P v ∈ C.space) :
    (∀ i, ¬ P i) ∨ (∀ i, P i) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  apply hC
  have hB : ∀ v ∈ C.space, projL (fun i => ¬ P i) v ∈ C.space := by
    intro v hv
    have : projL (fun i => ¬ P i) v = v - projL P v := by
      funext p
      by_cases h : P (qubitOf p) <;> simp [projL_apply, h]
    rw [this]
    exact C.space.sub_mem hv (hA v hv)
  refine ⟨{i | P i}, ⟨i, hi⟩, ⟨j, hj⟩, C.space.map (projL P),
    C.space.map (projL (fun i => ¬ P i)), ?_, ?_, ?_⟩
  · rintro _ ⟨w, _, rfl⟩ q hq
    simp only [Set.mem_ofPred_eq] at hq
    exact ⟨by simp [projL_apply, hq], by simp [projL_apply, hq]⟩
  · rintro _ ⟨w, _, rfl⟩ q hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hq
    exact ⟨by simp [projL_apply, hq], by simp [projL_apply, hq]⟩
  · apply le_antisymm
    · intro v hv
      have hsplit : v = projL P v + projL (fun i => ¬ P i) v := by
        funext p
        by_cases h : P (qubitOf p) <;> simp [projL_apply, h]
      rw [hsplit]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) (Submodule.mem_map_of_mem hv)
    · apply sup_le
      · rintro _ ⟨w, hw, rfl⟩
        exact hA w hw
      · rintro _ ⟨w, hw, rfl⟩
        exact hB w hw

lemma sum_ite_helper (a b : Q) (x : ZMod 2) (y : Q → ZMod 2) :
    (∑ c, (if a = c then x else 0) * (if c = b then y c else 0)) =
      if a = b then x * y a else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

lemma lm_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inl b) = if a = b then V a 0 0 else 0 := rfl
lemma lm_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inr b) = if a = b then V a 0 1 else 0 := rfl
lemma lm_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inl b) = if a = b then V a 1 0 else 0 := rfl
lemma lm_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inr b) = if a = b then V a 1 1 else 0 := rfl

lemma localMat_mul (V W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V * localMat W = localMat (fun i => V i * W i) := by
  ext p q
  cases p <;> cases q <;>
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, lm_ll, lm_lr, lm_rl, lm_rr]
    rw [sum_ite_helper, sum_ite_helper]
    split_ifs with h
    · subst h
      simp [Fin.sum_univ_two]
    · simp

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  cases p <;> cases q <;>
  · simp only [lm_ll, lm_lr, lm_rl, lm_rr]
    split_ifs with h <;> simp [h, Matrix.one_apply]

lemma localMat_add (V W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V + localMat W = localMat (fun i => V i + W i) := by
  ext p q
  cases p <;> cases q <;>
  · simp only [Matrix.add_apply, lm_ll, lm_lr, lm_rl, lm_rr]
    split_ifs with h <;> simp

lemma localMat_pow (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (n : ℕ) :
    localMat V ^ n = localMat (fun i => V i ^ n) := by
  induction n with
  | zero => simp [localMat_one]
  | succ n ih => rw [pow_succ, ih, localMat_mul]; simp [pow_succ]

lemma localMat_ind_mulVec (P : Q → Prop) [DecidablePred P] (v : BVec Q) :
    localMat (fun i => if P i then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else 0) *ᵥ v =
      projL P v := by
  funext p
  rw [projL_apply]
  cases p with
  | inl a =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_ll, lm_lr, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ha : P a <;> simp [ha]
  | inr a =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_rl, lm_rr, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ha : P a <;> simp [ha]

lemma key2 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), X.det ≠ 0 →
    X ^ 2 + X ^ 4 = if (X = cHS ∨ X = cSH) then 1 else 0 := by
  unfold cHS cSH
  decide

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  simp [permMat, Matrix.one_apply]

end P2M_23056437

open P2M_23056437

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
    (hC : ¬ IsDecomposable C) (V : Q → GL (Fin 2) (ZMod 2)) (hV : Preserves C (autMat 1 V)) :
    (∀ i, (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ cHS ∧ (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ cSH) ∨
    (∀ i, (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = cHS ∨ (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = cSH) := by
  set M := autMat 1 V with hMdef
  have hM : M = localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    rw [hMdef, autMat, permMat_one, one_mul]
  have hpres : ∀ v ∈ C.space, M *ᵥ v ∈ C.space := by
    intro v hv
    have : Matrix.toLin' M v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hv
    rw [hV, Matrix.toLin'_apply] at this
    exact this
  have hpow : ∀ n : ℕ, ∀ v ∈ C.space, (M ^ n) *ᵥ v ∈ C.space := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact ih _ (hpres v hv)
  let P : Q → Prop := fun i =>
    (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = cHS ∨ (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = cSH
  have hM24 : M ^ 2 + M ^ 4 =
      localMat (fun i => if P i then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else 0) := by
    rw [hM, localMat_pow, localMat_pow, localMat_add]
    congr 1
    funext i
    apply key2
    have := Matrix.isUnits_det_units (V i)
    exact this.ne_zero
  have hA : ∀ v ∈ C.space, projL P v ∈ C.space := by
    intro v hv
    rw [← localMat_ind_mulVec, ← hM24, Matrix.add_mulVec]
    exact C.space.add_mem (hpow 2 v hv) (hpow 4 v hv)
  rcases split_of_proj C hC P hA with h | h
  · left
    intro i
    exact not_or.mp (h i)
  · right
    exact h
