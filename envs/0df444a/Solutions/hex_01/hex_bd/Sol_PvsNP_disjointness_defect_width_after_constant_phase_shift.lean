-- Prove2me | solution 1 for PvsNP.disjointness_defect_width_after_constant_phase_shift
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:20.871876+00:00
-- url     : https://prove2.me/submissions/44a383ee-b0ec-4851-a2ae-4e3cad514705

import Mathlib

set_option autoImplicit false

namespace PvsNP.OrderedMatrixResidual

open scoped BigOperators

variable {F W : Type} [Field F]

private def bitDisjoint (a b : Bool) : F := if a && b then 0 else 1

private def bitInverse (a b : Bool) : F :=
  if a then (if b then -1 else 1) else (if b then 1 else 0)

private theorem bit_inverse (a b : Bool) :
    (∑ z : Bool, (bitDisjoint a z : F)*bitInverse z b) = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [bitDisjoint,bitInverse]

noncomputable def disjointMatrix (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) F :=
  fun a b => ∏ i, bitDisjoint (a i) (b i)

private noncomputable def disjointInverse (m : ℕ) :
    Matrix (Fin m → Bool) (Fin m → Bool) F :=
  fun a b => ∏ i, bitInverse (a i) (b i)

private theorem disjoint_mul_inverse (m : ℕ) :
    disjointMatrix m * disjointInverse m = (1 : Matrix (Fin m → Bool) (Fin m → Bool) F) := by
  classical
  ext a b
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ q : Fin m → Bool, (∏ i, (bitDisjoint (a i) (q i) : F)) *
    (∏ i, bitInverse (q i) (b i))) = _
  simp_rw [← Finset.prod_mul_distrib]
  have split := Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun i z => (bitDisjoint (a i) z : F)*bitInverse z (b i))
  rw [← split]
  simp_rw [bit_inverse]
  by_cases eq : a=b
  · subst b
    simp
  · rw [if_neg eq]
    have diff : ∃ i, a i ≠ b i := by
      by_contra! same
      exact eq (funext same)
    obtain ⟨i, different⟩ := diff
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [different])

theorem disjointMatrix_indicator (m : ℕ) (a b : Fin m → Bool) :
    (disjointMatrix m a b : F) =
      if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0 := by
  classical
  by_cases noIntersection : ∀ i, ¬(a i = true ∧ b i = true)
  · rw [if_pos noIntersection]
    unfold disjointMatrix
    apply Finset.prod_eq_one
    intro i _
    have h : ¬(a i && b i) = true := by simpa only [Bool.and_eq_true] using noIntersection i
    simp [bitDisjoint,h]
  · rw [if_neg noIntersection]
    push Not at noIntersection
    obtain ⟨i, ha,hb⟩ := noIntersection
    unfold disjointMatrix
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bitDisjoint,ha,hb])

/-- The two sides of a separated representation of bit disjointness
must carry the full 2^m-dimensional pairing. -/
theorem split_disjointness_width [Fintype W] (m : ℕ)
    (left : Matrix (Fin m → Bool) W F) (right : Matrix W (Fin m → Bool) F)
    (agrees : ∀ a b, (left*right) a b =
      if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0) :
    2^m ≤ Fintype.card W := by
  classical
  have model : left*right = disjointMatrix m := by
    ext a b
    rw [agrees,disjointMatrix_indicator]
  have full : Fintype.card (Fin m → Bool) ≤ (disjointMatrix m : Matrix _ _ F).rank := calc
    _ = (disjointMatrix m * disjointInverse m : Matrix (Fin m → Bool) (Fin m → Bool) F).rank := by
      rw [disjoint_mul_inverse, Matrix.rank_one]
    _ ≤ _ := Matrix.rank_mul_le_left (disjointMatrix m) (disjointInverse m)
  have transfer := Matrix.rank_mul_le_left left right
  rw [model] at transfer
  have bound := full.trans (transfer.trans (Matrix.rank_le_card_width left))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using bound

end PvsNP.OrderedMatrixResidual

set_option autoImplicit false

namespace PvsNP.DefectPhaseWidth

open scoped BigOperators

variable {F : Type} [Field F]

/-- Two aligned samples share the entire fine neighborhood except for a
spatially constant phase shift. Their future output tags are respectively
zero and the disjointness bit. The local linear predictor is arbitrary. -/
theorem disjointness_width_after_phase_difference {V W₀ W₁ : Type}
    [AddCommGroup V] [Module F V] [Fintype W₀] [Fintype W₁] (m : ℕ)
    (predict : V →ₗ[F] F)
    (payload : (Fin m → Bool) → (Fin m → Bool) → V)
    (phase₀ phase₁ : V)
    (left₀ : Matrix (Fin m → Bool) W₀ F) (right₀ : Matrix W₀ (Fin m → Bool) F)
    (left₁ : Matrix (Fin m → Bool) W₁ F) (right₁ : Matrix W₁ (Fin m → Bool) F)
    (sample₀ : ∀ a b, (left₀ * right₀) a b = -predict (payload a b + phase₀))
    (sample₁ : ∀ a b, (left₁ * right₁) a b =
      (if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0) -
        predict (payload a b + phase₁)) :
    2^m ≤ Fintype.card W₀ + Fintype.card W₁ + 1 := by
  classical
  let left : Matrix (Fin m → Bool) ((W₀ ⊕ W₁) ⊕ Unit) F :=
    fun a j => match j with
      | .inl (.inl k) => -left₀ a k
      | .inl (.inr k) => left₁ a k
      | .inr _ => predict phase₁ - predict phase₀
  let right : Matrix ((W₀ ⊕ W₁) ⊕ Unit) (Fin m → Bool) F :=
    fun j b => match j with
      | .inl (.inl k) => right₀ k b
      | .inl (.inr k) => right₁ k b
      | .inr _ => 1
  have exact_bit : ∀ a b, (left * right) a b =
      if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0 := by
    intro a b
    calc
      (left * right) a b =
          - (left₀ * right₀) a b + (left₁ * right₁) a b +
            (predict phase₁ - predict phase₀) := by
        simp only [Matrix.mul_apply]
        simp [Fintype.sum_sum_type, left, right]
      _ = _ := by
        rw [sample₀, sample₁]
        simp only [map_add]
        ring
  simpa using PvsNP.OrderedMatrixResidual.split_disjointness_width m left right exact_bit

/-- The oscillator phase advances by one modulo three. -/
def nextPhase (p : Fin 3) : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def phaseAt (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

theorem next_phaseAt (t : ℕ) : nextPhase (phaseAt t) = phaseAt (t + 1) := by
  apply Fin.ext
  change (t % 3 + 1) % 3 = (t + 1) % 3
  simp only [Nat.mod_add_mod]

def inside (t : ℕ) (a : ℤ) : Prop := -(t : ℤ) ≤ a ∧ a ≤ (t : ℤ)

instance (t : ℕ) (a : ℤ) : Decidable (inside t a) := by unfold inside; infer_instance

def phaseWave (t : ℕ) (a : ℤ) : Option (Fin 3) :=
  if inside t a then some (phaseAt t) else none

def updatePhase (current : ℤ → Option (Fin 3)) (a : ℤ) : Option (Fin 3) :=
  (match current a with
  | some p => some p
  | none =>
    match current (a - 1) with
    | some p => some p
    | none => current (a + 1)).map nextPhase

/-- Growing the active interval by one cell on each side preserves one
global oscillator phase at every active site. -/
theorem phase_wave_step (t : ℕ) : updatePhase (phaseWave t) = phaseWave (t + 1) := by
  funext a
  have arrive : inside (t + 1) a ↔ inside t a ∨ inside t (a - 1) ∨ inside t (a + 1) := by
    simp only [inside, Nat.cast_add, Nat.cast_one]
    omega
  by_cases center : inside t a
  · have after := arrive.mpr (Or.inl center)
    simp [updatePhase, phaseWave, center, after, next_phaseAt]
  · by_cases left : inside t (a - 1)
    · have after := arrive.mpr (Or.inr (Or.inl left))
      simp [updatePhase, phaseWave, center, left, after, next_phaseAt]
    · by_cases right : inside t (a + 1)
      · have after := arrive.mpr (Or.inr (Or.inr right))
        simp [updatePhase, phaseWave, center, left, right, after, next_phaseAt]
      · have after : ¬inside (t + 1) a := by rw [arrive]; simp [center, left, right]
        simp [updatePhase, phaseWave, center, left, right, after]

/-- The synchronized phase expands from a single initially active origin. -/
theorem phase_wave_run (t : ℕ) : (updatePhase^[t]) (phaseWave 0) = phaseWave t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, phase_wave_step]

end PvsNP.DefectPhaseWidth

theorem solution {F V W₀ W₁ : Type}
    [Field F] [AddCommGroup V] [Module F V] [Fintype W₀] [Fintype W₁] (m : ℕ)
    (predict : V →ₗ[F] F)
    (payload : (Fin m → Bool) → (Fin m → Bool) → V)
    (phase₀ phase₁ : V)
    (left₀ : Matrix (Fin m → Bool) W₀ F) (right₀ : Matrix W₀ (Fin m → Bool) F)
    (left₁ : Matrix (Fin m → Bool) W₁ F) (right₁ : Matrix W₁ (Fin m → Bool) F)
    (sample₀ : ∀ a b, (left₀ * right₀) a b = -predict (payload a b + phase₀))
    (sample₁ : ∀ a b, (left₁ * right₁) a b =
      (if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0) -
        predict (payload a b + phase₁)) :
    2^m ≤ Fintype.card W₀ + Fintype.card W₁ + 1 := by
  exact PvsNP.DefectPhaseWidth.disjointness_width_after_phase_difference
    m predict payload phase₀ phase₁ left₀ right₀ left₁ right₁ sample₀ sample₁
