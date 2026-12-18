-- Prove2me | solution 1 for XORFullTilt.Hardness.Supplement.optimal_support
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:08:28.493804+00:00
-- url     : https://prove2.me/submissions/732b1cbe-416d-41d6-a222-7fd939bc6c85

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame
import Definitions.hex_ef.hex_5f.Def_XORFullTilt_Hardness_Supplement_ReducedSupport
import Theorems.hex_d2.hex_32.Thm_XORFullTilt_Hardness_quantum_cubes

open Matrix Kronecker

namespace OSaux

open XORFullTilt.Hardness XORFullTilt.Hardness.Supplement
open scoped MatrixOrder ComplexOrder

variable {d e : ℕ}

lemma born_add_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ + P₂) Q = born ψ P₁ Q + born ψ P₂ Q := by
  simp only [born, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_add_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ + Q₂) = born ψ P Q₁ + born ψ P Q₂ := by
  simp only [born, Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_sub_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ - P₂) Q = born ψ P₁ Q - born ψ P₂ Q := by
  have := born_add_left ψ (P₁ - P₂) P₂ Q
  rw [sub_add_cancel] at this
  linarith

lemma born_sub_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ - Q₂) = born ψ P Q₁ - born ψ P Q₂ := by
  have := born_add_right ψ P (Q₁ - Q₂) Q₂
  rw [sub_add_cancel] at this
  linarith

lemma born_zero_left (ψ : State d e) (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ 0 Q = 0 := by
  simp [born]

lemma born_one_one (ψ : State d e) : born ψ 1 1 = 1 := by
  simp only [born, Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  have : star ψ.vec ⬝ᵥ ψ.vec = ((∑ i, Complex.normSq (ψ.vec i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma born_nonneg (ψ : State d e) {P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin e) (Fin e) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ born ψ P Q := by
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma effect_psd {A : Type} [Fintype A] (P : Measurement A d) (a : A) :
    (effect P a).PosSemidef := by
  have h : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ (P.mats a).val := P.nonneg a
  exact Matrix.nonneg_iff_posSemidef.mp h

lemma effect_sum_bool (P : Measurement Bool d) : effect P true + effect P false = 1 := by
  have h := congrArg Subtype.val P.normalized
  simp only [Fintype.sum_bool] at h
  simpa [effect] using h

/-! ### Observables and their contraction property -/

lemma obs_herm (P : Measurement Bool d) : (observable P).IsHermitian := by
  unfold observable
  exact (effect_psd P false).isHermitian.sub (effect_psd P true).isHermitian

/-! ### Vector form -/

/-- `⟨A, B⟩_ψ = Re ⟨(A ⊗ 1)ψ, (1 ⊗ B)ψ⟩` for Hermitian `A`. -/
lemma born_eq_inner (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ)
    (hA : A.IsHermitian) :
    born ψ A B = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma born_sq_left_eq (ψ : State d e) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    born ψ (A * A) 1 = (star ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hA.eq, ← mul_kronecker_mul, Matrix.mul_one]

lemma born_sq_right_eq (ψ : State d e) (B : Matrix (Fin e) (Fin e) ℂ) (hB : B.IsHermitian) :
    born ψ 1 (B * B) = (star (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec) ⬝ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ψ.vec)).re := by
  rw [born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, hB.eq, ← mul_kronecker_mul, Matrix.mul_one]

/-- The sign pattern of the cube games: `+1` on the diagonal, `−1` off it. -/
def sgn (x y : Fin 4) : ℝ := if x = y then 1 else -1

/-! ### Value identities -/

lemma xor_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide ((a ^^ b) = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ (observable P) (observable Q) := by
  have h1 := born_one_one ψ
  rw [← effect_sum_bool P, ← effect_sum_bool Q, born_add_left, born_add_right,
    born_add_right] at h1
  have h2 : born ψ (observable P) (observable Q) =
      born ψ (effect P false) (effect Q false) - born ψ (effect P false) (effect Q true) -
        (born ψ (effect P true) (effect Q false) - born ψ (effect P true) (effect Q true)) := by
    simp only [observable, born_sub_left, born_sub_right]; ring
  rw [h2]
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma tilt_term (ψ : State d e) (P : Measurement Bool d) (Q : Measurement Bool e) (f : Bool) :
    ∑ a, ∑ b, (if decide (b = f) = true then (1 : ℝ) else 0) *
        born ψ (effect P a) (effect Q b) =
      1 / 2 + (if f then -1 else 1) / 2 * born ψ 1 (observable Q) := by
  have hP : ∀ Q' : Matrix (Fin e) (Fin e) ℂ,
      born ψ (effect P true) Q' + born ψ (effect P false) Q' = born ψ 1 Q' := by
    intro Q'; rw [← born_add_left, effect_sum_bool]
  have h1 := born_one_one ψ
  rw [← effect_sum_bool Q, born_add_right] at h1
  have h2 : born ψ 1 (observable Q) =
      born ψ 1 (effect Q false) - born ψ 1 (effect Q true) := by
    simp only [observable, born_sub_right]
  rw [h2]
  have e1 := hP (effect Q true)
  have e2 := hP (effect Q false)
  cases f <;> simp [Fintype.sum_bool] <;> linarith

lemma sgn_eq (x y : Fin 4) : (if decide (x ≠ y) then (-1 : ℝ) else 1) = sgn x y := by
  by_cases h : x = y <;> simp [sgn, h]

/-- Alice's effective observables in the tilted cube game (`1` at the ignored question). -/
noncomputable def tiltObs (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) (x : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  if x = 0 then 1 else observable (S.alice x)

lemma tilted_value (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e) :
    strategyValue tiltedCube.game S = 1 / 2 + (1 / 32) *
      ∑ x, ∑ y, sgn x y * born S.state (tiltObs S x) (observable (S.bob y)) := by
  have hμ : ∀ x y, tiltedCube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, tiltedCube.game.D x y a b =
      decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) := fun _ _ _ _ => rfl
  unfold strategyValue
  simp only [hμ, hD, mul_assoc, ← Finset.mul_sum]
  have hterm : ∀ x y, ∑ a, ∑ b,
      (if decide ((if x = 0 then b else (a ^^ b)) = decide (x ≠ y)) = true then (1 : ℝ) else 0) *
        born S.state (effect (S.alice x) a) (effect (S.bob y) b) =
      1 / 2 + sgn x y / 2 * born S.state (tiltObs S x) (observable (S.bob y)) := by
    intro x y
    by_cases hx : x = 0
    · simp only [hx, if_true, tiltObs]
      rw [tilt_term, sgn_eq]
    · simp only [hx, if_false, tiltObs]
      rw [xor_term, sgn_eq]
  simp only [hterm, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  rw [mul_add]
  congr 1
  · norm_num
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring



/-! ### Linear algebra helpers -/

lemma born_smul_left (ψ : State d e) (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) : born ψ ((c : ℂ) • A) B = c * born ψ A B := by
  simp only [born, Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

lemma born_sum_left (ψ : State d e) {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin e) (Fin e) ℂ) :
    born ψ (∑ i ∈ s, A i) Q = ∑ i ∈ s, born ψ (A i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [born_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, born_add_left, Finset.sum_insert ha, ih]

/-- `(X ⊗ 1)ψ`. -/
noncomputable def Lv (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin e → ℂ :=
  (X ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ ψ.vec

/-- `(1 ⊗ Y)ψ`. -/
noncomputable def Rv (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) : Fin d × Fin e → ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Y) *ᵥ ψ.vec

/-- Real inner product. -/
noncomputable def ip (u v : Fin d × Fin e → ℂ) : ℝ := (star u ⬝ᵥ v).re

lemma ip_comm (u v : Fin d × Fin e → ℂ) : ip u v = ip v u := by
  simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma ip_add_left (u v w : Fin d × Fin e → ℂ) : ip (u + v) w = ip u w + ip v w := by
  simp [ip, star_add, add_dotProduct]

lemma ip_add_right (u v w : Fin d × Fin e → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp [ip, dotProduct_add]

lemma ip_sub_left (u v w : Fin d × Fin e → ℂ) : ip (u - v) w = ip u w - ip v w := by
  simp [ip, star_sub, sub_dotProduct]

lemma ip_sub_right (u v w : Fin d × Fin e → ℂ) : ip u (v - w) = ip u v - ip u w := by
  simp [ip, dotProduct_sub]

lemma ip_smul_left (c : ℝ) (u v : Fin d × Fin e → ℂ) : ip ((c : ℂ) • u) v = c * ip u v := by
  simp [ip, star_smul, smul_dotProduct, Complex.re_ofReal_mul]

lemma ip_smul_right (c : ℝ) (u v : Fin d × Fin e → ℂ) : ip u ((c : ℂ) • v) = c * ip u v := by
  simp [ip, dotProduct_smul, Complex.re_ofReal_mul]

lemma ip_self_nonneg (u : Fin d × Fin e → ℂ) : 0 ≤ ip u u := by
  simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]

lemma ip_self_eq_zero (u : Fin d × Fin e → ℂ) (h : ip u u = 0) : u = 0 := by
  have h' : star u ⬝ᵥ u = 0 := by
    have hre : (star u ⬝ᵥ u).re = 0 := h
    have him : (star u ⬝ᵥ u).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      refine Finset.sum_eq_zero fun i _ => ?_
      ring
    exact Complex.ext hre him
  exact dotProduct_star_self_eq_zero.mp h'

/-- Norms of `(X ⊗ 1)ψ`. -/
lemma ip_Lv (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) :
    ip (Lv ψ X) (Lv ψ X) = born ψ (Xᴴ * X) 1 := by
  rw [ip, Lv, born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

lemma Lv_add (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X + Y) = Lv ψ X + Lv ψ Y := by
  simp [Lv, Matrix.add_kronecker, Matrix.add_mulVec]

lemma Lv_sub (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X - Y) = Lv ψ X - Lv ψ Y := by
  have h := Lv_add ψ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma Lv_smul (ψ : State d e) (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (c • X) = c • Lv ψ X := by
  simp [Lv, Matrix.smul_kronecker, Matrix.smul_mulVec]

lemma Lv_one (ψ : State d e) : Lv ψ 1 = ψ.vec := by
  simp [Lv, Matrix.one_kronecker_one]

lemma Rv_one (ψ : State d e) : Rv ψ 1 = ψ.vec := by
  simp [Rv, Matrix.one_kronecker_one]

lemma Rv_add (ψ : State d e) (X Y : Matrix (Fin e) (Fin e) ℂ) :
    Rv ψ (X + Y) = Rv ψ X + Rv ψ Y := by
  simp [Rv, Matrix.kronecker_add, Matrix.add_mulVec]

lemma Rv_sub (ψ : State d e) (X Y : Matrix (Fin e) (Fin e) ℂ) :
    Rv ψ (X - Y) = Rv ψ X - Rv ψ Y := by
  have h := Rv_add ψ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma Lv_mul (ψ : State d e) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Lv ψ (X * Y) = (X ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *ᵥ Lv ψ Y := by
  rw [Lv, Lv, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]


lemma ip_Rv (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) :
    ip (Rv ψ Y) (Rv ψ Y) = born ψ 1 (Yᴴ * Y) := by
  rw [ip, Rv, born, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

lemma Lv_apply (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (k : Fin e) :
    Lv ψ X (i, k) = ∑ j, X i j * ψ.vec (j, k) := by
  simp only [Lv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma Rv_apply (ψ : State d e) (Y : Matrix (Fin e) (Fin e) ℂ) (i : Fin d) (k : Fin e) :
    Rv ψ Y (i, k) = ∑ l, Y k l * ψ.vec (i, l) := by
  simp only [Rv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]

/-! ### The optimal strategy -/

section main

variable (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)

/-- Bob's observables. -/
noncomputable def Bo (y : Fin 4) : Matrix (Fin e) (Fin e) ℂ := observable (S.bob y)

/-- `T_y = Σ_x s_{xy} A_x`. -/
noncomputable def Tm (y : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ x, ((sgn x y : ℝ) : ℂ) • tiltObs S x

lemma tilt_herm (x : Fin 4) : (tiltObs S x).IsHermitian := by
  unfold tiltObs; split_ifs
  · exact isHermitian_one
  · exact obs_herm _

lemma Tm_herm (y : Fin 4) : (Tm S y).IsHermitian := by
  unfold Tm Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, (tilt_herm S x).eq, Complex.star_def, Complex.conj_ofReal]

lemma tilt_sq (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (x : Fin 4) : tiltObs S x * tiltObs S x = 1 := by
  unfold tiltObs; split_ifs
  · exact Matrix.one_mul 1
  · have h := hA x
    rwa [show star (observable (S.alice x)) = observable (S.alice x) from (obs_herm _).eq] at h

lemma bob_sq (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Bo S y * Bo S y = 1 := by
  have h := hB y
  rwa [show star (observable (S.bob y)) = observable (S.bob y) from (obs_herm _).eq] at h

lemma value_T : strategyValue tiltedCube.game S =
    1 / 2 + (1 / 32) * ∑ y, born S.state (Tm S y) (Bo S y) := by
  rw [tilted_value]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Tm, born_sum_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [born_smul_left, Bo]

lemma sgn_orth (x x' : Fin 4) :
    ∑ y, sgn x y * sgn x' y = if x = x' then 4 else 0 := by
  fin_cases x <;> fin_cases x' <;> simp [sgn, Fin.sum_univ_four] <;> norm_num

lemma sum_Tsq (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1) :
    ∑ y, Tm S y * Tm S y = ((16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : ∀ y, Tm S y * Tm S y = ∑ x, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) •
      (tiltObs S x * tiltObs S x') := by
    intro y
    rw [Tm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [smul_mul_smul_comm, Complex.ofReal_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x, ∑ y, ∑ x', ((sgn x y * sgn x' y : ℝ) : ℂ) • (tiltObs S x * tiltObs S x') =
      ((4 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, sgn_orth]
    rw [Finset.sum_eq_single x]
    · simp [tilt_sq S hA x]
    · intro x' _ hx'; simp [Ne.symm hx']
    · simp
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

lemma sum_norm_tau (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1) :
    ∑ y, ip (Lv S.state (Tm S y)) (Lv S.state (Tm S y)) = 16 := by
  simp only [ip_Lv, (Tm_herm S _).eq]
  rw [← born_sum_left, sum_Tsq S hA, born_smul_left, born_one_one, mul_one]

lemma norm_beta (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    ip (Rv S.state (Bo S y)) (Rv S.state (Bo S y)) = 1 := by
  rw [ip_Rv, show (Bo S y)ᴴ = Bo S y from (obs_herm (S.bob y)).eq, bob_sq S hB, born_one_one]

lemma cross (y : Fin 4) :
    ip (Rv S.state (Bo S y)) (Lv S.state (Tm S y)) = born S.state (Tm S y) (Bo S y) := by
  rw [born_eq_inner _ _ _ (Tm_herm S y), ip_comm]
  rfl

/-- Equality in the sum-of-squares bound: `(T_y ⊗ 1)ψ = 2(1 ⊗ B_y)ψ`. -/
lemma tau_eq (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Lv S.state (Tm S y) = ((2 : ℝ) : ℂ) • Rv S.state (Bo S y) := by
  have hv := value_T S
  rw [hoptimal, quantum_cubes.1] at hv
  have hsum : ∑ y, born S.state (Tm S y) (Bo S y) = 8 := by linarith
  have hexp : ∀ y, ip (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y))
      (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y)) =
      4 * ip (Rv S.state (Bo S y)) (Rv S.state (Bo S y)) -
        4 * born S.state (Tm S y) (Bo S y) +
        ip (Lv S.state (Tm S y)) (Lv S.state (Tm S y)) := by
    intro y
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_left, ip_smul_right,
      ip_smul_right, ip_comm (Lv S.state (Tm S y)) (Rv S.state (Bo S y)), cross]
    ring
  have htot : ∑ y, ip (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y))
      (((2 : ℝ) : ℂ) • Rv S.state (Bo S y) - Lv S.state (Tm S y)) = 0 := by
    simp only [hexp, norm_beta S hB, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_norm_tau S hA, hsum]
    simp
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ip_self_nonneg _).1 htot y
    (Finset.mem_univ y)
  have := ip_self_eq_zero _ hz
  rw [sub_eq_zero] at this
  exact this.symm

/-- `T_y² ψ = 4ψ`. -/
lemma Tsq_psi (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (y : Fin 4) :
    Lv S.state (Tm S y * Tm S y) = ((4 : ℝ) : ℂ) • S.state.vec := by
  have ht := tau_eq S hoptimal hA hB y
  have hcomm : (Tm S y ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) *
        (Tm S y ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [Lv_mul, ht, mulVec_smul, Rv, mulVec_mulVec, hcomm, ← mulVec_mulVec]
  change ((2 : ℝ) : ℂ) • (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Bo S y) *ᵥ Lv S.state (Tm S y)) = _
  rw [ht, mulVec_smul, Rv, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, bob_sq S hB,
    Matrix.one_kronecker_one, Matrix.one_mulVec, smul_smul]
  norm_num

lemma Tm0 : Tm S 0 = 1 - observable (S.alice 1) - observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm1 : Tm S 1 = -1 + observable (S.alice 1) - observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm2 : Tm S 2 = -1 - observable (S.alice 1) + observable (S.alice 2) -
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma Tm3 : Tm S 3 = -1 - observable (S.alice 1) - observable (S.alice 2) +
    observable (S.alice 3) := by
  simp [Tm, Fin.sum_univ_four, sgn, tiltObs]
  abel

lemma parallelogram (u w z : Fin d × Fin e → ℂ) (hu : ip u u = 1) (hw : ip w w = 1)
    (hz : ip z z = 1) (h : u + w = ((2 : ℝ) : ℂ) • z) : u = z ∧ w = z := by
  have h1 : ip (u + w) (u + w) = 4 := by
    rw [h, ip_smul_left, ip_smul_right, hz]; norm_num
  rw [ip_add_left, ip_add_right, ip_add_right, hu, hw, ip_comm w u] at h1
  have h2 : ip (u - w) (u - w) = 0 := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, hu, hw, ip_comm w u]; linarith
  have huw := ip_self_eq_zero _ h2
  rw [sub_eq_zero] at huw
  subst huw
  have h3 : ((2 : ℝ) : ℂ) • u = ((2 : ℝ) : ℂ) • z := by
    rw [← h]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  have h4 : u = z := by
    have := congrArg (fun v => ((1 / 2 : ℝ) : ℂ) • v) h3
    simp only [smul_smul, ← Complex.ofReal_mul] at this
    norm_num at this
    exact this
  exact ⟨h4, h4⟩

end main

lemma pair_alg {n : Type} [Fintype n] [DecidableEq n] (a b c : Matrix n n ℂ) (ha : a * a = 1)
    (hb : b * b = 1) (hc : c * c = 1) :
    (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) - (a + a) - (a + a) + (b * c + c * b) +
        (b * c + c * b) := by
  have key : (1 - a - b - c) * (1 - a - b - c) + (-1 + a - b - c) * (-1 + a - b - c) =
      (1 + a * a + b * b + c * c) + (1 + a * a + b * b + c * c) - (a + a) - (a + a) +
        (b * c + c * b) + (b * c + c * b) := by noncomm_ring
  rw [key, ha, hb, hc]

lemma pair_vec (ψ : State d e) (a b c : Matrix (Fin d) (Fin d) ℂ) (ha : a * a = 1)
    (hb : b * b = 1) (hc : c * c = 1)
    (h0 : Lv ψ ((1 - a - b - c) * (1 - a - b - c)) = ((4 : ℝ) : ℂ) • ψ.vec)
    (h1 : Lv ψ ((-1 + a - b - c) * (-1 + a - b - c)) = ((4 : ℝ) : ℂ) • ψ.vec) :
    Lv ψ (b * c) + Lv ψ (c * b) = ((2 : ℝ) : ℂ) • Lv ψ a := by
  have hsum := congrArg (Lv ψ) (pair_alg a b c ha hb hc)
  simp only [Lv_add, Lv_sub, Lv_one, h0, h1] at hsum
  funext p
  have := congrFun hsum p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  push_cast at this ⊢
  linear_combination (-1 / 2 : ℂ) * this

lemma norm_prod (ψ : State d e) (a b : Matrix (Fin d) (Fin d) ℂ) (ha : a.IsHermitian)
    (hb : b.IsHermitian) (hb2 : b * b = 1) (ha2 : a * a = 1) :
    ip (Lv ψ (a * b)) (Lv ψ (a * b)) = 1 := by
  rw [ip_Lv, conjTranspose_mul, ha.eq, hb.eq]
  rw [show b * a * (a * b) = b * (a * a) * b by simp only [Matrix.mul_assoc], ha2,
    Matrix.mul_one, hb2, born_one_one]

lemma norm_one' (ψ : State d e) (a : Matrix (Fin d) (Fin d) ℂ) (ha : a.IsHermitian)
    (ha2 : a * a = 1) : ip (Lv ψ a) (Lv ψ a) = 1 := by
  rw [ip_Lv, ha.eq, ha2, born_one_one]


lemma Lv_neg (ψ : State d e) (X : Matrix (Fin d) (Fin d) ℂ) : Lv ψ (-X) = -Lv ψ X := by
  rw [show -X = (-1 : ℂ) • X by simp, Lv_smul]
  simp

/-! ### Alice's reduced support -/

/-- The coefficient matrix `Ψ_{ik} = ψ(i,k)`. -/
def Psi (ψ : State d e) : Matrix (Fin d) (Fin e) ℂ := Matrix.of fun i k => ψ.vec (i, k)

lemma aliceDensity_eq (ψ : State d e) : aliceDensity ψ = Psi ψ * (Psi ψ)ᴴ := by
  ext i j
  simp [aliceDensity, Psi, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Vectors of the support are `Ψ`-images, and `X v` only depends on `(X ⊗ 1)ψ`. -/
lemma supp_repr (ψ : State d e) (v : Fin d → ℂ) (hv : v ∈ aliceSupport ψ) :
    ∃ w : Fin e → ℂ, ∀ X : Matrix (Fin d) (Fin d) ℂ,
      X *ᵥ v = fun i => ∑ k, Lv ψ X (i, k) * w k := by
  obtain ⟨x, rfl⟩ := hv
  refine ⟨(Psi ψ)ᴴ *ᵥ x, fun X => ?_⟩
  rw [Matrix.toLin'_apply, aliceDensity_eq, mulVec_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec]
  funext i
  simp only [Matrix.mulVec, dotProduct, Lv_apply, Matrix.mul_apply, Psi, Matrix.of_apply]

lemma range_le (ψ : State d e) :
    LinearMap.range (Matrix.toLin' (Psi ψ)) ≤ aliceSupport ψ := by
  have hle : aliceSupport ψ ≤ LinearMap.range (Matrix.toLin' (Psi ψ)) := by
    unfold aliceSupport
    rw [aliceDensity_eq, Matrix.toLin'_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrank : Module.finrank ℂ (aliceSupport ψ) =
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' (Psi ψ))) := by
    have h1 := Matrix.rank_self_mul_conjTranspose (Psi ψ)
    unfold Matrix.rank at h1
    unfold aliceSupport
    rw [aliceDensity_eq, Matrix.toLin'_apply', Matrix.toLin'_apply']
    exact h1
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank).symm.le


/-- `A_y ψ = (1 ⊗ (1 + B_y − B_0))ψ` for `y = 1, 2, 3`. -/
lemma Lv_A (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)
    (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) (i : Fin 3) :
    Lv S.state (observable (S.alice i.succ)) =
      Rv S.state (1 + Bo S i.succ - Bo S 0) := by
  have h0 := tau_eq S hoptimal hA hB 0
  rw [Tm0] at h0
  simp only [Lv_sub, Lv_one] at h0
  rw [Rv_sub, Rv_add, Rv_one]
  fin_cases i
  · have h1 := tau_eq S hoptimal hA hB 1
    rw [Tm1] at h1
    simp only [Lv_sub, Lv_add, Lv_neg, Lv_one] at h1
    funext p
    have e0 := congrFun h0 p
    have e1 := congrFun h1 p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 ⊢
    push_cast at e0 e1 ⊢
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e0
  · have h1 := tau_eq S hoptimal hA hB 2
    rw [Tm2] at h1
    simp only [Lv_sub, Lv_add, Lv_neg, Lv_one] at h1
    funext p
    have e0 := congrFun h0 p
    have e1 := congrFun h1 p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 ⊢
    push_cast at e0 e1 ⊢
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e0
  · have h1 := tau_eq S hoptimal hA hB 3
    rw [Tm3] at h1
    simp only [Lv_sub, Lv_add, Lv_neg, Lv_one] at h1
    funext p
    have e0 := congrFun h0 p
    have e1 := congrFun h1 p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 ⊢
    push_cast at e0 e1 ⊢
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e0


end OSaux

open XORFullTilt.Hardness XORFullTilt.Hardness.Supplement

open OSaux in
/-- Lemma 3.7: all three clauses hold on Alice's actual reduced support. -/
theorem solution {d e : ℕ} (S : QuantumStrategy (Fin 4) (Fin 4) Bool Bool d e)
    (hoptimal : strategyValue tiltedCube.game S = quantumValue tiltedCube.game)
    (hA : ∀ x, star (observable (S.alice x)) * observable (S.alice x) = 1)
    (hB : ∀ y, star (observable (S.bob y)) * observable (S.bob y) = 1) :
    (∀ i : Fin 3, ∀ v ∈ aliceSupport S.state,
      observable (S.alice i.succ) *ᵥ v ∈ aliceSupport S.state) ∧
    (∀ i j : Fin 3, ∀ v ∈ aliceSupport S.state,
      (observable (S.alice i.succ) * observable (S.alice j.succ)) *ᵥ v =
        (observable (S.alice j.succ) * observable (S.alice i.succ)) *ᵥ v) ∧
    (∀ v ∈ aliceSupport S.state,
      (observable (S.alice 1) * observable (S.alice 2) * observable (S.alice 3)) *ᵥ v = v) := by
  have hAh : ∀ x, (observable (S.alice x)).IsHermitian := fun x => obs_herm _
  have hA2 : ∀ x, observable (S.alice x) * observable (S.alice x) = 1 := by
    intro x
    have h := hA x
    rwa [show star (observable (S.alice x)) = observable (S.alice x) from (hAh x).eq] at h
  have hT := Tsq_psi S hoptimal hA hB
  set A1 := observable (S.alice 1) with hdef1
  set A2 := observable (S.alice 2) with hdef2
  set A3 := observable (S.alice 3) with hdef3
  -- the three anticommutator relations
  have p23 : Lv S.state (A2 * A3) + Lv S.state (A3 * A2) = ((2 : ℝ) : ℂ) • Lv S.state A1 :=
    pair_vec S.state A1 A2 A3 (hA2 1) (hA2 2) (hA2 3) (by rw [← Tm0]; exact hT 0)
      (by rw [← Tm1]; exact hT 1)
  have p13 : Lv S.state (A1 * A3) + Lv S.state (A3 * A1) = ((2 : ℝ) : ℂ) • Lv S.state A2 :=
    pair_vec S.state A2 A1 A3 (hA2 2) (hA2 1) (hA2 3)
      (by rw [show 1 - A2 - A1 - A3 = Tm S 0 by rw [Tm0]; abel]; exact hT 0)
      (by rw [show -1 + A2 - A1 - A3 = Tm S 2 by rw [Tm2]; abel]; exact hT 2)
  have p12 : Lv S.state (A1 * A2) + Lv S.state (A2 * A1) = ((2 : ℝ) : ℂ) • Lv S.state A3 :=
    pair_vec S.state A3 A1 A2 (hA2 3) (hA2 1) (hA2 2)
      (by rw [show 1 - A3 - A1 - A2 = Tm S 0 by rw [Tm0]; abel]; exact hT 0)
      (by rw [show -1 + A3 - A1 - A2 = Tm S 3 by rw [Tm3]; abel]; exact hT 3)
  obtain ⟨e23, e32⟩ := parallelogram _ _ _ (norm_prod S.state A2 A3 (hAh 2) (hAh 3) (hA2 3) (hA2 2))
    (norm_prod S.state A3 A2 (hAh 3) (hAh 2) (hA2 2) (hA2 3)) (norm_one' S.state A1 (hAh 1) (hA2 1)) p23
  obtain ⟨e13, e31⟩ := parallelogram _ _ _ (norm_prod S.state A1 A3 (hAh 1) (hAh 3) (hA2 3) (hA2 1))
    (norm_prod S.state A3 A1 (hAh 3) (hAh 1) (hA2 1) (hA2 3)) (norm_one' S.state A2 (hAh 2) (hA2 2)) p13
  obtain ⟨e12, e21⟩ := parallelogram _ _ _ (norm_prod S.state A1 A2 (hAh 1) (hAh 2) (hA2 2) (hA2 1))
    (norm_prod S.state A2 A1 (hAh 2) (hAh 1) (hA2 1) (hA2 2)) (norm_one' S.state A3 (hAh 3) (hA2 3)) p12
  refine ⟨?_, ?_, ?_⟩
  · -- the support is invariant
    intro i v hv
    obtain ⟨w, hw⟩ := supp_repr S.state v hv
    rw [hw, Lv_A S hoptimal hA hB i]
    apply range_le
    refine ⟨fun l => ∑ k, (1 + Bo S i.succ - Bo S 0) k l * w k, ?_⟩
    funext a
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Psi, Matrix.of_apply, Rv_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · -- commutation on the support
    have hLij : ∀ x y : Fin 4, (x = 1 ∨ x = 2 ∨ x = 3) → (y = 1 ∨ y = 2 ∨ y = 3) →
        Lv S.state (observable (S.alice x) * observable (S.alice y)) =
          Lv S.state (observable (S.alice y) * observable (S.alice x)) := by
      rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
        simp only [← hdef1, ← hdef2, ← hdef3] <;>
        first
        | rfl
        | (rw [e12, e21])
        | (rw [e21, e12])
        | (rw [e13, e31])
        | (rw [e31, e13])
        | (rw [e23, e32])
        | (rw [e32, e23])
    intro i j v hv
    obtain ⟨w, hw⟩ := supp_repr S.state v hv
    rw [hw, hw, hLij i.succ j.succ (by fin_cases i <;> decide) (by fin_cases j <;> decide)]
  · -- the parity relation on the support
    intro v hv
    obtain ⟨w, hw⟩ := supp_repr S.state v hv
    have hL : Lv S.state (A1 * A2 * A3) = Lv S.state 1 := by
      rw [Matrix.mul_assoc, Lv_mul, e23, ← Lv_mul, hA2 1]
    have h1 := hw 1
    rw [Matrix.one_mulVec] at h1
    rw [hw, hL, ← h1]
