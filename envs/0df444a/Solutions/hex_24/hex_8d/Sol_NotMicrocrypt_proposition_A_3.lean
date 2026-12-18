-- Prove2me | solution 1 for NotMicrocrypt.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:17:14.509783+00:00
-- url     : https://prove2.me/submissions/ff3ba3cd-6f01-47f9-91cf-e62449540f4f

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior
import Theorems.hex_d7.hex_42.Thm_NotMicrocrypt_lemma_A_2
import Theorems.hex_65.hex_09.Thm_NotMicrocrypt_lemma_3_5
import Theorems.hex_f8.hex_36.Thm_NotMicrocrypt_lemma_3_6
import Theorems.hex_ec.hex_cd.Thm_NotMicrocrypt_lemma_5_8

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

namespace A3Aux

variable {X : Type} [Fintype X] [DecidableEq X]

/-- the phase `σ e^{iα}` of the outcome `o = (α, σ, x, y)` -/
noncomputable def cph (o : Bool × Bool × X × X) : ℂ :=
  (sigmaOf o.2.1 : ℂ) * Complex.exp ((alphaOf o.1 : ℂ) * Complex.I)

/-- the effective measurement vectors on `X × X` -/
noncomputable def F (o : Bool × Bool × X × X) (i : X × X) : ℂ :=
  (1 / (2 * (Real.sqrt 2 : ℂ))) * ((if i = (o.2.2.1, o.2.2.2) then 1 else 0) +
    cph o * (if i = (o.2.2.2, o.2.2.1) then 1 else 0))

theorem cswap_conj_mulVec (w : Bool × X × X → ℂ) :
    ((cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose *ᵥ w) =
      fun i => if i.1 then w (true, i.2.2, i.2.1) else w (false, i.2.1, i.2.2) := by
  ext ⟨c, x', y'⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cswap, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> simp [apply_ite (starRingEnd ℂ), ite_mul]
  · rw [Fintype.sum_eq_single x' (fun x hx => Finset.sum_eq_zero (fun x1 _ => by simp [hx]))]
    rw [Fintype.sum_eq_single y' (fun x1 hx1 => by simp [hx1])]
    simp
  · rw [Fintype.sum_eq_single y' (fun x hx => Finset.sum_eq_zero (fun x1 _ => by simp [hx]))]
    rw [Fintype.sum_eq_single x' (fun x1 hx1 => by simp [hx1])]
    simp


theorem sum4_perm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem swapInput_form (ρ : Matrix (X × X) (X × X) ℂ) (G : Bool × X × X → ℂ) :
    star G ⬝ᵥ (swapInput ρ *ᵥ G) =
      (1 / 2 : ℂ) * (star (fun i => G (true, i) + G (false, i)) ⬝ᵥ
        (ρ *ᵥ (fun i => G (true, i) + G (false, i)))) := by
  simp only [dotProduct, Matrix.mulVec, swapInput, Matrix.of_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (f := fun p : Bool × X × X => (1 / 2 : ℂ) * ρ _ (p.2.1, p.2.2) * G p),
    Finset.mul_sum, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_add, Prod.mk.eta]
  ring

theorem swapLaw_eq (ρ : Matrix (X × X) (X × X) ℂ) (o : Bool × Bool × X × X) :
    swapLaw ρ o = (star (F o) ⬝ᵥ (ρ *ᵥ F o)).re := by
  unfold swapLaw
  have h1 : star (swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2) ⬝ᵥ
      ((cswap * swapInput ρ * (cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose) *ᵥ
        swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2) =
      star ((cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose *ᵥ
          swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2) ⬝ᵥ
        (swapInput ρ *ᵥ ((cswap : Matrix (Bool × X × X) (Bool × X × X) ℂ).conjTranspose *ᵥ
          swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, swapInput_form, cswap_conj_mulVec]
  have hg : (fun i : X × X =>
      (fun i : Bool × X × X => if i.1 then swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2 (true, i.2.2, i.2.1)
        else swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2 (false, i.2.1, i.2.2)) (true, i) +
      (fun i : Bool × X × X => if i.1 then swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2 (true, i.2.2, i.2.1)
        else swapMeasVec o.1 o.2.1 o.2.2.1 o.2.2.2 (false, i.2.1, i.2.2)) (false, i)) =
      (2 : ℂ) • F o := by
    ext ⟨x', y'⟩
    obtain ⟨a, s, x, y⟩ := o
    simp only [swapMeasVec, F, cph, Pi.smul_apply, smul_eq_mul, if_true, Bool.false_eq_true,
      if_false, Prod.mk.injEq]
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact_mod_cast this.ne'
    have e1' : (y' = x ∧ x' = y) ↔ (x' = y ∧ y' = x) := and_comm
    rw [if_congr e1' rfl rfl]
    split_ifs <;> field_simp <;> ring
  rw [hg, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  have : (1 / 2 : ℂ) * (star (2 : ℂ) * (2 * (star (F o) ⬝ᵥ (ρ *ᵥ F o)))) =
      (2 : ℂ) * (star (F o) ⬝ᵥ (ρ *ᵥ F o)) := by
    rw [show star (2 : ℂ) = 2 by simp]
    ring
  rw [this, Complex.mul_re]
  simp


theorem star_ite01 (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem alg4 (κ e Ai Aj Bi Bj : ℂ) (hAj : star Aj = Aj) (hBj : star Bj = Bj) :
    (κ * (Ai + ((-1:ℝ):ℂ) * e * Bi)) * star (κ * (Aj + ((-1:ℝ):ℂ) * e * Bj)) +
      (κ * (Ai + ((1:ℝ):ℂ) * e * Bi)) * star (κ * (Aj + ((1:ℝ):ℂ) * e * Bj)) =
    2 * (κ * star κ) * (Ai * Aj + (e * star e) * (Bi * Bj)) := by
  have h1 : star ((-1:ℝ):ℂ) = ((-1:ℝ):ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have h2 : star ((1:ℝ):ℂ) = ((1:ℝ):ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', star_add, hAj, hBj, h1, h2]
  push_cast
  ring

theorem F_form (a s : Bool) (q i : X × X) :
    F (a, s, q) i = (1 / (2 * (Real.sqrt 2 : ℂ))) * ((if i = q then 1 else 0) +
      ((sigmaOf s : ℝ) : ℂ) * Complex.exp ((alphaOf a : ℂ) * Complex.I) *
        (if i = q.swap then 1 else 0)) := by
  simp only [F, cph, Prod.mk.eta, Prod.swap]

theorem F_step (a : Bool) (q : X × X) (i j : X × X) :
    ∑ s : Bool, F (a, s, q) i * star (F (a, s, q) j) =
      (1 / 4 : ℂ) * ((if i = q then 1 else 0) * (if j = q then 1 else 0) +
        (if i = q.swap then 1 else 0) * (if j = q.swap then 1 else 0)) := by
  have he : Complex.exp ((alphaOf a : ℂ) * Complex.I) *
      star (Complex.exp ((alphaOf a : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp
  have hκ : (1 / (2 * (Real.sqrt 2 : ℂ))) * star (1 / (2 * (Real.sqrt 2 : ℂ))) = 1 / 8 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2' : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h; rw [h, mul_zero] at h2; norm_num at h2
    have hs : star (1 / (2 * (Real.sqrt 2 : ℂ))) = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
      simp [Complex.star_def, Complex.conj_ofReal]
    rw [hs, div_mul_div_comm, one_mul, show (2 * (Real.sqrt 2 : ℂ)) * (2 * (Real.sqrt 2 : ℂ)) =
      4 * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, h2]
    norm_num
  rw [Fintype.sum_bool, F_form, F_form, F_form, F_form]
  have hst : (sigmaOf true : ℝ) = -1 := by simp [sigmaOf]
  have hsf : (sigmaOf false : ℝ) = 1 := by simp [sigmaOf]
  rw [hst, hsf, alg4 _ _ _ _ _ _ (star_ite01 _) (star_ite01 _), hκ, he]
  ring

theorem F_complete (i j : X × X) :
    ∑ o, F o i * star (F o j) = if i = j then 1 else 0 := by
  have hsplit : ∑ o : Bool × Bool × X × X, F o i * star (F o j) =
      ∑ a : Bool, ∑ s : Bool, ∑ q : X × X, F (a, s, q) i * star (F (a, s, q) j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have h1 : ∑ q : X × X, (if i = q then (1:ℂ) else 0) * (if j = q then 1 else 0) =
      if i = j then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [eq_comm]
  have h2 : ∑ q : X × X, (if i = q.swap then (1:ℂ) else 0) * (if j = q.swap then 1 else 0) =
      if i = j then 1 else 0 := by
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.prodComm X X) _ _ (fun q => rfl)
  have hswap : ∀ a : Bool, ∑ s : Bool, ∑ q : X × X, F (a, s, q) i * star (F (a, s, q) j) =
      (1 / 4 : ℂ) * (2 * (if i = j then 1 else 0)) := by
    intro a
    rw [Finset.sum_comm]
    simp only [F_step]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
    ring
  rw [hsplit]
  simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  split_ifs <;> ring

/-- `⟨F o, u⟩` -/
noncomputable def ip (o : Bool × Bool × X × X) (u : X × X → ℂ) : ℂ := ∑ i, star (F o i) * u i

theorem sum_ip (u v : X × X → ℂ) :
    ∑ o, star (ip o u) * ip o v = ∑ i, star (u i) * v i := by
  simp only [ip, star_sum, star_mul', star_star]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have : ∀ j, ∑ o, F o i * star (u i) * (star (F o j) * v j) =
      star (u i) * v j * ∑ o, F o i * star (F o j) := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  simp only [this, F_complete, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem swapLaw_proj (u : X × X → ℂ) (o : Bool × Bool × X × X) :
    swapLaw (proj u) o = ‖ip o u‖ ^ 2 := by
  rw [swapLaw_eq]
  have : star (F o) ⬝ᵥ (proj u *ᵥ F o) = ip o u * star (ip o u) := by
    simp only [ip, star_sum, star_mul', star_star]
    rw [Finset.sum_mul_sum]
    simp only [dotProduct, Matrix.mulVec, proj, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]


theorem swapLaw_proj_dist (u : X × X → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    IsDist (swapLaw (proj u)) := by
  refine ⟨fun o => by rw [swapLaw_proj]; positivity, ?_⟩
  simp only [swapLaw_proj]
  have h := sum_ip u u
  have e1 : ∀ o : Bool × Bool × X × X, star (ip o u) * ip o u = ((‖ip o u‖ ^ 2 : ℝ) : ℂ) := by
    intro o; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  have e2 : ∀ i : X × X, star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
    intro i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [e1, e2, ← Complex.ofReal_sum] at h
  rw [Complex.ofReal_injective h, hu]

theorem bhatt_ge (u v : X × X → ℂ) :
    ‖∑ i, star (u i) * v i‖ ≤ bhatt (swapLaw (proj u)) (swapLaw (proj v)) := by
  unfold bhatt
  simp only [swapLaw_proj]
  rw [← sum_ip]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_))
  rw [norm_mul, norm_star, ← mul_pow, Real.sqrt_sq (by positivity)]

/-- `H_o(j) = Σ_y conj(ψ y) F_o(y, j)` -/
noncomputable def H (ψ : X → ℂ) (o : Bool × Bool × X × X) (j : X) : ℂ :=
  ∑ y, star (ψ y) * F o (y, j)

theorem swapLaw_kron (ψ : X → ℂ) (ρ : Matrix X X ℂ) (o : Bool × Bool × X × X) :
    swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) ρ) o = (star (H ψ o) ⬝ᵥ (ρ *ᵥ H ψ o)).re := by
  rw [swapLaw_eq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, proj, Matrix.vecMulVec_apply,
    Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [sum4_perm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [H, star_sum, star_mul', star_star]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `|⟨g, H_o⟩|²` summed over the outcomes is `‖ψ‖² ‖g‖²`. -/
theorem sum_H (ψ : X → ℂ) (hψ : IsUnitVec ψ) (g : X → ℂ) :
    ∑ o, ‖∑ j, star (g j) * H ψ o j‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 := by
  have key : ∀ o, ∑ j, star (g j) * H ψ o j =
      star (ip o (fun p : X × X => ψ p.1 * g p.2)) := by
    intro o
    simp only [H, ip, star_sum, star_mul', star_star, Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [key, norm_star]
  have h := sum_ip (fun p : X × X => ψ p.1 * g p.2) (fun p : X × X => ψ p.1 * g p.2)
  have e1 : ∀ (z : ℂ), star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [e1, ← Complex.ofReal_sum] at h
  rw [Complex.ofReal_injective h, Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold IsUnitVec at hψ
  rw [hψ, one_mul]

theorem spectral_quad {n : Type} [Fintype n] [DecidableEq n] (Δ : Matrix n n ℂ)
    (hΔ : Δ.IsHermitian) (h : n → ℂ) :
    (star h ⬝ᵥ (Δ *ᵥ h)).re = ∑ k, hΔ.eigenvalues k *
      ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix n n ℂ) i k) * h i‖ ^ 2 := by
  have hs := hΔ.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  have e : star h ⬝ᵥ (Δ *ᵥ h) =
      star (star U *ᵥ h) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) *ᵥ (star U *ᵥ h)) := by
    conv_lhs => rw [hs]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [e]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (star U *ᵥ h) k = ∑ i, star (U i k) * h i := by
    simp [Matrix.mulVec, dotProduct, Matrix.star_apply]
  rw [this]
  set z := ∑ i, star (U i k) * h i
  have : star z * ((hΔ.eigenvalues k : ℂ) * z) = ((hΔ.eigenvalues k * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [RCLike.ofReal_eq_complex_ofReal] at *
  rw [this, Complex.ofReal_re]


theorem unitary_col {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ i, ‖U i k‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have e : ∀ i, star (U i k) * U i k = ((‖U i k‖ ^ 2 : ℝ) : ℂ) := by
    intro i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [e, ← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem kron_quad_sum (ψ : X → ℂ) (hψ : IsUnitVec ψ) (Δ : Matrix X X ℂ) (hΔ : Δ.IsHermitian) :
    ∀ o, (star (H ψ o) ⬝ᵥ (Δ *ᵥ H ψ o)).re = ∑ k, hΔ.eigenvalues k *
      ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix X X ℂ) i k) * H ψ o i‖ ^ 2 :=
  fun o => spectral_quad Δ hΔ (H ψ o)

theorem sum_col (ψ : X → ℂ) (hψ : IsUnitVec ψ) (Δ : Matrix X X ℂ) (hΔ : Δ.IsHermitian) (k : X) :
    ∑ o, ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix X X ℂ) i k) * H ψ o i‖ ^ 2 = 1 := by
  rw [sum_H ψ hψ (fun i => (hΔ.eigenvectorUnitary : Matrix X X ℂ) i k)]
  exact unitary_col _ (hΔ.eigenvectorUnitary).2 k

theorem kron_dist (ψ : X → ℂ) (hψ : IsUnitVec ψ) (ρ : Matrix X X ℂ) (hρ : IsDensity ρ) :
    IsDist (swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) ρ)) := by
  refine ⟨fun o => ?_, ?_⟩
  · rw [swapLaw_kron]
    have := hρ.1.dotProduct_mulVec_nonneg (H ψ o)
    exact (Complex.nonneg_iff.mp this).1
  · simp only [swapLaw_kron, kron_quad_sum ψ hψ ρ hρ.1.1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_col ψ hψ ρ hρ.1.1, mul_one]
    have h := hρ.1.1.trace_eq_sum_eigenvalues
    have h' := h.symm.trans hρ.2
    try simp only [RCLike.ofReal_eq_complex_ofReal] at h'
    exact_mod_cast h'

theorem kron_tv (ψ : X → ℂ) (hψ : IsUnitVec ψ) (ρ σ : Matrix X X ℂ) (hρ : IsDensity ρ)
    (hσ : IsDensity σ) :
    tv (swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) ρ))
      (swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) σ)) ≤ traceDist ρ σ := by
  have hΔ : (ρ - σ).IsHermitian := hρ.1.1.sub hσ.1.1
  unfold traceDist
  rw [dif_pos hΔ]
  unfold tv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have e : ∀ o, swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) ρ) o -
      swapLaw (Matrix.kroneckerMap (· * ·) (proj ψ) σ) o =
      ∑ k, hΔ.eigenvalues k *
        ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix X X ℂ) i k) * H ψ o i‖ ^ 2 := by
    intro o
    rw [swapLaw_kron, swapLaw_kron, ← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    exact spectral_quad (ρ - σ) hΔ (H ψ o)
  simp only [e]
  calc ∑ o, |∑ k, hΔ.eigenvalues k *
        ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix X X ℂ) i k) * H ψ o i‖ ^ 2|
      ≤ ∑ o, ∑ k, |hΔ.eigenvalues k| *
        ‖∑ i, star ((hΔ.eigenvectorUnitary : Matrix X X ℂ) i k) * H ψ o i‖ ^ 2 := by
        refine Finset.sum_le_sum fun o _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖_‖ ^ 2)]
    _ = ∑ k, |hΔ.eigenvalues k| := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, sum_col ψ hψ (ρ - σ) hΔ, mul_one]

theorem prodDist_nonneg (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (s : ℕ) (z : Fin s → X) :
    0 ≤ prodDist P s z := Finset.prod_nonneg fun i _ => hP _

theorem sum_prod_pi {Y : Type} [Fintype Y] (f : Y → ℝ) (s : ℕ) :
    ∑ z : Fin s → Y, ∏ i, f (z i) = (∑ y, f y) ^ s := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem prodDist_dist {Y : Type} [Fintype Y] (P : Y → ℝ) (hP : IsDist P) (s : ℕ) :
    IsDist (prodDist P s) :=
  ⟨fun z => Finset.prod_nonneg fun i _ => hP.1 _, by
    unfold prodDist; rw [sum_prod_pi, hP.2, one_pow]⟩

theorem bhatt_prod {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (s : ℕ) : bhatt (prodDist P s) (prodDist Q s) = bhatt P Q ^ s := by
  unfold bhatt prodDist
  rw [← sum_prod_pi]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (hP _) (hQ _))]

theorem tv_prod {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : IsDist P) (hQ : IsDist Q) :
    ∀ s : ℕ, tv (prodDist P s) (prodDist Q s) ≤ s * tv P Q := by
  intro s
  induction s with
  | zero =>
    unfold tv prodDist
    simp
  | succ n ih =>
    have hsplit : ∀ R : Y → ℝ, ∀ z : Fin (n + 1) → Y,
        prodDist R (n + 1) z = R (z 0) * prodDist R n (Fin.tail z) := by
      intro R z
      unfold prodDist
      rw [Fin.prod_univ_succ]
      rfl
    unfold tv at ih ⊢
    have e : ∑ z : Fin (n + 1) → Y, |prodDist P (n + 1) z - prodDist Q (n + 1) z| =
        ∑ p : Y × (Fin n → Y), |P p.1 * prodDist P n p.2 - Q p.1 * prodDist Q n p.2| := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Y)).symm _ _ (fun z => ?_)
      rw [hsplit, hsplit]
      rfl
    rw [e, Fintype.sum_prod_type]
    have hb : ∀ a (t : Fin n → Y), |P a * prodDist P n t - Q a * prodDist Q n t| ≤
        |P a - Q a| * prodDist P n t + Q a * |prodDist P n t - prodDist Q n t| := by
      intro a t
      have h1 : P a * prodDist P n t - Q a * prodDist Q n t =
          (P a - Q a) * prodDist P n t + Q a * (prodDist P n t - prodDist Q n t) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      have hpn : (0:ℝ) ≤ prodDist P n t := Finset.prod_nonneg fun i _ => hP.1 _
      rw [abs_mul, abs_mul, abs_of_nonneg hpn, abs_of_nonneg (hQ.1 a)]
    have hsP := (prodDist_dist P hP n).2
    calc (1 / 2 : ℝ) * ∑ a, ∑ t, |P a * prodDist P n t - Q a * prodDist Q n t|
        ≤ (1 / 2 : ℝ) * ∑ a, ∑ t, (|P a - Q a| * prodDist P n t +
            Q a * |prodDist P n t - prodDist Q n t|) := by
          gcongr with a _ t _
          exact hb a t
      _ = (1 / 2 : ℝ) * ∑ a, |P a - Q a| +
            ∑ a, Q a * ((1 / 2 : ℝ) * ∑ t, |prodDist P n t - prodDist Q n t|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsP, mul_one]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ (1 / 2 : ℝ) * ∑ a, |P a - Q a| + ∑ a, Q a * (n * ((1 / 2 : ℝ) * ∑ a, |P a - Q a|)) := by
          gcongr with a _
          exact hQ.1 a
      _ = ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ∑ a, |P a - Q a|) := by
          rw [← Finset.sum_mul, hQ.2]
          push_cast
          ring

theorem tv_test {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : IsDist P) (hQ : IsDist Q)
    (g : Y → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    ∑ y, (P y - Q y) * g y ≤ tv P Q := by
  unfold tv
  have hsum : ∑ y, (P y - Q y) = 0 := by rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
  have h1 : ∀ y, (P y - Q y) * g y ≤ max (P y - Q y) 0 := by
    intro y
    rcases le_total 0 (P y - Q y) with h | h
    · rw [max_eq_left h]; nlinarith [hg1 y]
    · rw [max_eq_right h]; nlinarith [hg0 y]
  have h2 : ∀ y, max (P y - Q y) 0 = (|P y - Q y| + (P y - Q y)) / 2 := by
    intro y
    rcases le_total 0 (P y - Q y) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  calc ∑ y, (P y - Q y) * g y ≤ ∑ y, max (P y - Q y) 0 := Finset.sum_le_sum fun y _ => h1 y
    _ = (∑ y, |P y - Q y| + ∑ y, (P y - Q y)) / 2 := by
        simp only [h2, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 / 2 * ∑ y, |P y - Q y| := by rw [hsum]; ring

theorem tv_eq_test {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hsum : ∑ y, P y = ∑ y, Q y) :
    tv P Q = ∑ y, (P y - Q y) * (if Q y < P y then 1 else 0) := by
  unfold tv
  have hs : ∑ y, (P y - Q y) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have h2 : ∀ y, (P y - Q y) * (if Q y < P y then 1 else 0) = (|P y - Q y| + (P y - Q y)) / 2 := by
    intro y
    split_ifs with h
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  simp only [h2, ← Finset.sum_div, Finset.sum_add_distrib, hs]
  ring

theorem tv_triangle {Y : Type} [Fintype Y] (P Q R : Y → ℝ) : tv P R ≤ tv P Q + tv Q R := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with y _
  exact abs_sub_le _ _ _


theorem kron_proj (u v : X → ℂ) :
    Matrix.kroneckerMap (· * ·) (proj u) (proj v) = proj (tensorVec u v) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.kroneckerMap_apply, proj, Matrix.vecMulVec_apply, tensorVec, Pi.star_apply,
    star_mul']
  ring

theorem qsample_basisDist (ψ : X → ℂ) : qsample (basisDist ψ) = posAmp ψ := by
  funext z
  simp only [qsample, basisDist, posAmp]
  rw [Real.sqrt_sq (norm_nonneg _)]

theorem posAmp_unit (ψ : X → ℂ) (hψ : IsUnitVec ψ) : IsUnitVec (posAmp ψ) := by
  unfold IsUnitVec at hψ ⊢
  simp only [posAmp, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact hψ

theorem tensor_unit (u v : X → ℂ) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    ∑ i : X × X, ‖tensorVec u v i‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [tensorVec, norm_mul, mul_pow, ← Finset.mul_sum]
  unfold IsUnitVec at hu hv
  rw [hv, ← Finset.sum_mul, hu, one_mul]

theorem proj_density (u : X → ℂ) (hu : IsUnitVec u) : IsDensity (proj u) := by
  refine ⟨?_, ?_⟩
  · unfold proj
    exact Matrix.posSemidef_vecMulVec_self_star u
  · unfold proj
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    have e : ∀ i, u i * star (u i) = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      intro i; rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    simp only [e, ← Complex.ofReal_sum]
    unfold IsUnitVec at hu
    rw [hu, Complex.ofReal_one]

theorem selfLaw_dist (ψ : X → ℂ) (hψ : IsUnitVec ψ) : IsDist (selfLaw ψ) := by
  unfold selfLaw R
  rw [qsample_basisDist]
  exact swapLaw_proj_dist _ (tensor_unit _ _ hψ (posAmp_unit ψ hψ))

theorem basisDist_dist (ψ : X → ℂ) (hψ : IsUnitVec ψ) : IsDist (basisDist ψ) :=
  ⟨fun z => by unfold basisDist; positivity, hψ⟩

theorem pka (ψk ψa : X → ℂ) (hk : IsUnitVec ψk) (ha : IsUnitVec ψa) (ρa : Matrix X X ℂ)
    (hρ : IsDensity ρa) (ζ γ : ℝ) (hζ : traceDist ρa (proj (posAmp ψa)) ≤ ζ) (hγ : 0 < γ)
    (hγ1 : γ < 1) (s2 : ℕ) (hH : hell (basisDist ψk) (basisDist ψa) ^ 2 ≤ γ) :
    tv (prodDist (swapLaw (Matrix.kroneckerMap (· * ·) (proj ψk) ρa)) s2)
      (prodDist (selfLaw ψk) s2) ≤ s2 * ζ + Real.sqrt (s2 * γ) := by
  set T := swapLaw (Matrix.kroneckerMap (· * ·) (proj ψk) ρa) with hT
  set U := swapLaw (Matrix.kroneckerMap (· * ·) (proj ψk) (proj (posAmp ψa))) with hU
  set S := selfLaw ψk with hS
  have hTd : IsDist T := kron_dist ψk hk ρa hρ
  have hUd : IsDist U := kron_dist ψk hk _ (proj_density _ (posAmp_unit ψa ha))
  have hSd : IsDist S := selfLaw_dist ψk hk
  have h1 : tv (prodDist T s2) (prodDist U s2) ≤ s2 * ζ := by
    refine (tv_prod T U hTd hUd s2).trans ?_
    have := kron_tv ψk hk ρa (proj (posAmp ψa)) hρ (proj_density _ (posAmp_unit ψa ha))
    have hs0 : (0 : ℝ) ≤ s2 := Nat.cast_nonneg s2
    exact mul_le_mul_of_nonneg_left (this.trans hζ) hs0
  have hU' : U = swapLaw (proj (tensorVec ψk (posAmp ψa))) := by rw [hU, kron_proj]
  have hS' : S = swapLaw (proj (tensorVec ψk (posAmp ψk))) := by
    rw [hS]; unfold selfLaw R; rw [qsample_basisDist]
  -- the Bhattacharyya coefficient of the basis distributions
  set b := bhatt (basisDist ψk) (basisDist ψa) with hb
  have hb35 := (NotMicrocrypt.lemma_3_5 (basisDist ψk) (basisDist ψa) (basisDist ψk)
    (basisDist_dist ψk hk) (basisDist_dist ψa ha) (basisDist_dist ψk hk)).2.2.1
  have hbge : 1 - γ / 2 ≤ b := by rw [hb]; linarith
  have hBUS : b ≤ bhatt U S := by
    rw [hU', hS']
    refine le_trans (le_of_eq ?_) (bhatt_ge _ _)
    rw [hb]
    unfold bhatt basisDist
    have e : ∑ i : X × X, star (tensorVec ψk (posAmp ψa) i) * tensorVec ψk (posAmp ψk) i =
        (((∑ x, ‖ψk x‖ ^ 2) * ∑ z, ‖ψa z‖ * ‖ψk z‖ : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      simp only [tensorVec, posAmp, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Complex.conj_mul' (ψk x)]
      ring
    rw [e]
    unfold IsUnitVec at hk
    rw [hk, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun z _ => by positivity)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_pow, Real.sqrt_sq (by positivity), mul_comm]
  have hpow : 1 - s2 * γ / 2 ≤ bhatt U S ^ s2 := by
    have h0 : 0 ≤ 1 - γ / 2 := by linarith
    have hb2 : (1 - γ / 2) ^ s2 ≤ bhatt U S ^ s2 :=
      pow_le_pow_left₀ h0 (hbge.trans hBUS) s2
    have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(γ / 2) by linarith) s2
    have : (1 + -(γ / 2)) ^ s2 = (1 - γ / 2) ^ s2 := by ring
    rw [this] at hber
    linarith
  have h2 : tv (prodDist U s2) (prodDist S s2) ≤ Real.sqrt (s2 * γ) := by
    have hd1 := prodDist_dist U hUd s2
    have hd2 := prodDist_dist S hSd s2
    refine (NotMicrocrypt.lemma_3_6 _ _ hd1 hd2).trans ?_
    have h35 := (NotMicrocrypt.lemma_3_5 _ _ _ hd1 hd2 hd1).2.2.1
    rw [bhatt_prod U S hUd.1 hSd.1] at h35
    have hh : hell (prodDist U s2) (prodDist S s2) =
        Real.sqrt (hell (prodDist U s2) (prodDist S s2) ^ 2) := by
      rw [Real.sqrt_sq]; unfold hell; exact Real.sqrt_nonneg _
    rw [hh, h35]
    apply Real.sqrt_le_sqrt
    linarith
  calc tv (prodDist T s2) (prodDist S s2)
      ≤ tv (prodDist T s2) (prodDist U s2) + tv (prodDist U s2) (prodDist S s2) := tv_triangle _ _ _
    _ ≤ s2 * ζ + Real.sqrt (s2 * γ) := add_le_add h1 h2


theorem tv_le_one {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : IsDist P) (hQ : IsDist Q) :
    tv P Q ≤ 1 := by
  unfold tv
  have : ∑ y, |P y - Q y| ≤ ∑ y, (P y + Q y) := Finset.sum_le_sum fun y _ => by
    rw [abs_le]; constructor <;> linarith [hP.1 y, hQ.1 y]
  rw [Finset.sum_add_distrib, hP.2, hQ.2] at this
  linarith

theorem sum_split {ι : Type} [Fintype ι] (A B α : ι → ι → ℝ) (cst : ℝ) :
    ∑ k, ∑ a, (A k a + α k a * (B k a + cst)) =
      ∑ k, ∑ a, A k a + (∑ k, ∑ a, α k a * B k a + cst * ∑ k, ∑ a, α k a) := by
  have h : ∀ k a, A k a + α k a * (B k a + cst) = A k a + α k a * B k a + cst * α k a :=
    fun k a => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end A3Aux

open A3Aux in
theorem solution {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
    (π : κ → ℝ) (hπ : IsDist π) (ψ : κ → X → ℂ) (hψ : ∀ k, IsUnitVec (ψ k))
    (s1 s2 : ℕ) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (ε γ ζ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hγ : 0 < γ ∧ γ < 1) (hζ : 0 < ζ ∧ ζ < 1)
    (Post1 : (Fin s1 → X) → κ → ℝ) (Post2 : (Fin s2 → Bool × Bool × X × X) → κ → ℝ)
    (hP1 : IsKernel Post1) (hP2 : IsKernel Post2) (τ1 τ2 : ℝ)
    (hτ1 : PostErrLE (jointBasis π ψ s1) Post1 τ1) (hτ2 : PostErrLE (jointSelf π ψ s2) Post2 τ2)
    (ρ : κ → Matrix X X ℂ) (hρ : ∀ a, IsDensity (ρ a) ∧ traceDist (ρ a) (proj (posAmp (ψ a))) ≤ ζ) :
    (∑ k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') *
        (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)
      ≤ (Fintype.card κ / 2 : ℝ) * Real.exp (-(s2 * ε / 8)) +
        (τ1 + τ2 + (Fintype.card κ / 2 : ℝ) * Real.exp (-(s1 * γ / 2)) +
          Real.sqrt (s2 * γ) + s2 * ζ)) ∧
    tv (fun k' => ∑ k, postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k')) π ≤
      τ1 + τ2 + (Fintype.card κ / 2 : ℝ) * Real.exp (-(s1 * γ / 2)) +
        Real.sqrt (s2 * γ) + s2 * ζ := by
  have hpk : ∀ k, IsDist (basisDist (ψ k)) := fun k => basisDist_dist (ψ k) (hψ k)
  have hSk : ∀ k, IsDist (selfLaw (ψ k)) := fun k => selfLaw_dist (ψ k) (hψ k)
  have hTk : ∀ k a, IsDist (swapLaw (Matrix.kroneckerMap (· * ·) (proj (ψ k)) (ρ a))) :=
    fun k a => kron_dist (ψ k) (hψ k) (ρ a) (hρ a).1
  have A1 := NotMicrocrypt.lemma_A_2 (Fintype.card κ) le_rfl π hπ (fun k => basisDist (ψ k)) hpk
    s1 hs1 Post1 hP1 τ1 hτ1
  have A2 := NotMicrocrypt.lemma_A_2 (Fintype.card κ) le_rfl π hπ (fun k => selfLaw (ψ k)) hSk
    s2 hs2 Post2 hP2 τ2 hτ2
  have hA1 := A1.1 γ hγ.1 (by linarith [hγ.2])
  have hA2 := A2.1 (ε / 4) (by linarith [hε.1]) (by linarith [hε.2])
  have hA2tv := A2.2
  beta_reduce at hA1 hA2 hA2tv
  -- notation
  let P : κ → κ → (Fin s2 → Bool × Bool × X × X) → ℝ := fun k a =>
    prodDist (swapLaw (Matrix.kroneckerMap (· * ·) (proj (ψ k)) (ρ a))) s2
  let Q : κ → (Fin s2 → Bool × Bool × X × X) → ℝ := fun k => prodDist (selfLaw (ψ k)) s2
  let α : κ → κ → ℝ := fun k a => ∑ x, π k * prodDist (basisDist (ψ k)) s1 x * Post1 x a
  have hα0 : ∀ k a, 0 ≤ α k a := fun k a => Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hπ.1 k) (prodDist_nonneg _ (hpk k).1 s1 x)) ((hP1 x).1 a)
  have hαsum : ∀ k, ∑ a, α k a = π k := by
    intro k
    simp only [α]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP1 _).2, mul_one]
    rw [(prodDist_dist _ (hpk k) s1).2, mul_one]
  have hJ : ∀ k k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') =
      ∑ a, α k a * ∑ z, P k a z * Post2 z k' := by
    intro k k'
    simp only [postLearnJoint, α, P, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  -- rearrangements against a test function
  have e1 : ∀ (f : κ → κ → ℝ) k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') * f k k' =
      ∑ a, α k a * ∑ z, P k a z * ∑ k', Post2 z k' * f k k' := by
    intro f k
    simp only [hJ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have e2 : ∀ (f : κ → κ → ℝ) k, ∑ k', (∑ z, π k * Q k z * Post2 z k') * f k k' =
      ∑ a, α k a * ∑ z, Q k z * ∑ k', Post2 z k' * f k k' := by
    intro f k
    rw [← Finset.sum_mul, hαsum k]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  -- the per-pair bound
  have hpair : ∀ k a, tv (P k a) (Q k) ≤
      (if hell (basisDist (ψ k)) (basisDist (ψ a)) ^ 2 > γ then 1 else 0) +
        (s2 * ζ + Real.sqrt (s2 * γ)) := by
    intro k a
    have hc : 0 ≤ s2 * ζ + Real.sqrt (s2 * γ) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hζ.1.le) (Real.sqrt_nonneg _)
    split_ifs with h
    · have := tv_le_one (P k a) (Q k) (prodDist_dist _ (hTk k a) s2) (prodDist_dist _ (hSk k) s2)
      linarith
    · rw [zero_add]
      exact pka (ψ k) (ψ a) (hψ k) (hψ a) (ρ a) (hρ a).1 ζ γ (hρ a).2 hγ.1 hγ.2 s2 (not_lt.mp h)
  have hbad : ∑ k, ∑ a, α k a *
      (if hell (basisDist (ψ k)) (basisDist (ψ a)) ^ 2 > γ then 1 else 0) =
      ∑ k, ∑ y : Fin s1 → X, ∑ k', π k * prodDist (basisDist (ψ k)) s1 y * Post1 y k' *
        (if hell (basisDist (ψ k)) (basisDist (ψ k')) ^ 2 > γ then 1 else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [α, Finset.sum_mul]
    rw [Finset.sum_comm]
  have htot : ∑ k, ∑ a, α k a = 1 := by simp only [hαsum, hπ.2]
  set Δ := τ1 + (Fintype.card κ / 2 : ℝ) * Real.exp (-(s1 * γ / 2)) +
    (s2 * ζ + Real.sqrt (s2 * γ)) with hΔ
  have KB : ∀ f : κ → κ → ℝ, (∀ k k', 0 ≤ f k k') → (∀ k k', f k k' ≤ 1) →
      ∑ k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') * f k k' ≤
        ∑ k, ∑ k', (∑ z, π k * Q k z * Post2 z k') * f k k' + Δ := by
    intro f hf0 hf1
    have hg0 : ∀ k z, 0 ≤ ∑ k', Post2 z k' * f k k' := fun k z =>
      Finset.sum_nonneg fun k' _ => mul_nonneg ((hP2 z).1 k') (hf0 k k')
    have hg1 : ∀ k z, ∑ k', Post2 z k' * f k k' ≤ 1 := fun k z => by
      calc ∑ k', Post2 z k' * f k k' ≤ ∑ k', Post2 z k' :=
            Finset.sum_le_sum fun k' _ => mul_le_of_le_one_right ((hP2 z).1 k') (hf1 k k')
        _ = 1 := (hP2 z).2
    simp only [e1, e2]
    have hdiff : ∀ k a, α k a * ∑ z, P k a z * ∑ k', Post2 z k' * f k k' ≤
        α k a * ∑ z, Q k z * ∑ k', Post2 z k' * f k k' +
          α k a * ((if hell (basisDist (ψ k)) (basisDist (ψ a)) ^ 2 > γ then 1 else 0) +
            (s2 * ζ + Real.sqrt (s2 * γ))) := by
      intro k a
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hα0 k a)
      have ht := tv_test (P k a) (Q k) (prodDist_dist _ (hTk k a) s2) (prodDist_dist _ (hSk k) s2)
        (fun z => ∑ k', Post2 z k' * f k k') (hg0 k) (hg1 k)
      simp only [sub_mul, Finset.sum_sub_distrib] at ht
      linarith [hpair k a]
    calc ∑ k, ∑ a, α k a * ∑ z, P k a z * ∑ k', Post2 z k' * f k k'
        ≤ ∑ k, ∑ a, (α k a * ∑ z, Q k z * ∑ k', Post2 z k' * f k k' +
            α k a * ((if hell (basisDist (ψ k)) (basisDist (ψ a)) ^ 2 > γ then 1 else 0) +
              (s2 * ζ + Real.sqrt (s2 * γ)))) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => hdiff k a
      _ = ∑ k, ∑ a, α k a * ∑ z, Q k z * ∑ k', Post2 z k' * f k k' +
          (∑ k, ∑ a, α k a *
              (if hell (basisDist (ψ k)) (basisDist (ψ a)) ^ 2 > γ then 1 else 0) +
            (s2 * ζ + Real.sqrt (s2 * γ)) * ∑ k, ∑ a, α k a) := sum_split _ _ _ _
      _ ≤ ∑ k, ∑ a, α k a * ∑ z, Q k z * ∑ k', Post2 z k' * f k k' + Δ := by
          rw [htot, mul_one, hbad, hΔ]
          linarith [hA1]
  -- first claim
  have hfail : ∀ k k', (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then (1 : ℝ) else 0) ≤
      (if hell (selfLaw (ψ k)) (selfLaw (ψ k')) ^ 2 > ε / 4 then 1 else 0) := by
    intro k k'
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso
      have h58 := NotMicrocrypt.lemma_5_8 (ψ k) (ψ k') (hψ k) (hψ k')
      have : hell (selfLaw (ψ k)) (selfLaw (ψ k')) ^ 2 > ε / 4 := by
        unfold selfLaw
        linarith
      exact h2 this
    · norm_num
    · exact le_refl _
  have hJs0 : ∀ k k', 0 ≤ ∑ z, π k * Q k z * Post2 z k' := fun k k' =>
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hπ.1 k)
      (Finset.prod_nonneg fun i _ => (hSk k).1 _)) ((hP2 z).1 k')
  have claim1 := KB (fun k k' => if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)
    (fun k k' => by split_ifs <;> norm_num) (fun k k' => by split_ifs <;> norm_num)
  have hstep : ∑ k, ∑ k', (∑ z, π k * Q k z * Post2 z k') *
      (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤
      ∑ k, ∑ y : Fin s2 → Bool × Bool × X × X, ∑ k', π k * prodDist (selfLaw (ψ k)) s2 y *
        Post2 y k' * (if hell (selfLaw (ψ k)) (selfLaw (ψ k')) ^ 2 > ε / 4 then 1 else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∑ k', (∑ z, π k * Q k z * Post2 z k') *
          (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0)
        ≤ ∑ k', (∑ z, π k * Q k z * Post2 z k') *
          (if hell (selfLaw (ψ k)) (selfLaw (ψ k')) ^ 2 > ε / 4 then 1 else 0) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hfail k k') (hJs0 k k')
      _ = _ := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
  have hexp : Real.exp (-(s2 * (ε / 4) / 2)) = Real.exp (-(s2 * ε / 8)) := by
    congr 1; ring
  rw [hexp] at hA2
  refine ⟨by linarith [claim1, hstep, hA2], ?_⟩
  -- second claim
  have hrow : ∀ k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') = π k := by
    intro k
    have h := e1 (fun _ _ => 1) k
    simp only [mul_one] at h
    rw [h]
    have hPs : ∀ a, ∑ z, P k a z = 1 := fun a => (prodDist_dist _ (hTk k a) s2).2
    simp only [(hP2 _).2, mul_one, hPs]
    exact hαsum k
  have hrow' : ∀ k, ∑ k', ∑ z, π k * Q k z * Post2 z k' = π k := by
    intro k
    have h := e2 (fun _ _ => 1) k
    simp only [mul_one] at h
    rw [h]
    have hQs : ∑ z, Q k z = 1 := (prodDist_dist _ (hSk k) s2).2
    simp only [(hP2 _).2, mul_one, hQs]
    exact hαsum k
  set m : κ → ℝ := fun k' => ∑ k, postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') with hm
  set ms : κ → ℝ := fun k' => ∑ k, ∑ y : Fin s2 → Bool × Bool × X × X,
    π k * prodDist (selfLaw (ψ k)) s2 y * Post2 y k' with hms
  have hmsum : ∑ k', m k' = ∑ k', ms k' := by
    simp only [hm, hms]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k' k => ∑ y : Fin s2 → Bool × Bool × X × X,
      π k * prodDist (selfLaw (ψ k)) s2 y * Post2 y k')]
    exact Finset.sum_congr rfl fun k _ => (hrow k).trans (hrow' k).symm
  have htv1 : tv m ms ≤ Δ := by
    rw [tv_eq_test m ms hmsum]
    have hK := KB (fun _ k' => if ms k' < m k' then 1 else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have e3 : ∑ k', (m k' - ms k') * (if ms k' < m k' then 1 else 0) =
        ∑ k, ∑ k', postLearnJoint π ψ s1 s2 Post1 ρ Post2 (k, k') *
            (if ms k' < m k' then 1 else 0) -
          ∑ k, ∑ k', (∑ z, π k * Q k z * Post2 z k') * (if ms k' < m k' then 1 else 0) := by
      simp only [sub_mul, Finset.sum_sub_distrib, hm, hms, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    rw [e3]
    linarith
  calc tv m π ≤ tv m ms + tv ms π := tv_triangle _ _ _
    _ ≤ Δ + τ2 := add_le_add htv1 hA2tv
    _ = _ := by rw [hΔ]; ring
