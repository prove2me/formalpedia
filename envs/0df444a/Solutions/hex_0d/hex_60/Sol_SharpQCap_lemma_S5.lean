-- Prove2me | solution 1 for SharpQCap.lemma_S5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:41.327193+00:00
-- url     : https://prove2.me/submissions/e9e78717-8c9b-4260-a62f-15d42fe56277

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

open Matrix
open scoped Kronecker ComplexOrder

namespace SharpQCap
namespace S5
open WildeQIT

/-- `⟨Φ|A σ A†|Φ⟩ = ⟨A†Φ|σ|A†Φ⟩` -/
lemma conj_dot {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (σ : Matrix n n ℂ)
    (Φ : m → ℂ) :
    star Φ ⬝ᵥ ((A * σ * Aᴴ) *ᵥ Φ) = star (Aᴴ *ᵥ Φ) ⬝ᵥ (σ *ᵥ (Aᴴ *ᵥ Φ)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Cauchy–Schwarz for the dot product -/
lemma cs {n : Type} [Fintype n] (v u : n → ℂ) :
    ‖∑ y, star (v y) * u y‖ ^ 2 ≤ (∑ y, ‖v y‖ ^ 2) * (∑ y, ‖u y‖ ^ 2) := by
  have h1 : ‖∑ y, star (v y) * u y‖ ≤ ∑ y, ‖v y‖ * ‖u y‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖v y‖) (fun y => ‖u y‖)
  have h0 : 0 ≤ ‖∑ y, star (v y) * u y‖ := norm_nonneg _
  calc ‖∑ y, star (v y) * u y‖ ^ 2 ≤ (∑ y, ‖v y‖ * ‖u y‖) ^ 2 := by
        exact pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

/-- for a density operator, `⟨u|σ|u⟩ ≤ ⟨u|u⟩` -/
lemma dens_le {n : Type} [Fintype n] (σ : Matrix n n ℂ) (hσ : IsDensityOperator σ) (u : n → ℂ) :
    (star u ⬝ᵥ (σ *ᵥ u)).re ≤ ∑ x, ‖u x‖ ^ 2 := by
  obtain ⟨k, v, hv⟩ := (Matrix.posSemidef_iff_eq_sum_vecMulVec (𝕜 := ℂ) (M := σ)).mp hσ.1
  set z : Fin k → ℂ := fun i => ∑ y, star (v i y) * u y with hz
  have hexp : star u ⬝ᵥ (σ *ᵥ u) = ∑ i, star (z i) * z i := by
    rw [hv]
    simp only [dotProduct, mulVec, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, hz,
      star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    calc ∑ x, ∑ y, ∑ i, star (u x) * (v i x * star (v i y) * u y)
        = ∑ x, ∑ i, ∑ y, star (u x) * (v i x * star (v i y) * u y) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ i, ∑ x, ∑ y, star (u x) * (v i x * star (v i y) * u y) := Finset.sum_comm
      _ = ∑ i, ∑ y, ∑ x, star (u x) * (v i x * star (v i y) * u y) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun y _ =>
            Finset.sum_congr rfl (fun x _ => by ring)))
  have htr : ∑ i, ∑ x, ‖v i x‖ ^ 2 = 1 := by
    have h := hσ.2
    rw [hv] at h
    have h' : (∑ i, vecMulVec (v i) (star (v i))).trace = ∑ i, ∑ x, star (v i x) * v i x := by
      simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
      ring
    rw [h'] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    simp only [Complex.re_sum, star_mul_self_re, Complex.one_re] at h2
    exact h2
  rw [hexp, Complex.re_sum]
  simp only [star_mul_self_re]
  calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, (∑ y, ‖v i y‖ ^ 2) * (∑ y, ‖u y‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => cs (v i) u)
    _ = (∑ i, ∑ y, ‖v i y‖ ^ 2) * (∑ y, ‖u y‖ ^ 2) := by rw [Finset.sum_mul]
    _ = ∑ x, ‖u x‖ ^ 2 := by rw [htr, one_mul]

theorem main {Bbar : Type} [Fintype Bbar] [DecidableEq Bbar] (M : ℕ)
    (Λ : QChannel Bbar (Fin M)) (σ : Matrix (Fin M × Bbar) (Fin M × Bbar) ℂ)
    (hσ : IsDensityOperator σ) :
    bellOverlap M (refApply Λ (Fin M) σ) ≤ (Fintype.card Bbar : ℝ) / M := by
  set A : Λ.ι → Matrix (Fin M × Fin M) (Fin M × Bbar) ℂ :=
    fun i => (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Λ.K i with hA
  set Φ := bellVec M with hΦ
  set c : ℝ := (Real.sqrt M)⁻¹ with hc
  -- the vectors `A_i† Φ`
  have hu : ∀ i (r : Fin M) (b : Bbar), ((A i)ᴴ *ᵥ Φ) (r, b) = star (Λ.K i r b) * c := by
    intro i r b
    simp only [hA, hΦ, mulVec, dotProduct, conjTranspose_apply, kroneckerMap_apply,
      Matrix.one_apply, bellVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp [hc]
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    · intro r' _ hr'
      simp [hr']
    · simp
  have hsum : ∑ i, ∑ x, ‖((A i)ᴴ *ᵥ Φ) x‖ ^ 2 = (Fintype.card Bbar : ℝ) / M := by
    have hcK : ∀ i, ∑ x, ‖((A i)ᴴ *ᵥ Φ) x‖ ^ 2 = c ^ 2 * ∑ b, ∑ r, ‖Λ.K i r b‖ ^ 2 := by
      intro i
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hu, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [hcK]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hb : ∀ b : Bbar, ∑ i, ∑ r, ‖Λ.K i r b‖ ^ 2 = 1 := by
      intro b
      have h := congrFun (congrFun Λ.complete b) b
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq]
        at h
      have h2 := congrArg Complex.re h
      simp only [Complex.re_sum, star_mul_self_re, Complex.one_re] at h2
      exact h2
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc2 : c ^ 2 = 1 / (M : ℝ) := by
      rw [hc, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M), one_div]
    rw [hc2]
    ring
  -- the bound
  have hexp : bellOverlap M (refApply Λ (Fin M) σ) =
      ∑ i, (star ((A i)ᴴ *ᵥ Φ) ⬝ᵥ (σ *ᵥ ((A i)ᴴ *ᵥ Φ))).re := by
    simp only [bellOverlap, refApply]
    rw [← hΦ, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [conj_dot]
  rw [hexp, ← hsum]
  exact Finset.sum_le_sum (fun i _ => dens_le σ hσ _)

end S5
end SharpQCap

open SharpQCap
open WildeQIT

theorem solution {Bbar : Type} [Fintype Bbar] [DecidableEq Bbar] (M : ℕ)
    (Λ : QChannel Bbar (Fin M)) (σ : Matrix (Fin M × Bbar) (Fin M × Bbar) ℂ)
    (hσ : IsDensityOperator σ) :
    bellOverlap M (refApply Λ (Fin M) σ) ≤ (Fintype.card Bbar : ℝ) / M :=
  S5.main M Λ σ hσ
