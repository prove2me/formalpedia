-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:28:59.616572+00:00
-- url     : https://prove2.me/submissions/b0e1ce54-80b3-43c0-8370-df9fc56ef20d

import Mathlib
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
import Theorems.hex_1c.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_trace_comb_le_949f3bb384fd
import Theorems.hex_ae.hex_20.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_bNormSq_nonneg__a0daa7565655
import Theorems.hex_ee.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_intQ
import Theorems.hex_aa.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_integral_sphProb_le
import Theorems.hex_b0.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_norm_le_of_sq_wgt_le
import Theorems.hex_f4.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_quad_conj
import Theorems.hex_a9.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_quad_monoDiag
import Theorems.hex_db.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_map_intQ
import Theorems.hex_ec.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sum_monoNormSq_traceMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
theorem _root_.solution {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m)
    {n k r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ} (hb : IsSecBasis x n b)
    (H : Fin (projDeg x e) → MvPolynomial (Ix κ) ℤ) (hH : ∀ l, (H l).IsHomogeneous k)
    (g : Fin r → Fin (projDeg x e) → MvPolynomial (Fin (D + 1)) ℤ)
    (hgh : ∀ j l, (g j l).IsHomogeneous (n + k))
    (hgv : ∀ j l, aeval (x ∘ e) (g j l) = secTrace x e (n + k) (aeval x (b j) * aeval x (H l)))
    {Cε : ℝ} (hCε : ∀ l, ∀ z ∈ pts (coordIdeal ℤ x),
      ‖eval z (map (Int.castRingHom ℂ) (H l))‖ ≤ Cε * m.ρ z ^ k)
    {B : ℝ} (hB : 0 ≤ B) (hsup : ∀ c : Fin r → ℂ, ∀ z ∈ pts (coordIdeal ℤ x),
      ‖∑ j, c j * secFun (b j) z‖ ^ 2 * wgt m n z ≤ B * bNormSq μ (fun j => secFun (b j)) (wgt m n) c)
    (c : Fin r → ℂ) :
    (star c ⬝ᵥ (((traceMat D (n + k) g).map (Int.cast : ℤ → ℂ))ᴴ * monoDiag D (n + k) (projDeg x e) *
      (traceMat D (n + k) g).map (Int.cast : ℤ → ℂ)) *ᵥ c).re ≤
      (projDeg x e : ℝ) ^ 3 * Cε ^ 2 * B * bNormSq μ (fun j => secFun (b j)) (wgt m n) c := by
  classical
  choose F hFh hFb using hb.1
  set β := bNormSq μ (fun j => secFun (b j)) (wgt m n) c with hβ
  have hβ0 : 0 ≤ β := bNormSq_nonneg' μ m _ c
  set S := Cε * Real.sqrt (B * β) with hSdef
  have hl : ∀ l, ∫ w, ‖∑ j, c j * eval w (map (Int.castRingHom ℂ) (g j l))‖ ^ 2 ∂(sphProb (D + 1)) ≤
      ((projDeg x e : ℝ) * S) ^ 2 := by
    intro l
    have htr : ∀ j, aeval (x ∘ e) (g j l) = secTrace x e (n + k) (aeval x (F j * H l)) := fun j => by
      rw [hgv, map_mul, hFb j, aeval_map_intQ]
    have hS : ∀ z ∈ pts (coordIdeal ℤ x),
        ‖∑ j, c j * eval z (map (Int.castRingHom ℂ) (F j * H l))‖ ≤ S * pnorm e z ^ (n + k) := by
      intro z hz
      have hmz : m.ρ z = pnorm e z := hFS z hz
      have e1 : ∑ j, c j * eval z (map (Int.castRingHom ℂ) (F j * H l)) =
          (∑ j, c j * secFun (b j) z) * eval z (map (Int.castRingHom ℂ) (H l)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul, hFb j, secFun_map_intQ]; ring
      rw [e1, norm_mul, hSdef, pow_add, ← hmz]
      have h1 := norm_le_of_sq_wgt_le hz.1 (norm_nonneg _) (mul_nonneg hB hβ0) (hsup c z hz)
      have h2 := hCε l z hz
      calc ‖∑ j, c j * secFun (b j) z‖ * ‖eval z (map (Int.castRingHom ℂ) (H l))‖
          ≤ (Real.sqrt (B * β) * m.ρ z ^ n) * (Cε * m.ρ z ^ k) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by have := m.nonneg z; positivity)
        _ = Cε * Real.sqrt (B * β) * (m.ρ z ^ n * m.ρ z ^ k) := by ring
    refine integral_sphProb_le _ (fun w => sq_nonneg _) fun w hw => ?_
    have ht := trace_comb_le hfr (fun j => F j * H l) (fun j => g j l)
      (fun j => (hFh j).mul (hH l)) (fun j => hgh j l) htr c hS w
    rw [hw, Real.sqrt_one, one_pow, mul_one] at ht
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [quad_conj, quad_monoDiag]
  simp_rw [sum_monoNormSq_traceMat g hgh c]
  calc ∑ l : Fin (projDeg x e), ∫ w, ‖∑ j, c j * eval w (map (Int.castRingHom ℂ) (g j l))‖ ^ 2 ∂(sphProb (D + 1))
      ≤ ∑ _l : Fin (projDeg x e), ((projDeg x e : ℝ) * S) ^ 2 := Finset.sum_le_sum fun l _ => hl l
    _ = (projDeg x e : ℝ) ^ 3 * Cε ^ 2 * B * β := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSdef, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg hB hβ0)]
      ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
