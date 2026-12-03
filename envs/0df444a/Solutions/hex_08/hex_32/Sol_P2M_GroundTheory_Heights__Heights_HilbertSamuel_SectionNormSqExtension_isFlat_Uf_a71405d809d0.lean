-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_Uf_a71405d809d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:06.931119+00:00
-- url     : https://prove2.me/submissions/383049ab-d0c9-437e-b068-ac8ffff158e8

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_d5.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_numer_mem_4c16fee8c6cb
import Theorems.hex_83.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad
import Theorems.hex_2e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_IsFlat_add_a1665cea2ce6
import Theorems.hex_07.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Nd_pos_75aaaa12f9cb
import Theorems.hex_b8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
import Theorems.hex_00.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_Nd_7e9fae10b0ee
import Theorems.hex_82.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f
import Theorems.hex_9b.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46
import Theorems.hex_5b.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_sum_8889a20d7add
import Theorems.hex_94.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_oldPart_mem_b3b8c6fb1756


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (h₂ : LeviHolPerturb.Statement) (hsm : IsSmoothHerm A)
    (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k) (hG : ∀ c j, IsMultiHomog (G c j) (e c))
    (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hF : ∀ p ∈ F, IsMultiHomog p.1 p.2 ∧ p.1 ∈ mCoordIdeal y) (c₀ : ∀ k, ι k)
    {z w : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v)))
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) :
    IsFlat (Uf d G A m F c₀) (basePart₂ z) (basePart₂ w) := by
  have hx := oldPart_mem hz
  have hxo : basePart₂ z ∈ blockNZ ι := hx.1
  have hhC : ContDiffAt ℝ 2 A.h (basePart₂ z) := contDiffAt_of_on hsm hxo
  have h1 : IsFlat (fun x => ∑ c, ∑ j, (fun x' => 1 / Nd (d c) x') x *
      (‖ev (G c₀ j * chartMon c (d c)) x +
          ev (G c j * chartMon c₀ (d c₀) - G c₀ j * chartMon c (d c)) x‖ ^ 2 -
        ‖ev (G c₀ j * chartMon c (d c)) x‖ ^ 2)) (basePart₂ z) (basePart₂ w) := by
    refine isFlat_sum _ fun c _ => isFlat_sum _ fun j _ => ?_
    have hmem := numer_mem he hG hGy c₀ c j
    exact h₂ _ _ _ _ _ _ (contDiffAt_const.div (contDiff_Nd _).contDiffAt (Nd_pos _ hxo).ne')
      (analyticAt_eval _ _) (analyticAt_eval _ _) (hx.2 _ hmem) (fderiv_old_eq_zero hw hmem)
  have h2 : IsFlat (fun x => ∑ p ∈ F,
      (fun x' => A.h x' ^ (2 * m) * ‖ev (chartMon c₀ (d c₀)) x'‖ ^ 2 / Nd p.2 x') x *
      (‖(fun _ => (0 : ℂ)) x + ev p.1 x‖ ^ 2 - ‖(fun _ => (0 : ℂ)) x‖ ^ 2)) (basePart₂ z) (basePart₂ w) := by
    refine isFlat_sum _ fun p hp => ?_
    exact h₂ _ _ _ _ _ _
      (((hhC.pow _).mul (contDiff_normSq_eval _).contDiffAt).div (contDiff_Nd _).contDiffAt (Nd_pos _ hxo).ne')
      analyticAt_const (analyticAt_eval _ _) (hx.2 _ (hF p hp).2) (fderiv_old_eq_zero hw (hF p hp).2)
  exact h1.add h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
