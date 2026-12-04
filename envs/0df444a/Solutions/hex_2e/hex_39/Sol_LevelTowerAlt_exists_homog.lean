-- Prove2me | solution 1 for LevelTowerAlt.exists_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:39:11.221687+00:00
-- url     : https://prove2.me/submissions/53ae45ed-b677-4559-97b2-0ea7bbb2ad99

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
import Theorems.hex_d5.hex_41.Thm_LevelTowerAlt_hom_X
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_51.hex_eb.Thm_PositivityTheory_HtPt_Gf_hom_iff
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt
theorem _root_.solution (c : ∀ k, J k) (f : MRing J) : ∃ (d : K → ℕ) (h : MRing J), IsMultiHomog h d ∧
    ∀ (Ω : Type) [Field Ω] (z : (Σ k, J k) → Ω), (∀ k, z ⟨k, c k⟩ = 1) → aeval z h = aeval z f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, (Gf.hom_iff _ _).2 (isWeightedHomogeneous_C _ _), fun _ _ _ _ => rfl⟩
  | add f g hf hg =>
    obtain ⟨d, h, hh, e⟩ := hf
    obtain ⟨d', h', hh', e'⟩ := hg
    refine ⟨d + d', h * Gf.mon c d' + Gf.mon c d * h',
      Gf.hom_add (Gf.hom_mul hh (Gf.hom_mon c d')) (Gf.hom_mul (Gf.hom_mon c d) hh'), fun Ω _ z hz => ?_⟩
    simp only [map_add, map_mul, Gf.aeval_mon, hz, one_pow, Finset.prod_const_one, mul_one, one_mul, e Ω z hz,
      e' Ω z hz]
  | mul_X f p hf =>
    obtain ⟨d, h, hh, e⟩ := hf
    obtain ⟨d', h'⟩ := hom_X p
    exact ⟨_, h * X p, Gf.hom_mul hh h', fun Ω _ z hz => by rw [map_mul, map_mul, e Ω z hz]⟩
end LevelTowerAlt
