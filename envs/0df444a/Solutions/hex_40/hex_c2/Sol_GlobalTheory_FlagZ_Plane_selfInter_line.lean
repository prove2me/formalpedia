-- Prove2me | solution 1 for GlobalTheory.FlagZ.Plane.selfInter_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:32.804484+00:00
-- url     : https://prove2.me/submissions/b621452d-eecb-4ca1-a66f-c3b667b6a50d

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_FlagZ_Plane_chernInt_log_coord
import Theorems.hex_34.hex_53.Thm_GlobalTheory_FlagZ_Plane_height_eq_zero_off_chart
import Theorems.hex_b5.hex_b4.Thm_GlobalTheory_FlagZ_Plane_recursion_self
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ArInt
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Plane
namespace GlobalTheory.FlagZ.Plane
theorem _root_.solution {n : ℕ} (hn : n = 1) [IsIntegral (PSpace ℤ n)] {a : ℝ} (ha : (hermitianTwistingSheaf ℤ n).IsSelfInter a) :
    a = 1 / 2 := by
  subst hn
  obtain ⟨h, H, rfl⟩ := ha
  have e : nonzeroLocus (ProjSpace.coord ℤ 1 0) = chart ℤ 1 0 := nonzeroLocus_coord ℤ 1 0
  have hg : genericPoint (PSpace ℤ 1) ∈ chart ℤ 1 0 :=
    Cartier.gen_mem (x := chartι ℤ 1 0 (⊥ : PrimeSpectrum _)) (opensRange_chartι ℤ 1 0 ▸ ⟨_, rfl⟩)
  rw [recursion_self (ProjSpace.isArithVar_int 1) le_rfl H (ProjSpace.coord ℤ 1 0) (e ▸ hg)
    (fun z h₁ h₂ => height_eq_zero_off_chart h H z h₁ (e ▸ h₂)),
    finsum_eq_single _ (Int.castRingHom ℂ) fun σ h => absurd (RingHom.ext_int _ _) h]
  refine neg_eq_iff_eq_neg.2 (Eq.trans ?_ (chernInt_log_coord ℤ (Int.castRingHom ℂ)))
  rw [← e]
  rfl
end GlobalTheory.FlagZ.Plane
