-- Prove2me | solution 1 for GlobalTheory.ZH.norm_natCast_padicAlgCl_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:58:59.022409+00:00
-- url     : https://prove2.me/submissions/6e940109-fb47-4716-a236-3f78345a3a34

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_09.hex_98.Thm_GlobalTheory_ZH_norm_natCast_padicAlgCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
namespace GlobalTheory.ZH
theorem _root_.solution (p : ℕ) [Fact p.Prime] {m : ℕ} (h : p.Coprime m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [norm_natCast_padicAlgCl, Padic.norm_natCast_eq_one_iff.2 h]
end GlobalTheory.ZH
