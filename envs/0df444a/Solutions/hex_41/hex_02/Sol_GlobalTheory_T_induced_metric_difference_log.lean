-- Prove2me | solution 1 for GlobalTheory.T.induced_metric_difference_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:05:03.99453+00:00
-- url     : https://prove2.me/submissions/b05fb0b8-a519-4280-9ecd-bc08a5283777

import Mathlib
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_a9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLogStatement
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_af.hex_60.Thm_GlobalTheory_TrueGeo_ValGroup_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L L' : HermLB M.p) (k : ℕ+) (cf cf' : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced M L k cf → A.Induced M L' k cf' → ∀ v : HeightOneSpectrum (𝓞 F), ∃ (e : Ext v) (α : AlgebraicClosure F), α ≠ 0 ∧ ((k : ℕ) : ℝ) * (A.n : ℕ) * (cf' v - cf v) = Real.log (e.w α) := by
  first | exact @GlobalTheory.TrueGeo.ValGroup.main | exact GlobalTheory.TrueGeo.ValGroup.main | (intros; apply GlobalTheory.TrueGeo.ValGroup.main <;> assumption)
end _root_.GlobalTheory.T
