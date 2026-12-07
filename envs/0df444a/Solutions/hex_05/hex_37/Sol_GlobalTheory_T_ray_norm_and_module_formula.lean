-- Prove2me | solution 1 for GlobalTheory.T.ray_norm_and_module_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:11.275251+00:00
-- url     : https://prove2.me/submissions/ba7da063-4c8e-4f9c-bbf2-b56d94438934

import Mathlib
import Definitions.hex_6e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormula
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Theorems.hex_87.hex_33.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_MdRay_norm_md_ray


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ θ : ℝ →+* Ainf F, Continuous θ → ∀ r, IsRay θ r → (∀ (ε : ℝ) (w : InfinitePlace F), ‖θ ε w‖ = |ε|) ∧ ∀ δ : ℝ, 0 < δ → md (r δ) = δ ^ Module.finrank ℚ F := by
  first | exact @GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay.norm_md_ray | exact GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay.norm_md_ray | (intros; apply GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.MdRay.norm_md_ray <;> assumption)
end _root_.GlobalTheory.T
