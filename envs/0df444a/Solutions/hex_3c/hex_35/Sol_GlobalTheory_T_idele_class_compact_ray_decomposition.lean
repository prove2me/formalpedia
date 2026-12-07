-- Prove2me | solution 1 for GlobalTheory.T.idele_class_compact_ray_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:13.505656+00:00
-- url     : https://prove2.me/submissions/34e25e16-51cc-454f-861d-5bdd06c73a8e

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleClassCompactRayDecomposition
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_18.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleEqNormModuleStatement
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Definitions.hex_a3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleClassCompactRayDecompositionStatement
import Theorems.hex_c4.hex_81.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_exists_unit_decomp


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ θ : ℝ →+* Ainf F, Continuous θ → ∀ r, IsRay θ r → ∃ K : Set (AF F ⊗[F] E)ˣ, IsCompact K ∧ ∀ (y : (AF F ⊗[F] E)ˣ) (n : (AF F)ˣ), IsNm σ y n → ∃ (q : Eˣ) (k : (AF F ⊗[F] E)ˣ) (ε : ℝ), k ∈ K ∧ 0 < ε ∧ y = ofE q * (k * ofF (r ε)) ∧ md n = ε ^ (2 * Module.finrank ℚ F) := by
  first | exact @GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.exists_unit_decomp | exact GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.exists_unit_decomp | (intros; apply GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.exists_unit_decomp <;> assumption)
end _root_.GlobalTheory.T
