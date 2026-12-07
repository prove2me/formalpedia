-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rest_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:15.126505+00:00
-- url     : https://prove2.me/submissions/8debbdd4-8796-4c47-aa47-32147496721e

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w w' : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (x₀ : Off S) (h : ∀ x : Off S, x ≠ x₀ → w x.1 = w' x.1) (a : (AF F)ˣ) : rest S G g w x₀ a = rest S G g w' x₀ a := by
  unfold rest
  congr 1
  refine finprod_congr fun x => finprod_congr fun hx => ?_
  rw [h x hx]
end GlobalTheory.CompanionTheory.RatioBase
