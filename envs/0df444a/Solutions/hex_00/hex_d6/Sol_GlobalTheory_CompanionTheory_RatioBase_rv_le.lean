-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:42.159371+00:00
-- url     : https://prove2.me/submissions/198aebf8-76e8-47d7-b9cb-196b77c2e9f6

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_form
import Theorems.hex_3c.hex_1e.Thm_GlobalTheory_CompanionTheory_RatioBase_sum_bounds
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {e : ℝ} (he : e = 0 ∨ e = 1 ∨ e = -1) (s : Fv F v) : rv v e s ≤ rv v 1 s := by
  rcases rv_form s with ⟨-, h⟩ | ⟨n, -, h⟩
  · rw [h, h]
  · rw [h, h]; exact (sum_bounds he n).2
end GlobalTheory.CompanionTheory.RatioBase
