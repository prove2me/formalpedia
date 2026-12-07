-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rv_one_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:04.648465+00:00
-- url     : https://prove2.me/submissions/aabc8c8a-91c0-49a0-abda-b736b3af7751

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_a0.hex_36.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_eq
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_zero
import Theorems.hex_ae.hex_0f.Thm_GlobalTheory_CompanionTheory_RatioBase_ge_pow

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
open Classical
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {u : (Fv F v)ˣ} (hu : Valued.v (u : Fv F v) = WithZero.exp (1 : ℤ))
    (s : Fv F v) : rv v 1 s = ∑' k : ℕ, rv v 0 ((((u ^ k : (Fv F v)ˣ)) : Fv F v) * s) := by
  rw [rv_eq]
  refine tsum_congr fun k => ?_
  rw [rv_zero]
  by_cases h : Ge v k s
  · rw [if_pos h, if_pos ((ge_pow hu k s).1 h), one_pow]
  · rw [if_neg h, if_neg fun h' => h ((ge_pow hu k s).2 h')]
end GlobalTheory.CompanionTheory.RatioBase
