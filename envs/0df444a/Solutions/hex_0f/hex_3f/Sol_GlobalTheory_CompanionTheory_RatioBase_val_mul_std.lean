-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.val_mul_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:30.904695+00:00
-- url     : https://prove2.me/submissions/95ae3c08-5193-41c2-af2c-89448adb9755

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_66.hex_dc.Thm_GlobalTheory_CompanionTheory_RatioBase_val_eq_one_of_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
theorem _root_.solution (a u : (AF F)ˣ) (hu : u ∈ IdeleGroup.standardOpenSubgroup F) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (((a * u : (AF F)ˣ) : AF F).2 v) = Valued.v ((a : AF F).2 v) := by
  have h := (IdeleGroup.mem_standardOpenSubgroup F).1 hu v
  have h1 := val_eq_one_of_mul (IdeleGroup.finite_mul_inv u v) h.1 h.2
  rw [Units.val_mul, IdeleGroup.adele_snd_mul_apply, map_mul, h1, mul_one]
end GlobalTheory.CompanionTheory.RatioBase
