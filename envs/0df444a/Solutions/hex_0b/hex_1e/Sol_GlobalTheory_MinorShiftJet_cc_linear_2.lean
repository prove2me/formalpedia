-- Prove2me | solution 2 for GlobalTheory.MinorShiftJet.cc_linear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:32.302363+00:00
-- url     : https://prove2.me/submissions/11bfecf8-c25f-4ad1-ae59-4f95ad70ef17

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
theorem solution {τ ι : Type} [Fintype ι] (c : ι → K) (w : ι → τ) :
    constantCoeff (∑ i, c i • (X (w i) : MvPowerSeries τ K)) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
