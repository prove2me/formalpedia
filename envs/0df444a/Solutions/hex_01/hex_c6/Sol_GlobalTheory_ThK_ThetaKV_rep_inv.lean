-- Prove2me | solution 1 for GlobalTheory.ThK.ThetaKV.rep_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:08.786624+00:00
-- url     : https://prove2.me/submissions/665a1ae2-4b63-4b30-b8a3-0d70ed29c538

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentListStatement
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConjStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersParabolicInductionStatement
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
import Definitions.hex_6a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactElementInStabilizerStatement
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataExistsBlockSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ThetaKV
namespace GlobalTheory.ThK.ThetaKV
theorem _root_.solution {Gp V : Type} [Group Gp] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Gp V) (B₀ : Gp) (w : V) :
    π B₀ (π B₀⁻¹ w) = w := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
end GlobalTheory.ThK.ThetaKV
