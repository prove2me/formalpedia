-- Prove2me | Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:20:25.19151+00:00
-- url     : https://prove2.me/theorems/ae693061-3abc-5b5d-bd0a-665db49c7dfb
-- title:
--   Local Operator Inverse Local
-- statement:
--   Definitions and structural lemmas for Local Operator Inverse Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorInverseLocal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_fb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverseStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorLocalOperatorsStatement
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorsProductCompatibleStatement
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorsProductExtendStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
noncomputable section
namespace GlobalTheory.LocOpInv
end GlobalTheory.LocOpInv
end


