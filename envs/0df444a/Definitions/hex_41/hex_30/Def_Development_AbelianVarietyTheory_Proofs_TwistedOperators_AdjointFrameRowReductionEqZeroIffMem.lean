-- Prove2me | Definitions.hex_41.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionEqZeroIffMem
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameRowReductionEqZeroIffMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:32:30.668139+00:00
-- url     : https://prove2.me/theorems/413041cd-0157-518f-b99c-d7466bab2c04
-- title:
--   Adjoint Frame Row Reduction Eq Zero Iff Mem
-- statement:
--   Definitions and structural lemmas for Adjoint Frame Row Reduction Eq Zero Iff Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointFrameRowReductionEqZeroIffMem.lean

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_3b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftedTensorLatticePartMemLiftGroupPoints
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_d7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinPartIdemSumMulInvMem
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_dd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffIdempotentFinitePointMemCompletedTensorLatticStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
namespace GlobalTheory.LiftDat.RowKer
open GlobalTheory.LiftLevel
variable {D : D7}
end GlobalTheory.LiftDat.RowKer
namespace GlobalTheory.LiftDat.RowKer
open GlobalTheory.LiftLevel
end GlobalTheory.LiftDat.RowKer


