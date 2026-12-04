-- Prove2me | solution 1 for GlobalTheory.DetNorm.fixed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:08:15.4505+00:00
-- url     : https://prove2.me/submissions/fd2a57ad-426f-4502-b7ef-eec04dd9d37a

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_b4.hex_34.Thm_GlobalTheory_DetNorm_trace_mem
import Theorems.hex_e5.hex_90.Thm_GlobalTheory_DetNorm_sg_theta
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}
namespace GlobalTheory.DetNorm
theorem _root_.solution {z : Ef D} (h : sg D z = z) : z ∈ (iR D).range := by
  have := trace_mem (eToEAf D (adelTheta D.host) * z)
  rwa [RingHom.map_mul, sg_theta, h, ← add_mul, add_sub_cancel, one_mul] at this
end GlobalTheory.DetNorm
