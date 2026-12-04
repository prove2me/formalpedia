-- Prove2me | Definitions.hex_90.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisingConstantsProductHypProof
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisingConstantsProductHypProof
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:35.286747+00:00
-- url     : https://prove2.me/theorems/90570df1-7664-549b-83ea-f00e00c4461b
-- title:
--   Normalising Constants Product Hyp Proof
-- statement:
--   Definitions and structural lemmas for Normalising Constants Product Hyp Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalisingConstantsProductHypProof.lean

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_47.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransportedStatement
import Definitions.hex_1d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentHaarEqConstMulTransportedProductStatement
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProductStatement
import Definitions.hex_bc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalQuotientMassEqMeasureRatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalConst
end GlobalTheory.LocalConst


