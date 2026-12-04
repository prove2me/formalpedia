-- Prove2me | Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecomposition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:36:53.742498+00:00
-- url     : https://prove2.me/theorems/ecdc4dcd-8df4-530e-aec4-2fff37a18918
-- title:
--   Inert Place Stabilizer Two Factor Decomposition
-- statement:
--   Definitions and structural lemmas for Inert Place Stabilizer Two Factor Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceStabilizerTwoFactorDecomposition.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_eb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizerStatement
import Definitions.hex_87.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTwoSmulMemAdelicLatticeAtFinitePlaceStatement
import Definitions.hex_29.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformMemUnitaryLatticeStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertTwoFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.InertTwoFac


