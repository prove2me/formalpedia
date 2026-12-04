-- Prove2me | Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftVOneMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftVOneMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:42:41.360591+00:00
-- url     : https://prove2.me/theorems/d9aab9de-b76a-5b9c-b1ba-fd0858550511
-- title:
--   Lift VOne Mul
-- statement:
--   Definitions and structural lemmas for Lift VOne Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftVOneMul.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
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
namespace GlobalTheory.InertAvgDual
section Local
variable {F : Type} [Field F] [NumberField F]
end Local
section Stab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Stab
end GlobalTheory.InertAvgDual


