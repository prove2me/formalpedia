-- Prove2me | Definitions.hex_17.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackSchBc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackSchBc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:23:55.421156+00:00
-- url     : https://prove2.me/theorems/17c7b53a-2231-59fb-af58-b4f3fe9968fe
-- title:
--   Is Pullback Sch Bc
-- statement:
--   Definitions and structural lemmas for Is Pullback Sch Bc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackSchBc.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC
instance : PreservesLimitsOfShape WalkingCospan sch := by unfold sch; infer_instance
end GlobalTheory.EtC


