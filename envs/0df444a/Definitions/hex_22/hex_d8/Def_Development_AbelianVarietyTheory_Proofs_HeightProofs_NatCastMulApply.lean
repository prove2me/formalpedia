-- Prove2me | Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:32:20.384954+00:00
-- url     : https://prove2.me/theorems/22d8b59e-b762-58c9-8855-a37a8ef3181a
-- title:
--   Nat Cast Mul Apply
-- statement:
--   Definitions and structural lemmas for Nat Cast Mul Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulApply.lean

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
namespace GlobalTheory.AdeleDenominators
section Local
variable {F : Type} [Field F] [NumberField F]
end Local
section Lattice
variable {E : Type} [Field E] [NumberField E]
end Lattice
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.AdeleDenominators
end


