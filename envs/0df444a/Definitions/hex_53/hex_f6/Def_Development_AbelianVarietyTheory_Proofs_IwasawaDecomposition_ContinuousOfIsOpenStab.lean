-- Prove2me | Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:56:19.229056+00:00
-- url     : https://prove2.me/theorems/53f63fda-911e-55a5-8d0b-3a0e26a40fb1
-- title:
--   Continuous Of Is Open Stab
-- statement:
--   Definitions and structural lemmas for Continuous Of Is Open Stab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix
namespace GlobalTheory.CuspRep.ContAut
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
end GlobalTheory.CuspRep.ContAut


