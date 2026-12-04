-- Prove2me | Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemPrincipalCongruenceSubgroupIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemPrincipalCongruenceSubgroupIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:40.607853+00:00
-- url     : https://prove2.me/theorems/98401ef0-4ea3-54f3-9fc6-d9c2ebc526d9
-- title:
--   Conj Mem Principal Congruence Subgroup Iff
-- statement:
--   Definitions and structural lemmas for Conj Mem Principal Congruence Subgroup Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemPrincipalCongruenceSubgroupIff.lean

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
namespace GlobalTheory.KapOrb.CongNorm
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.KapOrb.CongNorm
namespace GlobalTheory.KapOrb
end GlobalTheory.KapOrb


