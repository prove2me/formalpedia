-- Prove2me | Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T11:29:08.157571+00:00
-- url     : https://prove2.me/theorems/0a3e0814-362b-50ab-be4a-c395c5ed93d1
-- title:
--   Exists Integral Limit Compatible Mod Prime Pow
-- statement:
--   Definitions and structural lemmas for Exists Integral Limit Compatible Mod Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean

import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Ord2
end


