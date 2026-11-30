-- Prove2me | Definitions.hex_32.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKills
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKills
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:03:53.098289+00:00
-- url     : https://prove2.me/theorems/3221754e-bff9-5cf1-b880-e0d107cb7f23
-- title:
--   Geometric H1 Zeta Sub One Kills
-- statement:
--   Definitions and structural lemmas for Geometric H1 Zeta Sub One Kills, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricH1ZetaSubOneKills.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTopStatement
import Definitions.hex_1c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
namespace GlobalTheory.K5.TateGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.K5.TateGeo


