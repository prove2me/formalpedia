-- Prove2me | Definitions.hex_eb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T22:51:55.598954+00:00
-- url     : https://prove2.me/theorems/eb57048f-2c4c-506d-a331-c8fd77004456
-- title:
--   Lattice Value Integrality Ramified Of Expansion
-- statement:
--   Definitions and structural lemmas for Lattice Value Integrality Ramified Of Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeValueIntegralityRamifiedOfExpansion.lean

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
namespace GlobalTheory.LatValRam
section Sz
variable {l : ℕ} [hl : Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
end Sz
end GlobalTheory.LatValRam


