-- Prove2me | Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyPsiEqMapMinpoly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyPsiEqMapMinpoly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:57:20.979542+00:00
-- url     : https://prove2.me/theorems/3cd643fe-b976-4178-a91b-0b4b52b40166
-- title:
--   Charpoly Psi Eq Map Minpoly
-- statement:
--   Definitions and structural lemmas for Charpoly Psi Eq Map Minpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyPsiEqMapMinpoly.lean

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip Polynomial
open scoped TensorProduct Classical
namespace GlobalTheory.LKMid
end GlobalTheory.LKMid


