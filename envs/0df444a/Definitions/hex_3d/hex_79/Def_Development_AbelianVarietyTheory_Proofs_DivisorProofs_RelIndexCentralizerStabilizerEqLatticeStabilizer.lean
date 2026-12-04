-- Prove2me | Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCentralizerStabilizerEqLatticeStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCentralizerStabilizerEqLatticeStabilizer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:32:34.997488+00:00
-- url     : https://prove2.me/theorems/3d7910cd-a234-5bc3-ae80-a66fcdba7315
-- title:
--   Rel Index Centralizer Stabilizer Eq Lattice Stabilizer
-- statement:
--   Definitions and structural lemmas for Rel Index Centralizer Stabilizer Eq Lattice Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCentralizerStabilizerEqLatticeStabilizer.lean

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
namespace GlobalTheory.OrbWeights
end GlobalTheory.OrbWeights


