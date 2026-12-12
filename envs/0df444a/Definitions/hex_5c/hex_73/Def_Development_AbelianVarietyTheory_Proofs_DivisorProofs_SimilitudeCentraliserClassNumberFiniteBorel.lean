-- Prove2me | Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeCentraliserClassNumberFiniteBorel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeCentraliserClassNumberFiniteBorel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:32:01.765027+00:00
-- url     : https://prove2.me/theorems/5c735756-1d4d-5b99-b6c5-a187dc0f9491
-- title:
--   Similitude Centraliser Class Number Finite Borel
-- statement:
--   Definitions and structural lemmas for Similitude Centraliser Class Number Finite Borel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudeCentraliserClassNumberFiniteBorel.lean

import Mathlib
import Definitions.hex_d5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TCAlt
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorus
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
namespace GlobalTheory.CentCls.Fin
end GlobalTheory.CentCls.Fin


