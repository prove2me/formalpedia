-- Prove2me | Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:48:56.957321+00:00
-- url     : https://prove2.me/theorems/6e90d7c5-ebac-5587-a600-8af60c6b6117
-- title:
--   Descended Lattice Finite Projective
-- statement:
--   Definitions and structural lemmas for Descended Lattice Finite Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticeFiniteProjective.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
set_option autoImplicit false
namespace GlobalTheory.LatGlue
end GlobalTheory.LatGlue


