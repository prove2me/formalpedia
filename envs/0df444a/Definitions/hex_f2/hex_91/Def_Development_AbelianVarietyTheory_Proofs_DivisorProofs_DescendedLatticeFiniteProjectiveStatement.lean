-- Prove2me | Definitions.hex_f2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjectiveStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:40:10.857344+00:00
-- url     : https://prove2.me/theorems/f29176ec-8bc6-5197-af97-4884c315c49c
-- title:
--   Descended Lattice Finite Projective Statement
-- statement:
--   Definitions and structural lemmas for Descended Lattice Finite Projective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticeFiniteProjectiveStatement.lean

import Mathlib
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticeFiniteProjective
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


