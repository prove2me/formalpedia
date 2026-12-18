-- Prove2me | Definitions.hex_a5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:15.891678+00:00
-- url     : https://prove2.me/theorems/a57faafd-8899-5486-a0b3-fa71694d1d33
-- title:
--   Lattice Splitting Glues On Cover
-- statement:
--   Definitions and structural lemmas for Lattice Splitting Glues On Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSplittingGluesOnCover.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
namespace GlobalTheory.BplusDescent.Glue
variable {R R' K : Type} [CommRing R] [CommRing R'] [CommRing K]
end GlobalTheory.BplusDescent.Glue


