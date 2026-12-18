-- Prove2me | Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:28.604784+00:00
-- url     : https://prove2.me/theorems/a5a9708b-f2cf-5aba-9a23-052bbd5b24b2
-- title:
--   Projective Lattice Local Basis
-- statement:
--   Definitions and structural lemmas for Projective Lattice Local Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLatticeLocalBasis.lean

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
namespace GlobalTheory.LocFreeSub
end GlobalTheory.LocFreeSub


