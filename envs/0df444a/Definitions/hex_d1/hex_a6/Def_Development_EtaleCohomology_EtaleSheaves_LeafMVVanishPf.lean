-- Prove2me | Definitions.hex_d1.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafMVVanishPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafMVVanishPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T21:55:39.849579+00:00
-- url     : https://prove2.me/theorems/d1a6a981-1b89-56cf-828f-e4fa13c5d9c8
-- title:
--   Leaf MVVanish Pf
-- statement:
--   Definitions and structural lemmas for Leaf MVVanish Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMVVanishPf.lean

import Definitions.hex_24.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPf
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
import Definitions.hex_34.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneHighPf
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
import Definitions.hex_cd.hex_6f.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisShortExactSequenceFreeOfCompon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafMVVanishPf
end LateralTheory.E.LeafMVVanishPf
namespace LateralTheory.E.E8
open LateralTheory.E.LeafMVVanishPf
end LateralTheory.E.E8


