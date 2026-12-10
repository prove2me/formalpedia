-- Prove2me | Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:02:53.028131+00:00
-- url     : https://prove2.me/theorems/3608e394-e9b0-5f68-8bd9-5f3db8da3618
-- title:
--   De Rham Hodge Subbundle Exists
-- statement:
--   Definitions and structural lemmas for De Rham Hodge Subbundle Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeSubbundleExists.lean

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
namespace GlobalTheory.ConjSeq.ConjSub
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul)
end GlobalTheory.ConjSeq.ConjSub


