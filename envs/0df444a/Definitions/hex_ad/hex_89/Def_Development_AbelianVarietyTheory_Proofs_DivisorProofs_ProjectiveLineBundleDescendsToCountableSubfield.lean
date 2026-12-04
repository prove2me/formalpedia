-- Prove2me | Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineBundleDescendsToCountableSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineBundleDescendsToCountableSubfield
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:18:02.691595+00:00
-- url     : https://prove2.me/theorems/ad89168c-53dc-520b-9ea0-3b733ff5229c
-- title:
--   Projective Line Bundle Descends To Countable Subfield
-- statement:
--   Definitions and structural lemmas for Projective Line Bundle Descends To Countable Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLineBundleDescendsToCountableSubfield.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVDescendsToCountableSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
namespace GlobalTheory.ProjCountableDescent
end GlobalTheory.ProjCountableDescent


