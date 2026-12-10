-- Prove2me | Definitions.hex_db.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueLeft
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:43:26.731483+00:00
-- url     : https://prove2.me/theorems/dba41680-60e7-5970-819d-40f6a57b1ab5
-- title:
--   Hodge Correspondence Unique Left
-- statement:
--   Definitions and structural lemmas for Hodge Correspondence Unique Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeCorrespondenceUniqueLeft.lean

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparationStatement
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
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB MonoidalCategory
namespace GlobalTheory.HodgeSubInj
end GlobalTheory.HodgeSubInj


