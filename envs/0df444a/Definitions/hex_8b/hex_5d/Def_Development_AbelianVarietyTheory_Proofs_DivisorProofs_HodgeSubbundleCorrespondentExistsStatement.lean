-- Prove2me | Definitions.hex_8b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExistsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:55:08.196694+00:00
-- url     : https://prove2.me/theorems/8b5d4d83-4b92-53dd-b551-623895941ca5
-- title:
--   Hodge Subbundle Correspondent Exists Statement
-- statement:
--   Definitions and structural lemmas for Hodge Subbundle Correspondent Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExistsStatement.lean

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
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
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.HodgeSubExists
section Affine
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
end Affine
end GlobalTheory.HodgeSubExists


