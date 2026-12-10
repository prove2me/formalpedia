-- Prove2me | Definitions.hex_0a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:59:10.567611+00:00
-- url     : https://prove2.me/theorems/0a46243c-1247-5611-965b-58604bff9d1a
-- title:
--   Hodge Subbundle Correspondent Exists
-- statement:
--   Definitions and structural lemmas for Hodge Subbundle Correspondent Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExists.lean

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


