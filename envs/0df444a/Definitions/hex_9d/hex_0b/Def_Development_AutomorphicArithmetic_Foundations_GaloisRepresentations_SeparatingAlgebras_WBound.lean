-- Prove2me | Definitions.hex_9d.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_WBound
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_WBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:39.677835+00:00
-- url     : https://prove2.me/theorems/9d0be03a-aae7-57cb-84cf-fe127739ba40
-- title:
--   WBound
-- statement:
--   Definitions and structural lemmas for WBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/WBound.lean

import Definitions.hex_ac.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StGlob
import Definitions.hex_db.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteBasisAlgebraicForms
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompactSpaceDefiniteUnitaryInfinitePoints
import Definitions.hex_b2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUMulInfU
import Definitions.hex_dc.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_UnitaryCoordinateAlgebraDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open MeasureTheory GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen


