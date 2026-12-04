-- Prove2me | Definitions.hex_48.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionAtGoodPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionAtGoodPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:21:14.142412+00:00
-- url     : https://prove2.me/theorems/481e9bd0-e9cf-572a-972a-75b4e0488348
-- title:
--   Restriction At Good Points Statement
-- statement:
--   Definitions and structural lemmas for Restriction At Good Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionAtGoodPointsStatement.lean

import Mathlib
import Definitions.hex_6b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionAtGoodPoints
import Definitions.hex_4c.hex_e4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RestPt
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module


