-- Prove2me | Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:06:00.079157+00:00
-- url     : https://prove2.me/theorems/9709a5d0-bbea-5af9-a8ed-4bed31344497
-- title:
--   Galois Rep Unique Base Change
-- statement:
--   Definitions and structural lemmas for Galois Rep Unique Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepUniqueBaseChange.lean

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.BaseChangeConj
open Formalism.MainNotions.SumRepresentations Polynomial
end GlobalTheory.BaseChangeConj


