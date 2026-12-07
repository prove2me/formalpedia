-- Prove2me | Definitions.hex_af.hex_b8.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowGlue
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_RowGlue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:51.263682+00:00
-- url     : https://prove2.me/theorems/afb8cf35-f2b1-5f62-8dd0-66cd7997b805
-- title:
--   Row Glue
-- statement:
--   Definitions and structural lemmas for Row Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/RowGlue.lean

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Definitions.hex_44.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConditionsEveryLocalisation
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersFamilyConstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace UpperTheory.N
variable {D : D7}
end UpperTheory.N
end


