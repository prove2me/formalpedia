-- Prove2me | Definitions.hex_07.hex_69.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftExponentAdmissibleColsRowsOfCrystalline
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_LiftExponentAdmissibleColsRowsOfCrystalline
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:55.513398+00:00
-- url     : https://prove2.me/theorems/0769e0d4-6caf-5545-988c-94b39d92c55a
-- title:
--   Lift Exponent Admissible Cols Rows Of Crystalline
-- statement:
--   Definitions and structural lemmas for Lift Exponent Admissible Cols Rows Of Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LiftExponentAdmissibleColsRowsOfCrystalline.lean

import Mathlib
import Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftColumnRowSetup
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
open Module GlobalTheory.LiftExpSplit
namespace UpperTheory.N
variable {D : D7}
end UpperTheory.N
end


