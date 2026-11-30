-- Prove2me | Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:48:26.399035+00:00
-- url     : https://prove2.me/theorems/74ebfda2-e8ae-59aa-852e-f93d45f0d5da
-- title:
--   Coefficient Compatibility Of
-- statement:
--   Definitions and structural lemmas for Coefficient Compatibility Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/CoefficientCompatibilityOf.lean

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
def AbsIrreducibleDistinct (D : D7) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) : Prop :=
  ∀ x, AbsIrrDistinct (repK D.nd i r x)
end Formalism.MainNotions.N


