-- Prove2me | Definitions.hex_f3.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsSplitAtOfDecompositionLeRestrictionRange
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsSplitAtOfDecompositionLeRestrictionRange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T10:46:48.799795+00:00
-- url     : https://prove2.me/theorems/f30ad4a6-04a6-5431-b794-01a574ae503d
-- title:
--   Is Split At Of Decomposition Le Restriction Range
-- statement:
--   Definitions and structural lemmas for Is Split At Of Decomposition Le Restriction Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsSplitAtOfDecompositionLeRestrictionRange.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC UpperTheory.V
open UpperTheory.V.W (Plc Lp resP)
open scoped Pointwise
section SlopeTestRemainingChoices
variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Field Ω] [Algebra F E] [Algebra F Ω] [Algebra E Ω]
  [IsScalarTower F E Ω]
end SlopeTestRemainingChoices


