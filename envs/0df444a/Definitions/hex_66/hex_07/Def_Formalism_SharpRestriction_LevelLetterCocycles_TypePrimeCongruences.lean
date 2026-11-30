-- Prove2me | Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:45:38.94797+00:00
-- url     : https://prove2.me/theorems/660703ea-c253-4d11-b2b2-05bb172877f1
-- title:
--   Type Prime Congruences
-- statement:
--   Definitions and structural lemmas for Type Prime Congruences, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TypePrimeCongruences.lean

import Mathlib
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_e9.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_AutomorphicSideWildInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TypePrimeCongruences
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
def TypePrimeChoiceConclusions (D : D7) : Prop := @PairedCharacterCondition.TypePrimeChoiceLemmas D
def TypePrimeWildIdempotentChoice (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k → HG D.nd D.naut i →
  ∀ (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))), GoodR D.nd i r →
    ∀ π ∈ D.nd.Z i, TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π → PairedCharacterCondition.WildIdempotentChoice i r ρ π
def TypePrimeHypotheses (D : D7) : Prop := SumRepresentations.adm5 D ∧ SumRepresentations.Conclusion41 D ∧ AutomorphicSideWildInertia.ResidualIrreducibleGood D ∧ TypePrimeWildIdempotentChoice D
def TypePrimeConclusionsOfHypotheses (D : D7) : Prop := TypePrimeHypotheses D → TypePrimeChoiceConclusions D
end Formalism.MainNotions.TypePrimeCongruences


