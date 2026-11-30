-- Prove2me | Definitions.hex_2d.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualConditionOnLinkedSides
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualConditionOnLinkedSides
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T20:12:48.026616+00:00
-- url     : https://prove2.me/theorems/2d99d780-9e37-4620-81ab-8f0623bd5965
-- title:
--   Residual Condition On Linked Sides
-- statement:
--   Definitions and structural lemmas for Residual Condition On Linked Sides, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualConditionOnLinkedSides.lean

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise
def GlobalDatumLocalisationCondition (D : D7) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → ∀ (s : D.ntw.Sig i) k, D.host.g k ≠ D.ntw.l i → ∀ v ∈ placesOver D.host.E (D.host.g k),
    ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v →
      ∀ σ : G D.host.E D.nd.Om, Formalism.MainNotions.BlochKatoReduction.IsWild A σ → Formalism.MainNotions.BlochKatoReduction.Gen.rbar D.ntw i s σ = 1
def ValuationStabilityUnlinkedSides (D : D7) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → ∀ s : D.ntw.Sig i, ¬ SideLoc D i (D.ntw.side i s) → Formalism.MainNotions.BlochKatoReduction.Gen.ValuationStabilityAtRing D.ntw i s
end Formalism.MainNotions.N


