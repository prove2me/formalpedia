-- Prove2me | Definitions.hex_e9.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_AutomorphicSideWildInertia
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_AutomorphicSideWildInertia
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T21:08:11.868357+00:00
-- url     : https://prove2.me/theorems/e9a7f82d-6e80-5849-a9d7-0e5a23b4bb65
-- title:
--   Automorphic Side Wild Inertia
-- statement:
--   Definitions and structural lemmas for Automorphic Side Wild Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AutomorphicSideWildInertia.lean

import Mathlib
import Definitions.hex_2d.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualConditionOnLinkedSides
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.AutomorphicSideWildInertia
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
def ResidualIrreducibleGood (D : D7) : Prop := ResidualIrreducibleRankR D
def AdmRhoBar (D : D7) : Prop :=
  SumRepresentations.tie0 D ∧ SumRepresentations.adm2 D ∧ SumRepresentations.ArchimedeanSignatureMatching D ∧ SumRepresentations.adm5 D ∧ SumRepresentations.Conclusion41 D ∧ SumRepresentations.Conclusion42 D ∧ ArithmeticCylinders.adm3 D ∧ ArithmeticCylinders.ArchimedeanSignatureMatching D
def ResidualIrreducibleTheorem (D : D7) : Prop := AdmRhoBar D → ResidualIrreducibleGood D
def WildInertiaTrivial (D : D7) : Prop := GlobalDatumLocalisationCondition D
def AdmWild (D : D7) : Prop := SigTie D ∧ SumRepresentations.tie0 D ∧ SumRepresentations.adm2 D ∧ SumRepresentations.ArchimedeanSignatureMatching D ∧ SumRepresentations.Conclusion41 D
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal in

def WildGap (D : D7) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → ∀ s : D.ntw.Sig i, ¬ SideLoc D i (D.ntw.side i s) → ∀ k, D.host.g k ≠ D.ntw.l i →
    ∀ v ∈ placesOver D.host.E (D.host.g k), ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v →
      ∀ σ : G D.host.E D.nd.Om, Formalism.MainNotions.BlochKatoReduction.IsWild A σ → Formalism.MainNotions.BlochKatoReduction.Gen.rbar D.ntw i s σ = 1
def WildInertiaTheorem (D : D7) : Prop := AdmWild D → WildGap D → WildInertiaTrivial D
def AutomorphicSideConclusion (D : D7) (bkP : BlochKatoReduction.BK D) : Prop := BlochKatoReduction.adm1 bkP
def AutomorphicSideHypotheses (D : D7) : Prop :=
  SigTie D ∧ SumRepresentations.tie0 D ∧ SumRepresentations.adm2 D ∧ SumRepresentations.ArchimedeanSignatureMatching D ∧ SumRepresentations.Conclusion41 D ∧ SumRepresentations.CuspidalGaloisUnramified D ∧ SumRepresentations.Conclusion42 D
def AutomorphicSideOpenCase (D : D7) (bkP : BlochKatoReduction.BK D) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → ∀ s : D.ntw.Sig i, ¬ SideLoc D i (D.ntw.side i s) → BlochKatoReduction.Gen.IsotypicValuationAtRing bkP i s
def AutomorphicSideTheorem (D : D7) (bkP : BlochKatoReduction.BK D) : Prop := AutomorphicSideHypotheses D → AutomorphicSideOpenCase D bkP → AutomorphicSideConclusion D bkP
end Formalism.MainNotions.AutomorphicSideWildInertia


