-- Prove2me | Definitions.hex_20.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T03:01:51.757686+00:00
-- url     : https://prove2.me/theorems/20f240ac-1231-5d6c-b92d-10cdde0aad4e
-- title:
--   Unl All Of
-- statement:
--   Definitions and structural lemmas for Unl All Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/AdmissibleLevelRestriction/UnlAllOf.lean

import Definitions.hex_b8.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_TeichNotLt
import Definitions.hex_8e.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_FlagLaws
import Definitions.hex_a1.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlOfOne
import Definitions.hex_39.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_SplitIrr
import Definitions.hex_1d.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_PotQOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.Z.Win.A4
section
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {n : ℕ}
def SafeRA (l : ℕ) [Fact l.Prime] (M : ℕ) (m : Fin n → ℤ) (r : G F Ω →* GL (Fin n) (Qbar l)) : Prop :=
  (l ∣ M ∧ UnlAll r) ∨ ∀ i j, m i ≠ m j + 1
def SafePA (l : ℕ) [Fact l.Prime] (M : ℕ) (m : Fin n → ℤ) (r : G F Ω →* GL (Fin n) (Qbar l)) : Prop :=
  (l ∣ M ∧ PotAll r) ∨ ∀ i j, m i ≠ m j + 1
example : type_of% @Keep.SafeU := @SafeRA
example : type_of% @Keep.SafeP := @SafePA
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {M : ℕ} {m : Fin n → ℤ} {r : G F Ω →* GL (Fin n) (Qbar l)}
end
end UpperTheory.V.Z.Win.A4


