-- Prove2me | Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_SafeUGap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_SafeUGap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:38:04.805651+00:00
-- url     : https://prove2.me/theorems/b83f79a8-6393-5053-a45d-463d0e1ce37c
-- title:
--   Safe UGap
-- statement:
--   Definitions and structural lemmas for Safe UGap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/SafeUGap.lean

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af
namespace UpperTheory.V.Keep
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {n : ℕ}
def SafeU (l : ℕ) [Fact l.Prime] (M : ℕ) (m : Fin n → ℤ) (_r : G F Ω →* GL (Fin n) (Qbar l)) : Prop := l ∣ M ∨ ∀ i j, m i ≠ m j + 1
def SafeP (l : ℕ) [Fact l.Prime] (M : ℕ) (m : Fin n → ℤ) (_r : G F Ω →* GL (Fin n) (Qbar l)) : Prop := l ∣ M ∨ ∀ i j, m i ≠ m j + 1
def OddU (l : ℕ) [Fact l.Prime] (_r : G F Ω →* GL (Fin n) (Qbar l)) : Prop := Odd n
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {M : ℕ} {m : Fin n → ℤ} {r : G F Ω →* GL (Fin n) (Qbar l)}
end UpperTheory.V.Keep


