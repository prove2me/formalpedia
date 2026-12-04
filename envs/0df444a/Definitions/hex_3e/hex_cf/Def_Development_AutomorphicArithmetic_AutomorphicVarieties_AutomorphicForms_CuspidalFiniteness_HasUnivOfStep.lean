-- Prove2me | Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:10:17.473868+00:00
-- url     : https://prove2.me/theorems/3ecf30a6-48da-5896-9ce8-62da95e1c38a
-- title:
--   Has Univ Of Step
-- statement:
--   Definitions and structural lemmas for Has Univ Of Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/HasUnivOfStep.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Af.CuspFin
def MultiRel {ι A : Type} [Ring A] {n : ℕ} (E : ι → Fin n → Fin n → A) : Prop :=
  (∀ v, Formalism.REAL.GlRel (E v)) ∧ ∀ v v', v ≠ v' → ∀ i j k l, Commute (E v i j) (E v' k l)
def capAlg {ι A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : ι → Fin n → Fin n → A) : Subalgebra ℂ A :=
  Algebra.adjoin ℂ {z | ∃ v u, z = Formalism.REAL.qdet (E v) u}
structure IsUniv {ι T : Type} [Ring T] [Algebra ℂ T] {n : ℕ} (E : ι → Fin n → Fin n → T) : Prop where
  rel : MultiRel E
  gen : Algebra.adjoin ℂ {z | ∃ v i j, z = E v i j} = ⊤
  univ : ∀ (A : Type) [Ring A] [Algebra ℂ A] (E' : ι → Fin n → Fin n → A), MultiRel E' →
    ∃ f : T →ₐ[ℂ] A, ∀ v i j, f (E v i j) = E' v i j
  centre : Subalgebra.center ℂ T ≤ capAlg E
def HasUniv (ι : Type) (n : ℕ) : Prop :=
  ∃ (T : Type) (_ : Ring T) (_ : Algebra ℂ T) (E : ι → Fin n → Fin n → T), IsUniv E
end UpperTheory.V.Af.CuspFin


