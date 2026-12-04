-- Prove2me | Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:56:44.69459+00:00
-- url     : https://prove2.me/theorems/a85c43fb-1267-58d1-a8c3-ca3a38ff2e2a
-- title:
--   Compatible Sections Glue Homogeneous
-- statement:
--   Definitions and structural lemmas for Compatible Sections Glue Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompatibleSectionsGlueHomogeneous.lean

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
noncomputable def sat {R : Type} [CommRing R] (Q : Ideal R) (x : R) : Ideal R :=
  _root_.UpperTheory.Reformulated.B.IdealSaturationByElement.sat Q x
def V0 (W : Finset (Fin M)) (P Q : Ideal (MvPolynomial (Fin M) B)) (n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ f ∈ P, f.IsHomogeneous n → (∀ i ∈ W, ∃ m : ℕ, X i ^ m * f ∈ Q) → f ∈ Q
def V1 (W : Finset (Fin M)) (P Q : Ideal (MvPolynomial (Fin M) B)) (n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ (k : ℕ) (f : Fin M → MvPolynomial (Fin M) B),
    (∀ i ∈ W, f i ∈ P ∧ (f i).IsHomogeneous (n + k)) →
    (∀ i ∈ W, ∀ j ∈ W, ∃ m : ℕ, (X i * X j) ^ m * (X j ^ k * f i - X i ^ k * f j) ∈ Q) →
    ∃ g ∈ P, g.IsHomogeneous n ∧ ∀ i ∈ W, ∃ m : ℕ, X i ^ m * (X i ^ k * g - f i) ∈ Q
section Extension
variable {W : Finset (Fin M)} {P P' Q : Ideal (MvPolynomial (Fin M) B)} {n₀ : ℕ}
end Extension
section Steps
variable {W : Finset (Fin M)} {P P' Q : Ideal (MvPolynomial (Fin M) B)} {n₀ : ℕ}
end Steps
section Base
variable {P Q : Ideal (MvPolynomial (Fin M) B)}
end Base
section Main
variable {P Q : Ideal (MvPolynomial (Fin M) B)}
end Main
end GlobalTheory.CompanionTheory.GE.SerreVan


