-- Prove2me | Definitions.hex_a1.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KArith
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KArith
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:55:11.506125+00:00
-- url     : https://prove2.me/theorems/a12d221f-1ee8-5c16-be79-6238fa9d1c23
-- title:
--   KArith
-- statement:
--   Definitions and structural lemmas for KArith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PublishedTheorems/KArith.lean

import Definitions.hex_34.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.KL
open scoped TensorProduct
namespace UpperTheory.V.Published
def KFinGen : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (M : Plus (𝓞 L)) (k : ℕ), Group.FG (M.K (k + 1))
def KBorelRank : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (M : Plus (𝓞 L)) (k : ℕ),
    Module.finrank ℤ (Additive (M.K (k + 2))) =
      if (k + 2) % 4 = 1 then nrRealPlaces L + nrComplexPlaces L else if (k + 2) % 4 = 3 then nrComplexPlaces L else 0
def KFiniteField : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (M : Plus F) (i : ℕ),
    Subsingleton (M.K (2 * i + 2)) ∧ Nonempty (M.K (2 * i + 1) ≃* Multiplicative (ZMod (Nat.card F ^ (i + 1) - 1)))
def KLocalisation : Prop :=
  ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (a : R), a ≠ 0 →
    ∀ (M : Plus R) (M' : Plus (Localization.Away a))
      (Mv : ∀ v : {v : HeightOneSpectrum R // a ∈ v.asIdeal}, Plus (R ⧸ v.1.asIdeal)) (k : ℕ),
      ∃ (α : M.K (k + 2) →* M'.K (k + 2)) (δ : M'.K (k + 2) →* ∀ v, (Mv v).K (k + 1)), α.range = δ.ker
def KDwyerFriedlander : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (D : LData L Ω l), IsTotallyComplex L → (l = 2 → IsSquare (-1 : L)) →
    ∀ (M : Plus (𝓞 L)) (i : ℕ),
      ∃ p : ℤ_[l] ⊗[ℤ] Additive (M.K (2 * i + 2)) →ₗ[ℤ_[l]] H2 (zlTw D ((i : ℤ) + 2)), Function.Surjective p
end UpperTheory.V.Published
end


