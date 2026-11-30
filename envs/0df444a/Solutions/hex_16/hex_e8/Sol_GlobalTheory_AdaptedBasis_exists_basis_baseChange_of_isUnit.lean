-- Prove2me | solution 1 for GlobalTheory.AdaptedBasis.exists_basis_baseChange_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:21.150967+00:00
-- url     : https://prove2.me/submissions/aa0b63bf-49f7-42a8-bdf2-58583886403b

import Mathlib
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.AdaptedBasis
namespace GlobalTheory.AdaptedBasis
theorem _root_.solution (R : Type) [CommRing R] (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] (g : ℕ) (q : PrimeSpectrum R)
    (hq : Module.rankAtStalk P q = g) :
    ∃ r : R, r ∈ q.asIdeal.primeCompl ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' r) → Nonempty (Module.Basis (Fin g) R' (R' ⊗[R] P)) := by
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective _ _
  haveI : Module.Free (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl P) :=
    Module.mem_freeLocus.1 (by rw [Module.freeLocus_eq_univ]; trivial)
  have hr : Module.finrank (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl P) = g := hq
  obtain ⟨r, hr', b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    q.asIdeal.primeCompl (LocalizedModule.mkLinearMap q.asIdeal.primeCompl P)
    (Localization.AtPrime q.asIdeal) (Module.finBasisOfFinrankEq _ _ hr)
  refine ⟨r, hr', fun R' _ _ hu => ?_⟩
  letI : Algebra (Localization.Away r) R' := (IsLocalization.Away.lift r hu).toAlgebra
  haveI : IsScalarTower R (Localization.Away r) R' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r hu x).symm
  let b₁ := b'.map (LocalizedModule.equivTensorProduct (Submonoid.powers r) P)
  exact ⟨(b₁.baseChange R').map
    (AlgebraTensorModule.cancelBaseChange R (Localization.Away r) R' R' P)⟩
end GlobalTheory.AdaptedBasis
