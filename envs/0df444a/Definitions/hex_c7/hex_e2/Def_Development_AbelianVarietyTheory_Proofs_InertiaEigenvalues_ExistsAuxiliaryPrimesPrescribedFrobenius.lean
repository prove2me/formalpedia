-- Prove2me | Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:29:11.350548+00:00
-- url     : https://prove2.me/theorems/c7e2dad8-60b2-5026-9ab9-1a1de47bfb23
-- title:
--   Exists Auxiliary Primes Prescribed Frobenius
-- statement:
--   Definitions and structural lemmas for Exists Auxiliary Primes Prescribed Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAuxiliaryPrimesPrescribedFrobenius.lean

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open scoped Pointwise
namespace GlobalTheory.ChosenPrimes
section General
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (F Ω) in

def rootFix (n : ℕ) : Subgroup (G F Ω) where
  carrier := {g | ∀ ζ : Ω, ζ ^ n = 1 → g ζ = ζ}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb ζ h => by
    show a (b ζ) = ζ
    rw [hb ζ h, ha ζ h]
  inv_mem' := fun {a} ha ζ h => by
    apply a.injective
    rw [ha ζ h]
    exact a.apply_symm_apply ζ
end General
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
def Pick (N : NData D.R D.host D.what₂) (V : Subgroup (GE N)) (g : GE N) (T : Set (PlE D.host)) (P : PlE D.host) : Prop :=
  (∀ v, Over P v → v ∉ T ∧ v.asIdeal.inertiaDeg ℤ = 1) ∧
    ∀ σ : GE N, IsFrob (N.plOm.1 P) (normV P) σ → ∃ k : GE N, k * σ * k⁻¹ * g⁻¹ ∈ V
variable (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
end GlobalTheory.ChosenPrimes


