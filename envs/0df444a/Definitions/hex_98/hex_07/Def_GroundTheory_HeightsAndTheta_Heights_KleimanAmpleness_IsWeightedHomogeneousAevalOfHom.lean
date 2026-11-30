-- Prove2me | Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:10.497465+00:00
-- url     : https://prove2.me/theorems/9807124e-fc0c-5977-b81e-129337c770d9
-- title:
--   Is Weighted Homogeneous Aeval Of Hom
-- statement:
--   Definitions and structural lemmas for Is Weighted Homogeneous Aeval Of Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
section General
end General
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
section Flat
variable (R : Type*) [CommRing R]
def segreFlatVal : (Σ k, segreIdx ι k) → MRing ι R
  | ⟨Sum.inl _, c⟩ => ∏ k, X ⟨k, c k⟩
  | ⟨Sum.inr k, i⟩ => X ⟨k, i⟩
def segreFlat : MRing (segreIdx ι) R →ₐ[R] MRing ι R :=
  aeval (segreFlatVal ι R)
def segreTDeg : (Σ k, segreIdx ι k) → ℕ
  | ⟨Sum.inl _, _⟩ => 1
  | ⟨Sum.inr _, _⟩ => 0
variable {ι R}
def segreDegMap : (Unit ⊕ K → ℕ) →+ (K → ℕ) where
  toFun M k := M (Sum.inr k) + M (Sum.inl ())
  map_zero' := by funext k; simp
  map_add' M N := by funext k; simp only [Pi.add_apply]; ring
end Flat
section Field
variable (F : Type*) [Field F]
variable {ι}
end Field
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


