-- Prove2me | Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
-- name    : GroundTheory_LocalFields_FormalGroups_OverUnramified
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:38.102132+00:00
-- url     : https://prove2.me/theorems/01003439-b5e8-5923-ba0f-8f77388c5e2a
-- title:
--   Over Unramified
-- statement:
--   Definitions and structural lemmas for Over Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
theorem powerSeries_constantCoeff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
theorem pair_eq_substEach {R : Type*} [CommRing R] (k : PowerSeries R) :
    (![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) k,
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) k] : Fin 2 → MvPowerSeries (Fin 2) R) =
      substEach k := by
  funext i
  fin_cases i <;> rfl
namespace Hom
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {F G : FormalGroup R}
noncomputable def map (h : Hom F G) : Hom (F.map φ) (G.map φ) where
  toPowerSeries := PowerSeries.map φ h.toPowerSeries
  constantCoeff_eq_zero := by
    rw [powerSeries_constantCoeff_map, h.constantCoeff_eq_zero, map_zero]
  map_add := by
    have := congrArg (MvPowerSeries.map φ) h.map_add
    rw [pair_eq_substEach, PowerSeries.map_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
      MvPowerSeries.map_subst (hasSubst_substEach h.constantCoeff_eq_zero)] at this
    rw [pair_eq_substEach, FormalGroup.map_toPowerSeries, FormalGroup.map_toPowerSeries, this]
    congr 1
    funext i
    exact map_substEach φ _ i
end Hom
section Fixed
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (σ : B →ₐ[A] B)
end Fixed
section Hypotheses
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  (σ : B →ₐ[A] B)
variable (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ
end Hypotheses
section Main
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
  {π : A} (hπ : Irreducible π) (u : Aˣ) {f g : PowerSeries A}
  (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries (u * π) g)
include hunr hσ hπ hf hg
end Main
end GroundTheory.LocalField.FormalGroup


