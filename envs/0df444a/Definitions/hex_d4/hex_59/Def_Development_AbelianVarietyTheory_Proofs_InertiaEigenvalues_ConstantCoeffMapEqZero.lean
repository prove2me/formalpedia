-- Prove2me | Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:16:21.487182+00:00
-- url     : https://prove2.me/theorems/d4597ae4-af9a-5564-bc56-1977df4c22b9
-- title:
--   Constant Coeff Map Eq Zero
-- statement:
--   Definitions and structural lemmas for Constant Coeff Map Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
theorem existsUnique_eigen (hπ : Irreducible π) {f : PowerSeries A} (hf : IsLubinTateSeries π f)
    {σ : Type*} [Finite σ] {ℓ : MvPowerSeries σ K} (hℓ : constantCoeff ℓ = 0) :
    ∃! φ : MvPowerSeries σ K, (2 : ℕ∞) ≤ order (φ - ℓ) ∧
      PowerSeries.subst φ (PowerSeries.C (algebraMap A K π) * PowerSeries.X) =
        subst (substEach (PowerSeries.map (algebraMap A K) f)) φ := by
  have h0 : algebraMap A K π ≠ 0 := by simpa using hπ.ne_zero
  refine existsUnique_of_dvd_defect (π := algebraMap A K π) (by simp) (by simp) ?_ ?_
    (fun x hx => (mul_eq_zero.1 hx).resolve_left h0) (fun n hn => ?_)
    (fun _ _ => (IsUnit.mk0 _ h0).dvd) hℓ
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf.constantCoeff_eq_zero, map_zero]
  · rw [PowerSeries.coeff_map, hf.coeff_one]
  · simpa using (isUnit_one_sub_pow hπ hn).map (algebraMap A K)
noncomputable def log (hπ : Irreducible π) {f : PowerSeries A} (hf : IsLubinTateSeries π f) :
    PowerSeries K :=
  (existsUnique_eigen K hπ hf (σ := Unit) (ℓ := (PowerSeries.X : PowerSeries K))
    PowerSeries.constantCoeff_X).exists.choose
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
section
variable [Finite (IsLocalRing.ResidueField A)]
end
end GlobalTheory.LTLog


