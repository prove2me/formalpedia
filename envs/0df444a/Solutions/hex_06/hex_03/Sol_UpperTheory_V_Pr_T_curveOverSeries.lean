-- Prove2me | solution 1 for UpperTheory.V.Pr.T.curveOverSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:41:43.915173+00:00
-- url     : https://prove2.me/submissions/50f42fdb-2545-4224-8f76-3a8b2ab6e90e

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_StalkGenericPointSpecializesOfSpecializes
import Definitions.hex_aa.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveOverSeries
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_75.hex_bb.Thm_GlobalTheory_FormalIsogeny_finite_of_finite_quotient_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_40.hex_29.Thm_GlobalTheory_exists_algHom_powerSeries_apply_X_of_isAdicComplete
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal



set_option autoImplicit false
open Polynomial Matrix
open IsLocalRing
namespace UpperTheory.V.Pr.T
theorem _root_.solution :
    ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Finite (IsLocalRing.ResidueField R)]
      (p : ℕ) [Fact p.Prime] [CharP R p], ringKrullDim R = 1 →
      ∃ f : PowerSeries (ZMod p) →+* R, Function.Injective f ∧ IsLocalHom f ∧ f.Finite := by
  intro R _ _ _ _ _ _ p _ _ hdim
  have hKle : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, hdim]
    rfl
  have hm : maximalIdeal R ≠ ⊥ := by
    intro h
    have h0 := ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    rw [hdim] at h0
    exact one_ne_zero h0
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨ev, hev⟩ := GlobalTheory.exists_algHom_powerSeries_apply_X_of_isAdicComplete (maximalIdeal R) hπm
  let f : PowerSeries (ZMod p) →+* R :=
    ev.toRingHom.comp (PowerSeries.map (ZMod.castHom (dvd_refl p) R))
  have hfX : f PowerSeries.X = π := by
    simp [f, hev]
  have hunit : ∀ g : PowerSeries (ZMod p), PowerSeries.constantCoeff g ≠ 0 → IsUnit g := by
    intro g hg
    exact (PowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hg)
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hne
    have hu := hunit _ (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hne)
    have hfg := congrArg f (PowerSeries.X_pow_order_mul_divXPowOrder (f := g))
    rw [map_mul, map_pow, hfX, hg] at hfg
    have := (hu.map f).ne_zero
    exact (mul_ne_zero (pow_ne_zero _ hπ0) this) hfg
  · refine ⟨fun g hg => ?_⟩
    by_contra hng
    have hc : PowerSeries.constantCoeff g = 0 := by
      by_contra hc
      exact hng (hunit g hc)
    obtain ⟨h, rfl⟩ := (PowerSeries.X_dvd_iff).mpr hc
    rw [map_mul, hfX] at hg
    exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ hπm) hg
  · letI : Algebra (PowerSeries (ZMod p)) R := f.toAlgebra
    have hmap : Ideal.map (algebraMap (PowerSeries (ZMod p)) R)
        (Ideal.span {PowerSeries.X}) = Ideal.span {π} := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) hfX
    have hrad : maximalIdeal R ≤ (Ideal.span {π}).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨hJP, hP⟩ => ?_
      have hPne : P ≠ ⊥ := by
        intro hP0
        have hπP : π ∈ P := hJP (Ideal.subset_span rfl)
        rw [hP0] at hπP
        exact hπ0 ((Submodule.mem_bot R).mp hπP)
      exact (IsLocalRing.eq_maximalIdeal (hP.isMaximal_of_ne_bot hPne)).ge
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal R))
    have hres : Finite (R ⧸ maximalIdeal R) :=
      ‹Finite (IsLocalRing.ResidueField R)›
    have hpow : Finite (R ⧸ maximalIdeal R ^ n) :=
      Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
    have hquot : Finite (R ⧸ Ideal.span {π}) :=
      Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn)
    have hH : IsHausdorff (Ideal.span {π}) R := by
      refine ⟨fun x hx => IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := maximalIdeal R)) x
        fun k => ?_⟩
      refine SModEq.mono ?_ (hx k)
      exact Submodule.smul_mono_left (Ideal.pow_right_mono (Ideal.span_singleton_le_iff_mem _ |>.mpr hπm) k)
    haveI : IsHausdorff (Ideal.map (algebraMap (PowerSeries (ZMod p)) R)
        (Ideal.span {PowerSeries.X})) R := hmap ▸ hH
    haveI : Module.Finite (PowerSeries (ZMod p)) (R ⧸ Ideal.map
        (algebraMap (PowerSeries (ZMod p)) R) (Ideal.span {PowerSeries.X})) := by
      rw [hmap]
      exact Module.Finite.of_finite
    exact GlobalTheory.FormalIsogeny.finite_of_finite_quotient_map (Ideal.span {PowerSeries.X})
end UpperTheory.V.Pr.T
