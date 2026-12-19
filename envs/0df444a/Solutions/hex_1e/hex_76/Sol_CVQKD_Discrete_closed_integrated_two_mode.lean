-- Prove2me | solution 1 for CVQKD.Discrete.closed_integrated_two_mode
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:50.619915+00:00
-- url     : https://prove2.me/submissions/2449c8ed-b122-4c98-b70d-abdf6dd7cf16

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_5c.hex_b6.Thm_CVQKD_Discrete_branch_roots
import Theorems.hex_e6.hex_17.Thm_CVQKD_Discrete_closed_integrated_branch
import Theorems.hex_1d.hex_53.Thm_CVQKD_Discrete_measurable_branchDensity
import Theorems.hex_62.hex_b8.Thm_CVQKD_Discrete_measurable_upperDensity
import Theorems.hex_41.hex_a8.Thm_CVQKD_Discrete_retained_facts
import Theorems.hex_c8.hex_bd.Thm_CVQKD_Discrete_upperDensity_integral

noncomputable section

section
/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

private theorem closed_sum_branches_le (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h)
    (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (U : J → ModeUnitary n) (ψ : Joint n H) (R : J → H →L[ℂ] H)
    (hR : ∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) :
    (∫⁻ y, ∑ j, branchDensity T L (U j) ψ (R j) y) ≤
      ENNReal.ofReal (Real.exp (T.exponent s)) * ∫⁻ z,
        upperDensity s T.h T.a ψ (ContinuousLinearMap.id ℂ H) z ∂volume.prod volume := by
  rw [lintegral_finsetSum _ (f := fun j => branchDensity T L (U j) ψ (R j))
    (fun j _ => measurable_branchDensity T L (U j) ψ (R j))]
  refine (Finset.sum_le_sum (fun j _ => closed_integrated_branch T hs ha L hL (U j) ψ (R j))).trans_eq ?_
  rw [← Finset.mul_sum, ← lintegral_finsetSum _
    (f := fun j => upperDensity s T.h T.a ψ (R j))
    (fun j _ => measurable_upperDensity _ _ _ ψ (R j))]
  simp_rw [sum_upperDensity ψ R hR]
end CVQKD.Discrete
end

/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, trace (Φ X) = trace X)
    (U : J → ModeUnitary n) (ψ : Joint n H) :
    Integrable (retainedDensity T L Φ U ψ) ∧
      retainedMass T L Φ U ψ ≤ Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ := by
  obtain ⟨R, hR, hsum⟩ := branch_roots Φ hp ht
  obtain ⟨hm, hn, he⟩ := retained_facts T L Φ U ψ R hR
  have hb := closed_sum_branches_le T hs ha L hL U ψ R hsum
  simp_rw [← he, upperDensity_integral hs ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hb
  have hnn : 0 ≤ᵐ[volume] retainedDensity T L Φ U ψ := Filter.Eventually.of_forall hn
  have hi : Integrable (retainedDensity T L Φ U ψ) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hb
  have hpos : 0 ≤ ∫ z, tiltedMass s T.h T.a ψ z ∂volume.prod volume :=
    integral_nonneg (fun _ => by unfold tiltedMass; positivity)
  have hc := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  unfold retainedMass twoModeForm
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ Real.pi⁻¹ ^ n by positivity)).trans_eq ?_
  rw [two_mul, pow_add]
  ring
