-- Prove2me | solution 1 for CVQKD.Energy.ballEffect_high_energy
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:10.070301+00:00
-- url     : https://prove2.me/submissions/bfc40f9f-e5d1-4315-b8e7-550bb3ce9e4f

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Theorems.hex_1d.hex_fe.Thm_CVQKD_Energy_ballEffect_inner
import Theorems.hex_4a.hex_a0.Thm_CVQKD_Energy_ballEffect_positive
import Theorems.hex_86.hex_b2.Thm_CVQKD_Energy_integral_ball_opticalCoeff_inner_opticalMeasure
import Theorems.hex_be.hex_78.Thm_CVQKD_Energy_photonBallTail_antitone
import Theorems.hex_34.hex_37.Thm_CVQKD_Energy_photonComplement_adjoint
import Theorems.hex_9c.hex_22.Thm_CVQKD_Energy_photonCutoff_apply

noncomputable section

section
/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

private theorem ballEffect_occupation_matrix {R : ℝ} (hR : 0 ≤ R) (d e : Occupation M) :
    inner ℂ (occupationKet e) (ballEffect M R (occupationKet d)) =
      if d = e then (photonBallTail (Fintype.card M) d.degree R : ℂ) else 0 := by
  calc
    _ = ∫ α in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e
        ∂opticalMeasure M := by
      rw [ballEffect_inner hR]
      apply integral_congr_ae
      filter_upwards with α
      simp only [occupationKet_inner_vector, opticalCoherent_apply,
        opticalCoherent_inner_occupationKet, mul_comm]
    _ = _ := integral_ball_opticalCoeff_inner_opticalMeasure d e R

private theorem ballEffect_occupationKet {R : ℝ} (hR : 0 ≤ R) (d : Occupation M) :
    ballEffect M R (occupationKet d) =
      (photonBallTail (Fintype.card M) d.degree R : ℂ) • occupationKet d := by
  apply lp.ext
  funext e
  rw [← occupationKet_inner_vector, ballEffect_occupation_matrix hR]
  simp only [lp.coeFn_smul, Pi.smul_apply, occupationKet_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, eq_comm]

/-- The actual effect on every full-Fock vector, not only finite sums. -/
private theorem ballEffect_apply {R : ℝ} (hR : 0 ≤ R) (v : Space M) (d : Occupation M) :
    ballEffect M R v d = (photonBallTail (Fintype.card M) d.degree R : ℂ) * v d := by
  rw [← occupationKet_inner_vector,
    ← (ballEffect_positive hR).inner_left_eq_inner_right,
    ballEffect_occupationKet hR, inner_smul_left,
    occupationKet_inner_vector, Complex.conj_ofReal]

private theorem highBallDifference_apply (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (v : Space M) (d : Occupation M) :
    ((photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) -
      sandwich (1 - photonCutoff M K) (ballEffect M R) : Space M →L[ℂ] Space M) v) d =
      if d.degree ≤ K then 0 else
        ((photonBallTail (Fintype.card M) (K + 1) R -
          photonBallTail (Fintype.card M) d.degree R : ℝ) : ℂ) * v d := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, sandwich, photonComplement_adjoint, comp_apply,
    ballEffect_apply hR, photonCutoff_apply, Complex.real_smul]
  by_cases hd : d.degree ≤ K <;> simp only [hd, if_true, if_false, sub_self, sub_zero,
    mul_zero, Complex.ofReal_sub]
  ring
end CVQKD.Energy
end

/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

theorem solution (K : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    sandwich (1 - photonCutoff M K) (ballEffect M R) ≤
      photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  have hP : IsSelfAdjoint (1 - photonCutoff M K) :=
    photonComplement_adjoint K
  refine ⟨((show IsSelfAdjoint (photonBallTail (Fintype.card M) (K + 1) R) from rfl).smul hP).sub
    (sandwich_positive (1 - photonCutoff M K) (ballEffect_positive hR)).isSelfAdjoint, ?_⟩
  intro v
  change 0 ≤ (inner ℂ
    ((photonBallTail (Fintype.card M) (K + 1) R • (1 - photonCutoff M K) -
      sandwich (1 - photonCutoff M K) (ballEffect M R) : Space M →L[ℂ] Space M) v) v).re
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_nonneg
  intro d
  rw [highBallDifference_apply K hR]
  by_cases hd : d.degree ≤ K
  · simp only [if_pos hd, inner_zero_left, Complex.zero_re, le_refl]
  · rw [if_neg hd]
    have hc : 0 ≤ photonBallTail (Fintype.card M) (K + 1) R -
        photonBallTail (Fintype.card M) d.degree R :=
      sub_nonneg.mpr (photonBallTail_antitone (Fintype.card_pos_iff.mpr inferInstance) hR
        (show K + 1 ≤ d.degree by omega))
    have hi (c : ℝ) (z : ℂ) : (inner ℂ ((c : ℂ) * z) z).re = c * ‖z‖ ^ 2 := by
      change (inner ℂ ((c : ℂ) • z) z).re = _
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      change ((c : ℂ) * (‖z‖ : ℂ) ^ 2).re = c * ‖z‖ ^ 2
      norm_cast
    rw [hi]
    exact mul_nonneg hc (sq_nonneg _)
