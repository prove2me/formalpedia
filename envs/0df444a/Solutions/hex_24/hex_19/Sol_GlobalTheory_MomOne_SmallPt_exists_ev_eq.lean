-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.exists_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:48.914885+00:00
-- url     : https://prove2.me/submissions/0caa966a-ef84-43fb-872b-699769c6d01a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_74.hex_83.Thm_GlobalTheory_MomOne_SmallPt_ev_zero
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (h0 : constantCoeff f = 0) (h1 : ‖coeff 1 f‖ = 1)
    {t : ℂ_[q]} (ht : ‖t‖ < 1) : ∃ a, ‖a‖ < 1 ∧ ev f a = t := by
  have hev0 : ev f 0 = 0 := by rw [ev_zero, h0]
  have hc : coeff 1 f ≠ 0 := by
    intro hc; rw [hc, norm_zero] at h1; exact zero_ne_one h1
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg _
  have hz : ‖(0 : ℂ_[q])‖ ≤ ‖t‖ := by simp [ht0]
  have hmaps : ∀ x : ℂ_[q], ‖x‖ ≤ ‖t‖ → ‖x - (coeff 1 f)⁻¹ * (ev f x - t)‖ ≤ ‖t‖ := by
    intro x hx
    have hD := norm_ev_sub hf ht hx hz
    rw [hev0, sub_zero, sub_zero] at hD
    have e : x - (coeff 1 f)⁻¹ * (ev f x - t) =
        (coeff 1 f)⁻¹ * t + -((coeff 1 f)⁻¹ * (ev f x - coeff 1 f * x)) := by
      linear_combination (-x) * inv_mul_cancel₀ hc
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_inv, h1, inv_one, one_mul]
    · rw [norm_neg, norm_mul, norm_inv, h1, inv_one, one_mul]
      exact hD.trans (mul_le_of_le_one_right ht0 (hx.trans ht.le))
  let T : Metric.closedBall (0 : ℂ_[q]) ‖t‖ → Metric.closedBall (0 : ℂ_[q]) ‖t‖ :=
    fun x => ⟨x.1 - (coeff 1 f)⁻¹ * (ev f x.1 - t), by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx := x.2
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hmaps x.1 hx⟩
  have hK : ContractingWith ‖t‖₊ T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact ht
    · have hx := x.2
      have hy := y.2
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      rw [coe_nnnorm, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      show ‖(x.1 - (coeff 1 f)⁻¹ * (ev f x.1 - t)) - (y.1 - (coeff 1 f)⁻¹ * (ev f y.1 - t))‖ ≤
        ‖t‖ * ‖x.1 - y.1‖
      have e2 : (x.1 - (coeff 1 f)⁻¹ * (ev f x.1 - t)) - (y.1 - (coeff 1 f)⁻¹ * (ev f y.1 - t)) =
          -((coeff 1 f)⁻¹ * (ev f x.1 - ev f y.1 - coeff 1 f * (x.1 - y.1))) := by
        linear_combination (-(x.1 - y.1)) * inv_mul_cancel₀ hc
      rw [e2, norm_neg, norm_mul, norm_inv, h1, inv_one, one_mul]
      exact norm_ev_sub hf ht hx hy
  have : CompleteSpace (Metric.closedBall (0 : ℂ_[q]) ‖t‖) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : ℂ_[q]) ‖t‖) := ⟨⟨0, by simp [ht0]⟩⟩
  have hfix : T (ContractingWith.fixedPoint T hK) = ContractingWith.fixedPoint T hK :=
    ContractingWith.fixedPoint_isFixedPt hK
  obtain ⟨a, haB⟩ := ContractingWith.fixedPoint T hK
  have hval := congrArg Subtype.val hfix
  refine ⟨(ContractingWith.fixedPoint T hK).1, ?_, ?_⟩
  · have hm := (ContractingWith.fixedPoint T hK).2
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans_lt ht
  · have h2 : (coeff 1 f)⁻¹ * (ev f (ContractingWith.fixedPoint T hK).1 - t) = 0 := by
      have hv : (ContractingWith.fixedPoint T hK).1 - (coeff 1 f)⁻¹ *
          (ev f (ContractingWith.fixedPoint T hK).1 - t) = (ContractingWith.fixedPoint T hK).1 := hval
      linear_combination -hv
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (inv_ne_zero hc)
    · exact sub_eq_zero.1 h3
end GlobalTheory.MomOne.SmallPt
