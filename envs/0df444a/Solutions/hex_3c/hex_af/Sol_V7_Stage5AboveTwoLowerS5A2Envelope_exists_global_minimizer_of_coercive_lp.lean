-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.exists_global_minimizer_of_coercive_lp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:54:08.803865+00:00
-- url     : https://prove2.me/submissions/903cfac8-1e78-4428-afe2-cfd85e9cd0d8

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_33.hex_6d.Thm_V7_Stage5AboveTwoLowerResume_isCompact_lpNorm_le
attribute [local simp] O3.lpNorm_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {f : Point d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hcontinuous : Continuous f)
    (hcoercive : IsCoerciveLp p f) :
    ∃ minimizer : Point d, ∀ x, f minimizer ≤ f x := by
  obtain ⟨radius, hradius, houtside⟩ := hcoercive (f 0)
  let ball : Set (Point d) := {x | lpNorm p x ≤ radius}
  have hcompact : IsCompact ball := isCompact_lpNorm_le hp
  have hzero : (0 : Point d) ∈ ball := by
    change O3.lpNorm p (0 : Point d) ≤ radius
    rw [O3.lpNorm_zero (by linarith : 0 < p)]
    exact hradius
  obtain ⟨minimizer, hminBall, hmin⟩ :=
    hcompact.exists_isMinOn ⟨0, hzero⟩ hcontinuous.continuousOn
  refine ⟨minimizer, fun x => ?_⟩
  by_cases hx : lpNorm p x ≤ radius
  · exact hmin hx
  · exact (hmin hzero).trans (houtside x (le_of_not_ge hx))
end V7.Stage5AboveTwoLowerS5A2Envelope
