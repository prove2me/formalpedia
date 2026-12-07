-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShimStep.th_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:18.691806+00:00
-- url     : https://prove2.me/submissions/f3cf50c3-8505-451a-abec-e2b3f747e006

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep
namespace GlobalTheory.CompanionTheory.ShimStep
theorem _root_.solution {C : ℝ} {ν : ℕ} (hν : ν ≤ 1) {z : ℍ} (h1 : 1 ≤ Ht z) (h2 : z.im⁻¹ ≤ Ht z)
    {x : ℝ} (hx : x ≤ C * z.im ^ (-((ν : ℝ) + 1) / 2)) : x ≤ |C| * Ht z := by
  have hy := z.im_pos
  have hp : z.im ^ (-((ν : ℝ) + 1) / 2) ≤ Ht z := by
    have hν' : (ν : ℝ) ≤ 1 := by exact_mod_cast hν
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    have e : -((ν : ℝ) + 1) / 2 = -(((ν : ℝ) + 1) / 2) := by ring
    rw [e, Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
    calc z.im⁻¹ ^ (((ν : ℝ) + 1) / 2) ≤ Ht z ^ (((ν : ℝ) + 1) / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ ≤ Ht z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = Ht z := Real.rpow_one _
  have hp0 : 0 ≤ z.im ^ (-((ν : ℝ) + 1) / 2) := Real.rpow_nonneg hy.le _
  calc x ≤ C * z.im ^ (-((ν : ℝ) + 1) / 2) := hx
    _ ≤ |C| * z.im ^ (-((ν : ℝ) + 1) / 2) := mul_le_mul_of_nonneg_right (le_abs_self C) hp0
    _ ≤ |C| * Ht z := mul_le_mul_of_nonneg_left hp (abs_nonneg C)
end GlobalTheory.CompanionTheory.ShimStep
