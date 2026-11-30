-- Prove2me | solution 1 for GlobalTheory.SimBound.glOneUnramifiedEntryNorm_eq_one_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:24.056371+00:00
-- url     : https://prove2.me/submissions/811835ff-9a65-4ef7-b1b4-79fc9853f0fb

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
import Theorems.hex_15.hex_17.Thm_GlobalTheory_SimBound_glOneUnramifiedEntryNorm_mul
import Theorems.hex_36.hex_d1.Thm_GlobalTheory_SimBound_glOneUnramifiedEntryNorm_one
import Theorems.hex_28.hex_0b.Thm_GlobalTheory_SimBound_glOneUnramifiedEntryNorm_le_one_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound
namespace GlobalTheory.SimBound
theorem _root_.solution (p : ℕ) [Fact p.Prime] {k : GL (Fin 1) (Qr p 1)}
    (hk : k ∈ GlobalTheory.LKLoc.Kint p (Q0 p) 1 1) : nu1 p k = 1 := by
  have h1 := glOneUnramifiedEntryNorm_le_one_of_integral p hk
  have h2 := glOneUnramifiedEntryNorm_le_one_of_integral p ((GlobalTheory.LKLoc.Kint p (Q0 p) 1 1).inv_mem hk)
  have h3 : nu1 p k⁻¹ * nu1 p k = 1 := by rw [← glOneUnramifiedEntryNorm_mul, inv_mul_cancel, glOneUnramifiedEntryNorm_one]
  have h0 : 0 ≤ nu1 p k⁻¹ := norm_nonneg _
  have h0' : 0 ≤ nu1 p k := norm_nonneg _
  nlinarith
end GlobalTheory.SimBound
