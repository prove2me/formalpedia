-- Prove2me | solution 1 for GlobalTheory.IntegralAtBothPrimes.den_coprime_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:50:02.56066+00:00
-- url     : https://prove2.me/submissions/e742f997-021b-4a50-9adc-4751c4072b52

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.IntegralAtBothPrimes
namespace GlobalTheory.IntegralAtBothPrimes
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (h : ‖(q : ℂ_[p])‖ ≤ 1) :
    Nat.Coprime q.den p := by
  have h1 : ‖(q : ℚ_[p])‖ ≤ 1 := by
    have := norm_algebraMap' ℂ_[p] (q : ℚ_[p])
    rw [map_ratCast] at this
    rwa [← this]
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hd
  have h2 : ‖((q.den : ℤ) : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.2 (Int.natCast_dvd_natCast.2 hd)
  have h3 : ((q.num : ℤ) : ℚ_[p]) = (q : ℚ_[p]) * ((q.den : ℤ) : ℚ_[p]) := by
    rw [Int.cast_natCast]
    exact_mod_cast (congrArg (fun x : ℚ => (x : ℚ_[p])) (Rat.mul_den_eq_num q)).symm
  have h4 : ‖((q.num : ℤ) : ℚ_[p])‖ < 1 := by
    rw [h3, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right h1 (norm_nonneg _) h2
  have h5 : p ∣ q.num.natAbs := Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h4)
  exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced h5 hd)
end GlobalTheory.IntegralAtBothPrimes
