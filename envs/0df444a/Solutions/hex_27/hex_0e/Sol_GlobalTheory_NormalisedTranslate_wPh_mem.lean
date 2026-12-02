-- Prove2me | solution 1 for GlobalTheory.NormalisedTranslate.wPh_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:09:22.986189+00:00
-- url     : https://prove2.me/submissions/67e506a5-7627-4008-8ef0-0b1b90b21023

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Theorems.hex_7b.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_self_int
import Theorems.hex_ac.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_sqrt_d_pos
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_78.hex_6d.Thm_Formalism_MainNotions_UnusedSlot33_HK_sqrt_d_pos
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_GalThetaSign_wPh_eq
import Theorems.hex_fd.hex_54.Thm_GlobalTheory_GalTheta_Hf_nsmul_left
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_GalTheta_Hf_nsmul_right
import Theorems.hex_2e.hex_70.Thm_GlobalTheory_ThetaAlgebraic_exp_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.NormalisedTranslate
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace GlobalTheory.NormalisedTranslate
theorem _root_.solution {D : D7} (T : Tor D) {N N' : ℕ} {La' : AddSubgroup (VC D N N')} (hI : IO.HfInt T La')
    {p k : ℕ} (hp : p.Prime) {x : VC D N N'} (hx : p ^ k • x ∈ La') : wPh D T p x ∈ Qbar := by
  obtain ⟨m, hm, -⟩ := IO.self_int T hI hx
  have hs := IO.sqrt_d_pos D
  rw [GlobalTheory.GalTheta.Hf_nsmul_left, GlobalTheory.GalTheta.Hf_nsmul_right, ← mul_assoc, ← Nat.cast_mul,
    ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at hm
  have hq : (p : ℝ) ^ (2 * k) * qH D T x = (m : ℝ) := by
    unfold qH
    push_cast at hm
    field_simp at hm
    rw [mul_comm 2 k, pow_mul]
    linear_combination hm / 2
  by_cases h2 : p = 2
  · unfold wPh
    rw [if_pos h2]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : qH D T x = (((m : ℚ) / (p : ℚ) ^ (2 * k) : ℚ) : ℝ) := by
      push_cast
      rw [← hq]
      field_simp
    rw [e, Complex.ofReal_ratCast]
    exact GlobalTheory.ThetaAlgebraic.exp_rat_mem _
  · rw [GlobalTheory.GalThetaSign.wPh_eq D T x hp h2 hq]
    exact zpow_mem (neg_mem (one_mem _)) _
end GlobalTheory.NormalisedTranslate
