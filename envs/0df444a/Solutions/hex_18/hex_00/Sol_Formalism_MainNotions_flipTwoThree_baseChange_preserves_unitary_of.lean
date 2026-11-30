-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:10:46.108972+00:00
-- url     : https://prove2.me/submissions/674234cd-a275-4b4c-b724-5e4570eb2f0c

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_00.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_b_one_le_f
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_85.hex_df.Thm_Formalism_HermitianLattices_TraceIntegrality_moduli_arithmetic_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (C₀ : ℝ) (h2 : 2 ≤ C₀) (Cn : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), MsCount D C₀ → Conclusion1 D Cn C x := by
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.moduli_arithmetic_bound C₀ (by linarith)
  refine ⟨2 * max C 0, fun D x hM u b L b' Sc eta hN hT => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  have hNum := numbers_of_nums 1 le_rfl (by have := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1; linarith) hN
  have hb0 : 0 < b := hN.1
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 : 1 ≤ D.host.v := hNum.one_le_v
  set lT := Real.log (Tu D u) with hlT
  set lg := Real.log ((D.host.g 0 : ℝ) * D.host.g 1) with hlg
  have hlT0 : 0 ≤ lT := hNum.logT_nonneg
  have hlg0 : 0 ≤ lg := hNum.logg_nonneg
  have hT1 : (1 : ℝ) ≤ (Tu D u : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.one_lt.le
  have hxb : b ≤ x * b := by nlinarith
  have hxbv : x * b ≤ x * b * D.host.v := le_mul_of_one_le_right (by positivity) hv1
  have hNle : (D.R.N D.R.m : ℝ) ≤ x * b * D.host.v := by
    have h1 := hNum.lin
    have h0 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by positivity
    have : (D.R.N D.R.m : ℝ) ≤ (D.R.N D.R.m : ℝ) * L := le_mul_of_one_le_right h0 hL1
    linarith
  have hlogn : ∀ n : ℕ, 1 ≤ n → n ≤ D.R.N D.R.m → Real.log n ≤ L := fun n h1 h2 => by
    refine le_trans (Real.log_le_log (by exact_mod_cast h1) ?_) hNum.log_av
    have : (n : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast h2
    linarith
  have hf1 : 1 ≤ D.R.f := b_one_le_f D
  have hfN : D.R.f ≤ D.R.N D.R.m := by
    have := D.R.f_le_k
    unfold Ranks.f Ranks.n Ranks.N
    omega
  have hlv : Real.log D.host.v ≤ L := by
    refine le_trans (Real.log_le_log (by linarith) ?_) hNum.log_av
    have : (1 : ℝ) ≤ x * b := by nlinarith
    exact le_mul_of_one_le_left (by linarith) this
  have step : ∀ (n : ℕ) (logh : ℝ), 1 ≤ n → n ≤ D.R.N D.R.m → logh ≤ msBound D u C₀ n →
      logh ≤ 2 * max C 0 * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * (L + lT + lg) := by
    intro n logh hn1 hnN hh
    have hfn : (0 : ℝ) ≤ (D.R.f : ℝ) * (n : ℝ) ^ 2 := by positivity
    have key := hC D.R.f n D.host.v (Tu D u) L (lT + lg) _ logh hf1 hn1 hv1 hT1 hL1 (by linarith)
      (hlogn _ hf1 hfN) (hlogn _ hn1 hnN) hlv rfl (by
        refine le_trans hh ?_
        unfold msBound
        have e1 : 2 * (D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg) ≤
            (D.R.f : ℝ) * n * lT + C₀ * D.R.f * (n : ℝ) ^ 2 * (lT + lg) := by
          have a1 : 0 ≤ (D.R.f : ℝ) * n * lT := by positivity
          have a2 : 2 * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg)) ≤ C₀ * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          linarith
        linarith)
    refine le_trans key ?_
    have hn2 : (n : ℝ) ^ 2 ≤ (D.R.N D.R.m : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast hnN
      exact pow_le_pow_left₀ (by positivity) this 2
    have hCp : C ≤ max C 0 := le_max_left _ _
    have hCp0 : 0 ≤ max C 0 := le_max_right _ _
    generalize max C 0 = Cp at hCp hCp0
    calc C * D.R.f * (n : ℝ) ^ 2 * (L + lT + (lT + lg))
        = C * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (L + lT + (lT + lg))) := by ring
      _ ≤ Cp * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (L + lT + (lT + lg))) :=
          mul_le_mul_of_nonneg_right hCp (by positivity)
      _ ≤ Cp * ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * (2 * (L + lT + lg))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCp0
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by positivity)) (by linarith) (by positivity)
            (by positivity)
      _ = 2 * Cp * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * (L + lT + lg) := by ring
  obtain ⟨m1, m2⟩ := hM u hT
  have hk := D.R.m_add_three_le_k
  refine ⟨fun i hi => step _ _ ?_ ?_ (m1 i hi), step _ _ ?_ (Nat.sub_le _ _) m2⟩
  · unfold Ranks.N; omega
  · unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  · unfold Ranks.N; omega
end Formalism.MainNotions.flipTwoThree
