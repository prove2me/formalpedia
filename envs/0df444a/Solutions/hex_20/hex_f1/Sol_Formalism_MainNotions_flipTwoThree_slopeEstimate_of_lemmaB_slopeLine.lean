-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.slopeEstimate_of_lemmaB_slopeLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:32.807806+00:00
-- url     : https://prove2.me/submissions/be8fc00c-7289-43b8-8721-31552a530393

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_b3.hex_84.Thm_Formalism_MainNotions_flipTwoThree_supB_nonneg
import Theorems.hex_31.hex_d6.Thm_Formalism_MainNotions_flipTwoThree_jetF_nonneg
import Theorems.hex_e7.hex_48.Thm_Formalism_MainNotions_flipTwoThree_prod_om_pow_pos
import Theorems.hex_eb.hex_7d.Thm_Formalism_MainNotions_flipTwoThree_opNormSq_eq_of_integral_weight
import Theorems.hex_a8.hex_9c.Thm_Formalism_MainNotions_flipTwoThree_abs_le_exp_log
import Theorems.hex_3b.hex_35.Thm_Formalism_MainNotions_flipTwoThree_blockB_le
import Theorems.hex_5e.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_opNormSq_le_of_not_integral_weight
import Theorems.hex_d7.hex_c9.Thm_Formalism_MainNotions_flipTwoThree_ranks_facts
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_flipTwoThree_arith_log_constant_combination
import Theorems.hex_17.hex_af.Thm_Formalism_MainNotions_flipTwoThree_log_opNorm_sup_bound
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
theorem _root_.solution (Cn Cd C1 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x Cth : ℝ),
    ThetaSupremumBound D → JetInt D → adm2 D Cn Cth x → Conclusion1 D Cn C1 x → Conclusion2 D Cn Cd C x := by
  obtain ⟨C, hC⟩ := log_opNorm_sup_bound Cn
  refine ⟨max C 0 + 2 * max C1 0 + 2 * |Cd|,
    fun D x Cth hS hJ h2 h1 u b L b' Sc eta hN hW hT X hCM hG h5 i hi hK s => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNum := numbers_of_nums 1 le_rfl (by linarith) hN
  have hv1 : 1 ≤ D.host.v := hNum.one_le_v
  by_cases hn : ∃ n : D.what₂.Tau → ℕ, ∀ τ, ((n τ : ℕ) : ℚ) = absQ (nuLift D u τ i)
  swap
  · exact opNormSq_le_of_not_integral_weight D u X hCM hG i hi hK s hn _ (Real.exp_pos _).le
  obtain ⟨n, hn⟩ := hn
  have hnR : ∀ τ, (n τ : ℝ) = (absQ (nuLift D u τ i) : ℝ) := fun τ => by rw [← hn τ]; norm_cast
  have hex := opNormSq_eq_of_integral_weight D u X hCM hG Cd h5 hS hJ (by linarith) i hi
    (fun s' c c' => (h2 u b L b' Sc eta hN i hi).1 s' c c') hK s n hn
  obtain ⟨hcl, -⟩ := h1 u b L b' Sc eta hN hT
  have key2 := hC D u x b L b' Sc eta hN hW i hi s n hnR
  have hlT0 := hNum.logT_nonneg
  have hlg0 := hNum.logg_nonneg
  obtain ⟨hN1, hN'1, hNN', hN'm, hm1, hf1, hfN, hNmm⟩ := ranks_facts D i hi
  have hh : ∀ j ≤ D.R.m, (Fintype.card ((D.mem u).C.cls j) : ℝ) ≤
      Real.exp (C1 * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 *
        (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) := fun j hj =>
    le_trans (le_trans (le_abs_self _) (abs_le_exp_log _)) (Real.exp_le_exp.2 (hcl j hj))
  have hB : blockB D u Cd i s n ≤ Real.exp (Cd * D.R.f *
        ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
        (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) +
      (lBl D u i s n + (logSupBoundLevelFree D u i s + lJ D i n))) := blockB_le D u Cd i s n (by linarith)
  have hB0 : 0 ≤ blockB D u Cd i s n := by
    unfold blockB
    have := supB_nonneg D u Cd i s (by linarith)
    have := jetF_nonneg D i n
    have := (prod_om_pow_pos D s n).le
    positivity
  refine le_trans hex ?_
  refine le_trans (mul_le_mul (hh (i + 1) hi) (mul_le_mul (hh i hi.le) hB hB0 (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsum : (∑ τ, (Real.log (hook (nuLift D u τ i)) - (absQ (nuLift D u τ i) : ℝ) * Real.log (D.gx.Om τ s))) =
      lBl D u i s n := by
    unfold lBl
    exact Finset.sum_congr rfl fun τ _ => by rw [hnR τ]
  rw [hsum]
  have ar := arith_log_constant_combination C C1 Cd D.R.f D.R.m (D.R.N i) (D.R.N (i + 1)) (D.R.N D.R.m) L (Real.log (Tu D u))
    (Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) (by positivity) (by exact_mod_cast hm1) (by positivity)
    (by exact_mod_cast hNN') (by exact_mod_cast hN'1) (by positivity) (by exact_mod_cast hNmm) (by linarith) hlT0 hlg0
  linarith
end Formalism.MainNotions.flipTwoThree
