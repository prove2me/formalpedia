-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.n_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:29.113592+00:00
-- url     : https://prove2.me/submissions/c4ecc868-c7ac-4a8e-9576-99d0e9b42613

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_74.hex_17.Thm_Formalism_MainNotions_flipTwoThree_nums_logs
import Theorems.hex_54.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_nuLift_le
import Theorems.hex_d7.hex_c9.Thm_Formalism_MainNotions_flipTwoThree_ranks_facts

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
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) (hW : Wts D u Cn x b b' Sc eta)
    (i : ℕ) (hi : i < D.R.m) (n : D.what₂.Tau → ℕ) (hnR : ∀ τ, (n τ : ℝ) = (absQ (nuLift D u τ i) : ℝ)) (τ : D.what₂.Tau) :
    Real.log (max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1)))) ≤ (Cn + 4) * L := by
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  obtain ⟨hlogn, hlv, hlxb, h8, -, -⟩ := nums_logs hN
  obtain ⟨hN1, hN'1, -⟩ := ranks_facts D i hi
  have hNR : (1 : ℝ) ≤ (D.R.N i : ℝ) := by exact_mod_cast hN1
  have hN'R : (1 : ℝ) ≤ (D.R.N (i + 1) : ℝ) := by exact_mod_cast hN'1
  have h1 : (n τ : ℝ) ≤ (D.R.N i : ℝ) * ((3 + Cn) * (x * b)) := by
    rw [hnR τ]
    unfold absQ
    push_cast
    refine le_trans (Finset.sum_le_sum fun a _ => nuLift_le hN hW τ i hi a) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hxb0 : 0 < x * b := by linarith
  have hU : 0 ≤ (3 + Cn) * (x * b) := by positivity
  have h2 : (n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1)) ≤ (3 + Cn) * (x * b) := by
    rw [div_le_iff₀ (by positivity)]
    calc (n τ : ℝ) ≤ (D.R.N i : ℝ) * ((3 + Cn) * (x * b)) := h1
      _ ≤ (D.R.N i : ℝ) * ((3 + Cn) * (x * b)) * D.R.N (i + 1) :=
          le_mul_of_one_le_right (by positivity) hN'R
      _ = _ := by ring
  have h3 : max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1))) ≤ (3 + Cn) * (x * b) :=
    max_le (by nlinarith) h2
  refine le_trans (Real.log_le_log (by positivity) h3) ?_
  rw [Real.log_mul (by positivity) hxb0.ne']
  have h4 : Real.log (3 + Cn) ≤ 3 + Cn := Real.log_le_self (by linarith)
  nlinarith
end Formalism.MainNotions.flipTwoThree
