-- Prove2me | solution 1 for Formalism.BasicNotions.log_rdE_le_scL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:33:44.879618+00:00
-- url     : https://prove2.me/submissions/e3723343-3c47-4cd5-82ff-3dae376acaf0

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_70.hex_9e.Thm_Formalism_BasicNotions_rdE_pos_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) : Real.log D.host.rdE ≤ L.sc.L := by
  have hL0 : 0 < L.sc.L := by unfold Scale.L; exact Real.rpow_pos_of_pos (by linarith [L.sc.one_lt_alt]) _
  have hq : (2 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.two_le
  have hd : (2 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.two_le
  have ht1 : (1 : ℝ) ≤ D.R.t := by
    have : 1 ≤ D.R.t := by have := D.R.rank_add_five_le; omega
    exact_mod_cast this
  have hb1 : 1 ≤ L.sc.b := by unfold Scale.b; exact Real.one_le_exp hL0.le
  have hqd : (1 : ℝ) ≤ (D.host.q : ℝ) * D.host.d := by nlinarith
  have hs : Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤ (D.host.q : ℝ) * D.host.d :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  obtain ⟨hpos, hle⟩ := rdE_pos_le D
  have hcE : ((condE D : ℕ) : ℝ) = (D.host.QS : ℝ) * D.host.q * D.host.d := by unfold condE; push_cast; ring
  have hc : D.host.rdE ≤ (condE D : ℝ) := by
    refine hle.trans ?_
    rw [hcE]
    have hQ : (0 : ℝ) ≤ D.host.QS := Nat.cast_nonneg _
    have h1 : (D.host.QS : ℝ) / 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d) ≤
        (D.host.QS : ℝ) / 2 * ((D.host.q : ℝ) * D.host.d) := mul_le_mul_of_nonneg_left hs (by linarith)
    have h2 : 0 ≤ (D.host.QS : ℝ) * ((D.host.q : ℝ) * D.host.d) := mul_nonneg hQ (by linarith)
    nlinarith
  have hc1 : (1 : ℝ) ≤ (condE D : ℝ) := by
    have h0 : (0 : ℝ) < (condE D : ℝ) := hpos.trans_le hc
    have h1 : 0 < condE D := by exact_mod_cast h0
    exact_mod_cast h1
  have h36 : (condE D : ℝ) ≤ (condE D : ℝ) ^ 36 := le_self_pow₀ hc1 (by norm_num)
  have h150 : (condE D : ℝ) ^ 36 ≤ (condE D : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1)
  have hsb : L.sc.b ^ ((1 : ℝ) / 2) ≤ L.sc.b := by
    calc L.sc.b ^ ((1 : ℝ) / 2) ≤ L.sc.b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
      _ = L.sc.b := Real.rpow_one _
  have hfin : D.host.rdE ≤ L.sc.b := hc.trans (h36.trans (h150.trans (P.condE_le.trans hsb)))
  have := Real.log_le_log hpos hfin
  rwa [show Real.log L.sc.b = L.sc.L by unfold Scale.b; exact Real.log_exp _] at this
end Formalism.BasicNotions
