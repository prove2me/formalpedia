-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.tframe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:42.130439+00:00
-- url     : https://prove2.me/submissions/ef05920f-d70f-4bcd-929a-96eea5553c50

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_4a.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_two_le_degree_bis
import Theorems.hex_8b.hex_65.Thm_Formalism_MainNotions_BridgeLemma_tf_ka
import Theorems.hex_3d.hex_63.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_gg_ge
import Theorems.hex_a0.hex_91.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_frame_tcrit
import Theorems.hex_86.hex_03.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_E_le
import Theorems.hex_8f.hex_b3.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_Gam_le
import Theorems.hex_2a.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_ratio_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
namespace TfFacts
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) {C3 : ℝ} (hCl : 4 ≤ Cl) (hC3 : 2 * C3 ≤ D.R.m)
    (hCu : Cu * large₂.sc.L ≤ (D.R.m : ℝ) - 1) (hA : cTvA D) (hD : cTvD D C3) (hk : C0 * Real.exp 8 ≤ D.R.k)
    (w : D.what₂.Word) : 1 ≤ Tr D w * kaS D ^ (2 * D.R.rS) := by
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hK := five_le_k_real D
  have hgg := F.gg_ge
  have hg0 : 0 < gg D := lt_of_lt_of_le (by positivity) hgg
  have hT0 : 0 < Tr D w := by
    unfold Tr
    exact_mod_cast (D.mem w).A.T_prime.pos
  obtain ⟨hka0, _⟩ := tf_ka D F.hv
  have hs0 : 0 < kaS D ^ (2 * D.R.rS) := by unfold kaS; positivity
  have hτ : ∀ τ, gg D ^ 2 ≤ Tcrit D w τ / Tr D w := by
    intro τ
    have h1 := F.frame_tcrit hCl hC3 hCu hD w τ
    have hTc : 0 < Tcrit D w τ := by
      by_contra hn
      have : kaS D ^ (2 * D.R.rS) * Tcrit D w τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le (not_lt.1 hn)
      have : 0 < gg D ^ 2 := by positivity
      linarith
    rw [le_div_iff₀ hT0]
    calc gg D ^ 2 * Tr D w ≤ (kaS D ^ (2 * D.R.rS) * Tcrit D w τ) * Tr D w := by gcongr
      _ = (Tr D w * kaS D ^ (2 * D.R.rS)) * Tcrit D w τ := by ring
      _ ≤ 1 * Tcrit D w τ := by gcongr
      _ = Tcrit D w τ := one_mul _
  have hg1 : 1 ≤ (gg D ^ 2) ^ D.R.k := one_le_pow₀ (one_le_pow₀ (by nlinarith))
  have hprod : (gg D ^ 2) ^ D.R.k ≤ ∏ τ, (Tcrit D w τ / Tr D w) ^ D.R.k := by
    have h1 : ∏ _τ : D.what₂.Tau, (gg D ^ 2) ^ D.R.k ≤ ∏ τ, (Tcrit D w τ / Tr D w) ^ D.R.k :=
      Finset.prod_le_prod (fun τ _ => by positivity) (fun τ _ => pow_le_pow_left₀ (by positivity) (hτ τ) _)
    refine le_trans ?_ h1
    rw [Finset.prod_const, Finset.card_univ, D.what₂.card_Tau]
    have hf : 1 ≤ D.R.f := by
      have := two_le_degree_bis D
      have h2 : (2 : ℕ) ≤ D.R.f := by exact_mod_cast this
      omega
    calc (gg D ^ 2) ^ D.R.k = ((gg D ^ 2) ^ D.R.k) ^ 1 := (pow_one _).symm
      _ ≤ ((gg D ^ 2) ^ D.R.k) ^ D.R.f := pow_le_pow_right₀ hg1 hf
  have hup : ∏ τ, (Tcrit D w τ / Tr D w) ^ D.R.k ≤ Real.exp 8 * (C0 * Real.exp ((D.R.k : ℝ) / 4)) := by
    have h1 := (hA w).1
    have h2 := F.ratio_le w
    have h3 := F.Gam_le w
    have h4 := F.E_le
    have hC0 : 0 < C0 := lt_of_lt_of_le one_pos F.hC0
    have h5 : D.what₂.Dstar / (D.duS w : ℝ) ≤ C0 * Real.exp ((D.R.k : ℝ) / 4) :=
      le_trans h2 (by gcongr)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
    refine le_trans h1 ?_
    have h6 : Real.exp ((D.R.f : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - D.R.k)) ≤ Real.exp 8 := Real.exp_le_exp.2 h4
    have h7 : 0 ≤ D.what₂.Dstar / (D.duS w : ℝ) := by
      have hDs : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq w]; exact (D.mem w).A.Dstar_pos
      positivity
    exact mul_le_mul h6 h5 h7 (Real.exp_pos _).le
  have hk1 : 1 ≤ D.R.k := by
    have h2 : (5 : ℕ) ≤ D.R.k := by exact_mod_cast hK
    omega
  have hlow1 : C0 * Real.exp 8 < gg D ^ D.R.k := by
    have h1 : gg D ≤ gg D ^ D.R.k := by
      calc gg D = gg D ^ 1 := (pow_one _).symm
        _ ≤ gg D ^ D.R.k := pow_le_pow_right₀ (by nlinarith) hk1
    nlinarith
  have hlow2 : Real.exp ((D.R.k : ℝ) / 4) ≤ gg D ^ D.R.k := by
    have h1 : Real.exp 1 ≤ gg D := by
      have := Real.exp_one_lt_d9
      nlinarith
    calc Real.exp ((D.R.k : ℝ) / 4) ≤ Real.exp ((D.R.k : ℝ) * 1) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ D.R.k := Real.exp_nat_mul 1 D.R.k
      _ ≤ gg D ^ D.R.k := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  have hfin : Real.exp 8 * (C0 * Real.exp ((D.R.k : ℝ) / 4)) < (gg D ^ 2) ^ D.R.k := by
    have e : (gg D ^ 2) ^ D.R.k = gg D ^ D.R.k * gg D ^ D.R.k := by ring
    rw [e]
    have hpos : 0 < Real.exp ((D.R.k : ℝ) / 4) := Real.exp_pos _
    calc Real.exp 8 * (C0 * Real.exp ((D.R.k : ℝ) / 4)) = (C0 * Real.exp 8) * Real.exp ((D.R.k : ℝ) / 4) := by ring
      _ < gg D ^ D.R.k * Real.exp ((D.R.k : ℝ) / 4) := by gcongr
      _ ≤ gg D ^ D.R.k * gg D ^ D.R.k := by gcongr
  linarith
end TfFacts
end Formalism.MainNotions.BridgeLemma
