-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_Mt_small_ec31979be243
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:54.811387+00:00
-- url     : https://prove2.me/submissions/4b53e779-d80c-42b8-a9e8-02b07bd605cc

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_6b.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_zero_iff_df68f1f94101
import Theorems.hex_bd.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Tr_pos_dfd416b7dd2a
import Theorems.hex_44.hex_01.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
import Theorems.hex_82.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
import Theorems.hex_13.hex_82.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C δ C₁ C₂ : ℝ} (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (hC : 1 ≤ C) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hg : 0 < gg D) (hk : 1 ≤ D.R.k)
    (hlow : ∀ τ, (D.R.k : ℝ) ^ (3 * D.R.rS) ≤ gg D ^ (-(D.R.m : ℝ)) * Tcrit D u' τ)
    (hsm : ∏ τ, min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) (Tr D u') ≤ (C₁ * (gS D : ℝ)) ^ D.R.f)
    (hC2 : ∏ τ, tvPr D τ u' ≤ C₂) :
    rows_Mt Y C δ t ≤ C₂ * (C₁ * (gS D : ℝ) * gg D ^ (-(D.R.m : ℝ)) *
      (C / D.R.k) ^ (2 * (D.R.rS : ℝ) * (1 - δ))) ^ D.R.f := by
  have hT' := rowsT_Tr_pos D u'
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast hk
  set G : ℝ := gg D ^ (-(D.R.m : ℝ)) with hGd
  have hG0 : 0 < G := Real.rpow_pos_of_pos hg _
  set κ : ℝ := (C / D.R.k) ^ (2 * (D.R.rS : ℝ) * (1 - δ)) with hκd
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have he0 : 0 ≤ 2 * (D.R.rS : ℝ) * (1 - δ) := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have he1 : 2 * (D.R.rS : ℝ) * (1 - δ) ≤ 3 * (D.R.rS : ℝ) := by
    have : (0 : ℝ) ≤ D.R.rS := Nat.cast_nonneg _
    nlinarith
  have hKκ : 1 ≤ (D.R.k : ℝ) ^ (3 * D.R.rS) * κ := by
    have a1 : ((D.R.k : ℝ)⁻¹) ^ (2 * (D.R.rS : ℝ) * (1 - δ)) ≤ κ := by
      refine Real.rpow_le_rpow (by positivity) ?_ he0
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) hC
    have a2 : ((D.R.k : ℝ)⁻¹) ^ (3 * (D.R.rS : ℝ)) ≤ ((D.R.k : ℝ)⁻¹) ^ (2 * (D.R.rS : ℝ) * (1 - δ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ hk1) he1
    have a3 : (D.R.k : ℝ) ^ (3 * D.R.rS) * ((D.R.k : ℝ)⁻¹) ^ (3 * (D.R.rS : ℝ)) = 1 := by
      have : (3 * (D.R.rS : ℝ)) = ((3 * D.R.rS : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, ← mul_pow, mul_inv_cancel₀ hk0.ne', one_pow]
    calc (1 : ℝ) = (D.R.k : ℝ) ^ (3 * D.R.rS) * ((D.R.k : ℝ)⁻¹) ^ (3 * (D.R.rS : ℝ)) := a3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (a2.trans a1) (by positivity)
  have htv : ∀ τ, 0 < tvPr D τ u' := by
    intro τ
    have h := hlow τ
    have : 0 < G * Tcrit D u' τ := lt_of_lt_of_le (by positivity) h
    have h2 : 0 < Tcrit D u' τ := (pos_iff_pos_of_mul_pos this).1 hG0
    unfold tvPr
    exact div_pos h2 hT'
  have hν : ∀ τ, 0 < nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ) := by
    intro τ
    rw [rowsT_nu_eq Y hrd t hG hrel hD τ]
    have := rowsT_sh_pos Y hrd t hG hrel hD τ
    positivity
  have each : ∀ τ, ampMinF D C δ τ u u' (Y.W τ).z (Y.W τ).z' (Y.γ t τ) ≤
      min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) (Tr D u') * tvPr D τ u' * G * κ := by
    intro τ
    unfold ampMinF
    rw [if_neg fun h => hD ((rows_Dr_zero_iff Y hrd t τ).1 h)]
    refine rowsT_min_le (hν τ) (htv τ) hG0 hκ0 ((hlow τ).trans (le_of_eq ?_)) hKκ
    unfold tvPr
    rw [mul_div_cancel₀ _ hT'.ne']
  have nn : ∀ τ, 0 ≤ ampMinF D C δ τ u u' (Y.W τ).z (Y.W τ).z' (Y.γ t τ) := by
    intro τ
    unfold ampMinF
    rw [if_neg fun h => hD ((rows_Dr_zero_iff Y hrd t τ).1 h)]
    exact le_min zero_le_one (by have := hν τ; have := htv τ; positivity)
  have P := Finset.prod_le_prod (s := Finset.univ) (fun τ _ => nn τ) (fun τ _ => each τ)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, D.what₂.card_Tau] at P
  unfold rows_Mt
  refine P.trans ?_
  have t0 : 0 ≤ ∏ τ, tvPr D τ u' := Finset.prod_nonneg fun τ _ => (htv τ).le
  have m0 : 0 ≤ ∏ τ, min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) (Tr D u') :=
    Finset.prod_nonneg fun τ _ => le_min (hν τ).le hT'.le
  have s1 := (mul_le_mul_of_nonneg_right hsm t0).trans (mul_le_mul_of_nonneg_left hC2 (m0.trans hsm))
  have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 (pow_pos hG0 D.R.f).le) (pow_pos hκ0 D.R.f).le
  refine s2.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow]
  ring
end Formalism.MainNotions.BridgeLemma₂
