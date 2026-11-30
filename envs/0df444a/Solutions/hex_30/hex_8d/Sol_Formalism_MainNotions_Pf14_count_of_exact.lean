-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.count_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:58.599129+00:00
-- url     : https://prove2.me/submissions/e71ce452-69cd-4285-8966-9c96b832e372

import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_b1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RemainingWeightVectorCount
import Theorems.hex_ba.hex_89.Thm_Formalism_MainNotions_Pf14_dimV_eq
import Theorems.hex_5e.hex_78.Thm_Formalism_MainNotions_Pf14_top_count
import Theorems.hex_36.hex_87.Thm_Formalism_CountingSumsFrames_gram_weylDim_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_de.hex_3e.Thm_Formalism_MainNotions_Pf14_rank_mul_conductor_div_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.CountingSumsFrames
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h35 : tableLineDegreeFive.FewBadOrbits D) {C : ℝ} (hC : 2 ≤ C) {p n' m r : ℕ}
    {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {de h x : ℝ} {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ}
    {cpp c0 Dp cStar : ℕ} (H : Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar)
    (Kf : Type) [Field Kf] (n2 : ℕ) (hn2 : (n2 : ℚ) = remainingWeightVectorCount TT lam0) :
    (1 - ((m + 1 : ℕ) : ℝ) * c0 / a) ^ TT.card * (dimV Kf lam0 : ℝ) ≤
      (∏ t ∈ TT, ((Nat.choose (flatDeg lam0 t + (m + 1) - 1) (m + 1 - 1) : ℕ) : ℝ)) * n2 := by
  have hB := hyps_basic (C := C) (by linarith) H
  have hk := rank_mul_conductor_div_le_one hC H
  have hW : tableLineDegreeFive.WeightHyp TT aT bT cpp c0 a lam0 := H.2.2.2.2.1
  have hdom : IsDominant lam0 := hW.2.1
  have ha : 0 < a := by linarith [hB.two_le_a]
  have hd : (dimV Kf lam0 : ℝ) = (∏ t ∈ TT, (weylDim (m + 1) (lam0 t) : ℝ)) * ∏ s ∈ TTᶜ, (weylDim (m + 1) (lam0 s) : ℝ) := by
    have h1 := dimV_eq D h35 Kf lam0 hdom
    have h2 : ((dimV Kf lam0 : ℕ) : ℝ) = (((dimV Kf lam0 : ℕ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h2, h1, ← Finset.prod_mul_prod_compl TT]
    push_cast
    rfl
  have hn : (n2 : ℝ) = (∏ t ∈ TT, (weylDim m (fun i : Fin m => lam0 t i.succ) : ℝ)) *
      ∏ s ∈ TTᶜ, (weylDim (m + 1) (lam0 s) : ℝ) := by
    have h2 : (n2 : ℝ) = ((n2 : ℚ) : ℝ) := by push_cast; rfl
    rw [h2, hn2]
    unfold remainingWeightVectorCount
    push_cast
    rfl
  have hS : 0 ≤ ∏ s ∈ TTᶜ, (weylDim (m + 1) (lam0 s) : ℝ) := by
    refine Finset.prod_nonneg fun s _ => ?_
    exact_mod_cast (gram_weylDim_pos (m + 1) (lam0 s) (hdom s)).le
  have hT : ∏ t ∈ TT, ((1 - ((m + 1 : ℕ) : ℝ) * c0 / a) * (weylDim (m + 1) (lam0 t) : ℝ)) ≤
      ∏ t ∈ TT, (((Nat.choose (flatDeg lam0 t + (m + 1) - 1) (m + 1 - 1) : ℕ) : ℝ) *
        (weylDim m (fun i : Fin m => lam0 t i.succ) : ℝ)) := by
    refine Finset.prod_le_prod (fun t _ => ?_) fun t ht => top_count (by have := hB.m_ge; omega) ha hW t ht
    refine mul_nonneg (by linarith) ?_
    exact_mod_cast (gram_weylDim_pos (m + 1) (lam0 t) (hdom t)).le
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const] at hT
  rw [hd, hn]
  have := mul_le_mul_of_nonneg_right hT hS
  calc _ = (1 - ((m + 1 : ℕ) : ℝ) * c0 / a) ^ TT.card * (∏ t ∈ TT, (weylDim (m + 1) (lam0 t) : ℝ)) *
        ∏ s ∈ TTᶜ, (weylDim (m + 1) (lam0 s) : ℝ) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end Formalism.MainNotions.Pf14
