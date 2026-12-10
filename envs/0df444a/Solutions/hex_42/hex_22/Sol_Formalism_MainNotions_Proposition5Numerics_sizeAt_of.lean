-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.sizeAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:48:36.051479+00:00
-- url     : https://prove2.me/submissions/8a9bebc4-5e85-465f-b53d-321c3f34c373

import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Theorems.hex_0a.hex_df.Thm_Formalism_MainNotions_Proposition5Numerics_DnoOf_le
import Theorems.hex_b2.hex_3e.Thm_Formalism_MainNotions_Proposition5Numerics_card_TL_le
import Theorems.hex_2f.hex_9a.Thm_Formalism_MainNotions_Proposition5Numerics_mult_level_real
import Theorems.hex_7b.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_seg
import Theorems.hex_6c.hex_d1.Thm_Formalism_MainNotions_Proposition5Numerics_size_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' m r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r}
  {lam0 : Fin n' → Fin (m + 1) → ℤ} {a : ℝ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution [hpF : Fact p.Prime] (hk : m + 1 = r + K) (hF : FramesOK TT L₁ L₂ N₁ G' F) (hr : 1 ≤ r)
    (hnb : NB p m r TT.card a) (hka : ((m + 1 : ℕ) : ℝ) ≤ a)
    (hfd : ∀ s ∈ TT, a ≤ (flatDeg lam0 s : ℝ) ∧ (flatDeg lam0 s : ℝ) ≤ 2 * a)
    {J : ℕ} [NeZero J] (nL : ZMod J → ℕ) (hJ : J = F.J) (hnL : ∀ j, nL j = (F.LLset (segZ j)).card) :
    SizeAt (K := K) p F nL (dT TT lam0) (9 * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a)) := by
  have hV := hF.2.1
  have hp2 : 2 ≤ p := hpF.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have ha2 := hnb.two_le_a
  intro rho dPl dNo hBk bp bn hbp hbn
  have hsum : ∀ x, ((dPl x + dNo x : ℕ) : ℝ) ≤ 2 * a := by
    intro x
    have htop : posOf n' (posTL F x) ∈ TT := by
      have := (posTL_seg F hV hr hnL x).2.2
      rwa [hF.1] at this
    have e := hBk.2 x
    have e2 : dT TT lam0 (posOf n' (posTL F x)) = flatDeg lam0 (posOf n' (posTL F x)) := by
      unfold dT; rw [if_pos htop]
    rw [e2] at e
    have hl : 1 ≤ lowP F p x := Nat.one_le_pow _ _ (by omega)
    have e3 : dPl x + dNo x ≤ flatDeg lam0 (posOf n' (posTL F x)) := by
      have := Nat.mul_le_mul_right (dPl x + dNo x) hl
      omega
    have e4 : ((dPl x + dNo x : ℕ) : ℝ) ≤ (flatDeg lam0 (posOf n' (posTL F x)) : ℝ) := by exact_mod_cast e3
    have := (hfd _ htop).2
    linarith
  have hdp : ∀ x, (dPl x : ℝ) ≤ 2 * a := by
    intro x
    have := hsum x
    push_cast at this
    have h0 : (0 : ℝ) ≤ (dNo x : ℝ) := Nat.cast_nonneg _
    linarith
  have hdn : ∀ x, (dNo x : ℝ) ≤ 2 * a := by
    intro x
    have := hsum x
    push_cast at this
    have h0 : (0 : ℝ) ≤ (dPl x : ℝ) := Nat.cast_nonneg _
    linarith
  have hcard : Fintype.card (TL J nL r) ≤ TT.card := by
    have := card_TL_le F hV hr hJ hnL
    rwa [hF.1] at this
  have A := DnoOf_le (K := K) p hp2 nL dNo TT.card (m + 1) a hr (by omega) hcard hdn ha2 hnb.fourN hka
  have B := mult_level_real p dPl bp hbp TT.card a ha2 hcard hdp
  have Cc := mult_level_real p dNo bn hbn TT.card a ha2 hcard hdn
  have hrk : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ m + 1)
  have hKk : (K : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ m + 1)
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  exact size_fin (TT.card : ℝ) ((m + 1 : ℕ) : ℝ) (r : ℝ) (K : ℝ) (Real.logb p a) _ _ _ (Nat.cast_nonneg _)
    (by linarith [hnb.one_le_log]) hk1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hrk hKk A B Cc
end Formalism.MainNotions.Proposition5Numerics
