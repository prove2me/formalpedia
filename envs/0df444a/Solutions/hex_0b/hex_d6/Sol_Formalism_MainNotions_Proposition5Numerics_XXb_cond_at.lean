-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.cond_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:57.336134+00:00
-- url     : https://prove2.me/submissions/d8c34d7c-b914-4c2e-bed9-5b77d549c432

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
import Theorems.hex_b2.hex_98.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_Mx_even
import Theorems.hex_ed.hex_59.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_Mx_odd
import Theorems.hex_a4.hex_a2.Thm_Formalism_CountingSumsFrames_ParamsIProof_margin
import Theorems.hex_09.hex_ab.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_ar1
import Theorems.hex_26.hex_90.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_ar3
import Theorems.hex_85.hex_9e.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_geR_of_ceil
import Theorems.hex_4e.hex_89.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_int_le_val
import Theorems.hex_25.hex_63.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_posU_even
import Theorems.hex_75.hex_46.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_posU_letter
import Theorems.hex_9d.hex_57.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_th_ge_B
import Theorems.hex_6a.hex_a1.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_threshold_ge_even_position
import Theorems.hex_ae.hex_cc.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_threshold_ge_odd_position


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
open Formalism.MainNotions.Proposition5Numerics.XXb
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
namespace Formalism.MainNotions.Proposition5Numerics.XXb
theorem _root_.solution {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {d : Fin n' → ℕ}
    (hM : MFH p Fr TT L₁ L₂ N₁ G' deg d Y (r + K) cP) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (δ : ZMod J × ℤ → ℕ) (j : ZMod J) (A : MvPolynomial (ℤ × Fin r) O) (B : MvPolynomial (ℤ × Fin K) O)
    (hPl : PlOK p O Fr deg Y N₁ G' cP Dt ka δ j A) (hNo : NoOK p O Fr cP Dt dNo ka j B) (u : ℕ)
    (hu : u < Dt.nL j + r) (hx : pU p O Fr Dt j u ∈ Fr.letters (segZ j)) (hW : ¬ Fr.IsW (segZ j) (pU p O Fr Dt j u)) :
    (Even (pU p O Fr Dt j u) →
      lam1S LZ {y | y ≤ pU p O Fr Dt j u} B ≤ ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) : ℤ) : WithBot ℤ) ∧
      ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) + (mStar p Fr (r + K) N₁ (p ^ G') cP : ℤ) : ℤ) : WithTop ℤ) ≤
        valS LZ {y | y < pU p O Fr Dt j u} A) ∧
    (¬ Even (pU p O Fr Dt j u) →
      lam1S LZ {y | y < pU p O Fr Dt j u} B ≤ ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) : ℤ) : WithBot ℤ) ∧
      ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) + (mStar p Fr (r + K) N₁ (p ^ G') cP : ℤ) : ℤ) : WithTop ℤ) ≤
        valS LZ {y | y ≤ pU p O Fr Dt j u} A) ∧
    geR (valS LZ {y | y < pU p O Fr Dt j u} A)
      (Bo p Fr deg (segZ j) (pU p O Fr Dt j u) / 2 - sl p Fr deg Y (r + K) (segZ j) (pU p O Fr Dt j u)) := by
  have hV := hM.frames.2.1
  have hr1 : 1 ≤ r := by have := hM.two_le_r; omega
  have hc0 : (0 : ℝ) ≤ (cP : ℝ) := Nat.cast_nonneg _
  have hs : 128 * (cP : ℝ) ≤ slU Fr p deg Y (r + K) Dt.nL j u := hM.margin (segZ j) _ hx hW
  refine ⟨fun he => ?_, fun he => ?_, ?_⟩
  · rw [Mx_even p O Fr cP Dt ka hV hnL j u hu he]
    refine ⟨(hNo.2.2 u hu).2, int_le_val ?_ (hPl.2.2.1 u hu)⟩
    have h1 := threshold_ge_even_position Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) Dt.nL K ka j u he
    have h2 := ar1 _ _ _ _ _ h1 hs
    unfold tauU
    push_cast
    exact h2
  · rw [Mx_odd p O Fr cP Dt ka hV hnL j u hu he]
    have huN : u < Dt.nL j := by
      by_contra hcon
      exact he (posU_even hV (segZ j) (Dt.nL j) u (by omega) hu)
    refine ⟨(hNo.2.2 u hu).1, int_le_val ?_ (hPl.2.2.2 u huN)⟩
    obtain ⟨l1, l2⟩ := posU_letter hV hr1 (segZ j) (Dt.nL j) (hnL j) (u + 1) (by omega)
    have hs' : 128 * (cP : ℝ) ≤ slU Fr p deg Y (r + K) Dt.nL j (u + 1) := hM.margin (segZ j) _ l1 l2
    have h1 := threshold_ge_odd_position Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) Dt.nL K ka j u he
    have h2 := ar1 _ _ _ _ _ h1 hs'
    unfold tauU
    push_cast
    exact h2
  · refine geR_of_ceil ?_ (hPl.2.2.1 u hu)
    have h1 := th_ge_B Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) Dt.nL K ka j u
    exact ar3 _ _ _ _ h1 hs hc0
end Formalism.MainNotions.Proposition5Numerics.XXb
