-- Prove2me | solution 1 for PositivityTheory.Xgp.W.frame_colsB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:52.347172+00:00
-- url     : https://prove2.me/submissions/82bfef5a-cf50-42d8-858c-f40bfb23fab2

import Mathlib
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Definitions.hex_0e.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapSumMinor
import Theorems.hex_42.hex_8f.Thm_GlobalTheory_T_minor_sum_identity_base_change
import Theorems.hex_98.hex_34.Thm_PositivityTheory_Xgp_W_Swp_block_swap
import Theorems.hex_b7.hex_39.Thm_PositivityTheory_Xgp_W_Swp_minor_colsB
import Theorems.hex_33.hex_17.Thm_PositivityTheory_Xgp_W_Swp_minor_colsB_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.W
theorem _root_.solution {τ : Ψ} {a b ca cb : Fin N} {k₀ : K} (s : Swp N j a b ca cb) (hk : M.blk (τ, a) = some k₀)
    {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {H bb : Matrix (Fin N) (Fin N) Φ} (hH : IsBlockDiag j H)
    (hbb : IsBlockDiag j bb) (hbt : bb.BlockTriangular id)
    (e : (F.T τ).map (algebraMap M.Ω Φ) * H = M.g τ * bb) (m : ι k₀) :
    algebraMap M.Ω Φ (detFac j a (F.T τ)) * ((∏ c ∈ (stepCols N j a).erase ca, bb c c) *
      (bb cb cb * vecB M τ a k₀ ca cb m + bb ca cb * y ⟨k₀, m⟩)) =
      algebraMap M.Ω Φ (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b (τ, a) k') *
        ∑ I, algebraMap M.Ω Φ (F.u ⟨k₀, m⟩ I) * minorIJ H I (colsB N j a ca cb) := by
  haveI : Infinite M.Ω := Infinite.of_injective (Nat.cast : ℕ → M.Ω) Nat.cast_injective
  have h1 := GlobalTheory.T.minor_sum_identity_base_change M.Ω N j (F.T τ) _ _ (M.coef ⟨k₀, m⟩) (F.u ⟨k₀, m⟩) (stepCols N j a)
    (hF.2.1 (τ, a) k₀ hk m) Φ _ (s.block_swap hH)
  have e2 : (F.T τ).map (algebraMap M.Ω Φ) * H.updateCol ca (fun r => H r cb) =
      (M.g τ * bb).updateCol ca fun r => (M.g τ * bb) r cb := by
    rw [← e]
    ext r c
    simp only [Matrix.mul_apply, updateCol_apply]
    split_ifs <;> rfl
  simp only [e2, ← s.minor_colsB, s.minor_colsB_mul _ hbb hbt] at h1
  rw [← h1, vecB, M.y_step (τ, a) k₀ hk m]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => by ring
end PositivityTheory.Xgp.W
