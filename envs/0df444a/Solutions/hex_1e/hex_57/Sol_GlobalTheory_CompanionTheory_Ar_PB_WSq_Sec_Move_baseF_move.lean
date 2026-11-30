-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.baseF_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:01.956082+00:00
-- url     : https://prove2.me/submissions/265846be-de87-4fbf-8200-cb16d4eaa417

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_detFac_ne
import Theorems.hex_a0.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_rFac_mul
import Theorems.hex_31.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_blk_none_of_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution {M : FlagModel y Ψ N j} (τ : Ψ) (a : Fin N) {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
    {zb : (Σ k, baseIdx ι M.blk k) → ℂ} {ζ : NonPluckerBlocks M.blk → ℂ} {S h : Matrix (Fin N) (Fin N) ℂ}
    (hS : IsBlockDiag j S) (hSd : S.det ≠ 0) (hh : IsBlockDiag j h)
    (hs : ∀ i : Fin N, M.blk (τ, i) = none → valAt M.x (F₂.υ (τ, i)) zb * (∏ k', ζ k' ^ M.b (τ, i) k') =
      detFac j i S * valAt M.x (F₁.υ (τ, i)) zb) (i : Fin N) :
    baseF M τ a F₁ zb (S * h) i = baseF M τ a F₂ zb h i * eFac M τ a ζ S i := by
  unfold baseF eFac
  by_cases hp : IsProperStep N j i
  · rw [if_pos hp, if_pos hp, if_pos hp, one_mul]
  · rw [if_neg hp, if_neg hp, if_neg hp, rFac_mul a S hh]
    have hd := detFac_ne hS hSd i
    have e := hs i (blk_none_of_not hp)
    have e' : valAt M.x (F₁.υ (τ, i)) zb =
        valAt M.x (F₂.υ (τ, i)) zb * (∏ k', ζ k' ^ M.b (τ, i) k') * (detFac j i S)⁻¹ := by
      rw [e, mul_comm (detFac j i S), mul_inv_cancel_right₀ hd]
    rw [e']
    ring
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
