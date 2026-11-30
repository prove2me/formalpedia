-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact.exact_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:05.720474+00:00
-- url     : https://prove2.me/submissions/cd386540-3031-4497-8378-686077be0161

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_93.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecond
import Theorems.hex_84.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Exact_minorIJ_mul_one_add_single
import Theorems.hex_59.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Exact_flagZ_step
import Theorems.hex_5d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Exact_snd_sqZ_ne
import Theorems.hex_75.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Exact_snd_sqZ_self
import Theorems.hex_f6.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Exact_basePart_snd
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {F : FrameData ι Ψ N M.Ω M.blk}
  {zb : (Σ k, baseIdx ι M.blk k) → ℂ} {H : Ψ → Matrix (Fin N) (Fin N) ℂ}
variable {k₀ : K} {τ : Ψ} {ca cb : Fin N} {t : ℂ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
theorem _root_.solution {a : Fin N} (hk₀ : M.blk (τ, a) = some k₀) (hlt : ca < cb)
    (hiff : ∀ i, i ≠ a → (ca ∈ stepCols N j i ↔ cb ∈ stepCols N j i))
    (hn : ∀ k, zb ⟨k, F.c k⟩ = 1) (τ' : Ψ) (i : Fin N) :
    M.ExactAt F (τ', i) (sndPt k₀ (sqZ M F zb H k₀ τ ca cb t))
      (if τ' = τ then H τ * (1 + Matrix.single cb ca t) else H τ') := by
  refine ⟨fun k => by rw [basePart_snd hk₀]; exact hn k, fun k hk m => ?_⟩
  rw [basePart_snd hk₀]
  by_cases hkk : k = k₀
  · subst hkk
    have hp : (τ', i) = (τ, a) := M.blk_inj _ _ _ hk hk₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [snd_sqZ_self, flagZ_step hk₀, if_pos rfl, Function.update_self]
  · rw [snd_sqZ_ne hkk, flagZ_step hk]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hτ : τ' = τ
    · subst hτ
      have hia : i ≠ a := by
        rintro rfl
        exact hkk (Option.some_injective _ (hk.symm.trans hk₀))
      rw [if_pos rfl, minorIJ_mul_one_add_single _ _ _ hlt (hiff i hia)]
    · rw [if_neg hτ]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
