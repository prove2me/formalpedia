-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo.wPhi_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:51.245302+00:00
-- url     : https://prove2.me/submissions/a2b91ab2-e9ea-4acc-ba7d-43948dc2d11b

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_a8.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirst
import Theorems.hex_47.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_wH
import Theorems.hex_80.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_wH_snd
import Theorems.hex_20.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_flagZ
import Theorems.hex_2d.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_wB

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N) (F : FrameData ι Ψ N M.Ω M.blk) (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X) (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)), IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h → ∀ p, AnalyticOnNhd ℂ (fun w => wPhi M F bl h ε k₀ τ ca cb w p) (wD ε V) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d Rb τ a b k₀ ca cb F kb V bl r h ε hctx p
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, hbl, hvl, -⟩, -, -, -⟩ := hctx
  have hB : AnalyticOnNhd ℂ (wB ε) (wD ε V) := analytic_wB ε V
  have hmaps : Set.MapsTo (wB ε) (wD ε V) V := fun w hw => hw
  have hzb : ∀ q, AnalyticOnNhd ℂ (fun w => bl (wB ε w) q) (wD ε V) := fun q => (hbl q).comp hB hmaps
  have hval : ∀ q I, AnalyticOnNhd ℂ (fun w => valAt M.x (F.u q I) (bl (wB ε w))) (wD ε V) :=
    fun q I => (hvl q I).comp hB hmaps
  obtain ⟨o, m⟩ := p
  cases o with
  | some k =>
    exact analytic_flagZ M F (fun w => bl (wB ε w)) (fun w τ' => wH h ε τ' w) hzb hval
      (fun τ' a' b' => analytic_wH _ h ε τ' a' b') ⟨k, m⟩
  | none =>
    refine analytic_flagZ M F (fun w => bl (wB ε w))
      (fun w => Function.update (fun τ' => wH h ε τ' w) τ (wH h ε τ w * (1 + Matrix.single cb ca (wT ε w))))
      hzb hval ?_ ⟨k₀, m⟩
    intro τ' a' b'
    by_cases hτ : τ' = τ
    · have hfun : (fun w => Function.update (fun τ'' => wH h ε τ'' w) τ
          (wH h ε τ w * (1 + Matrix.single cb ca (wT ε w))) τ' a' b') =
          fun w => (wH h ε τ w * (1 + Matrix.single cb ca (wT ε w))) a' b' := by
        funext w
        rw [Function.update_apply, if_pos hτ]
      rw [hfun]
      exact analytic_wH_snd _ h ε τ ca cb a' b'
    · have hfun : (fun w => Function.update (fun τ'' => wH h ε τ'' w) τ
          (wH h ε τ w * (1 + Matrix.single cb ca (wT ε w))) τ' a' b') = fun w => wH h ε τ' w a' b' := by
        funext w
        rw [Function.update_apply, if_neg hτ]
      rw [hfun]
      exact analytic_wH _ h ε τ' a' b'
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
