-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.deadM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:52.471487+00:00
-- url     : https://prove2.me/submissions/f8391a23-3873-4985-ada9-22858e9c5c9e

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_f5.hex_1a.Thm_PositivityTheory_ThKEnd_Cusp_dead
import Theorems.hex_7b.hex_f2.Thm_PositivityTheory_ThKEnd_Cusp_intM_compact
import Theorems.hex_d3.hex_df.Thm_PositivityTheory_ThKEnd_Cusp_intM_open
import Theorems.hex_f9.hex_3f.Thm_PositivityTheory_ThKEnd_Cusp_loc_neBot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable {ψ : AddChar k ℂ} {i₀ i₁ i₂ : Fin d} {ξ : kˣ →* ℂˣ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ}
theorem solution {U : Set (Matrix (Fin n) (Fin d) k)} (hU : Kills l U) (Y₀ : Matrix (Fin n) (Fin d) k)
    (A B : Matrix (Fin n) (Fin d) k → Matrix (Fin n) (Fin d) k →ₗ[k] Matrix (Fin n) (Fin d) k)
    (hA : ∀ v, ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => A p.1 p.2) (Y₀, v))
    (hB : ∀ v, ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => B p.1 p.2) (Y₀, v))
    (hA0 : ∀ v, A Y₀ (A Y₀ v) = 0) (hB0 : ∀ v, B Y₀ (B Y₀ v) = 0) (hAB : ∀ v, A Y₀ (B Y₀ v) = B Y₀ (A Y₀ v))
    (h : ∀ᶠ Y in 𝓝 Y₀, Y ∉ U → ((∀ v, A Y (A Y v) = 0) ∧ (∀ v, B Y (B Y v) = 0) ∧ Y + B Y Y + A Y (Y + B Y Y) = Y ∧
      ∃ c : ℂ, c ≠ 1 ∧ ∀ φ ∈ SB (Matrix (Fin n) (Fin d) k), l (fun y => φ (y + B Y y + A Y (y + B Y y))) = c * l φ)) :
    ∃ Ω ∈ 𝓝 Y₀, Kills l Ω := by
  haveI := loc_neBot k
  exact dead (V := Matrix (Fin n) (Fin d) k) (k := k) (Λ₀ := intM k n d) (intM_open (k := k) (n := n) (d := d))
    (intM_compact (k := k) (n := n) (d := d)) l hU Y₀ A B hA hB hA0 hB0 hAB (h.mono fun Y hY => or_iff_not_imp_left.2 hY)
