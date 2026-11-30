-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.comm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:41.205625+00:00
-- url     : https://prove2.me/submissions/3efef342-4167-4d3b-9466-325d8b3e7886

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_ca.hex_75.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cls_mem
import Theorems.hex_18.hex_81.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_cls_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {μ}
variable {Ω : Msob μ V →ₗ[ℂ] Msob μ V} {T : Lp V 2 μ →L[ℂ] Lp V 2 μ} [CompleteSpace V]
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (hC : ClsFacts) (hO : SobOps) (hL : LgFacts) (hU : Unimod) (hR : RCalc)
    (F : FCalc (Lp V 2 μ) (Msob μ V) Ω T) (hrep : ∀ x ∈ Msob μ V, ∃ f, Sob μ f ∧ cls μ f = x)
    (hΩ : ∀ (f : Mat n → V) (hf : cls μ f ∈ Msob μ V), Sob μ f → (Ω ⟨cls μ f, hf⟩ : Lp V 2 μ) = cls μ (Om f))
    (S : Lp V 2 μ →L[ℂ] Lp V 2 μ) (A : V →L[ℂ] V) (h : G n)
    (hS : ∀ f : Mat n → V, Sob μ f → S (cls μ f) = cls μ (fun y => A (f (y * h.val)))) (g : C₀(ℝ, ℂ)) :
    S * F.Φ g = F.Φ g * S := by
  refine F.comm S (fun x => ?_) g
  obtain ⟨f, hf, hx⟩ := hrep x x.2
  obtain ⟨hOm, -, -, -, htr⟩ := hO n μ V hL hU hR f hf
  obtain ⟨hs1, hs2⟩ := htr h A
  have hxe : x = ⟨cls μ f, cls_mem μ hf⟩ := Subtype.ext hx.symm
  refine ⟨⟨_, cls_mem μ hs1⟩, ?_, ?_⟩
  · rw [← hx, hS f hf]
  · rw [hΩ _ _ hs1, hxe, hΩ _ _ hf, hS _ hOm]
    exact cls_congr hC hU hs2
end GlobalTheory.CompanionTheory.WaveFc.Asm
