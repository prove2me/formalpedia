-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:23.58814+00:00
-- url     : https://prove2.me/submissions/64253a46-9925-4683-9ae6-fe02c0710f44

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_0e.hex_4d.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_comm_rR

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
theorem _root_.solution (hC : ClsFacts) (hO : SobOps) (hL : LgFacts) (hU : Unimod) (hR : RCalc) (hSG : SobG) (hP : PresSob)
    (F : FCalc (Lp V 2 μ) (Msob μ V) Ω T) (hrep : ∀ x ∈ Msob μ V, ∃ f, Sob μ f ∧ cls μ f = x)
    (hΩ : ∀ (f : Mat n → V) (hf : cls μ f ∈ Msob μ V), Sob μ f → (Ω ⟨cls μ f, hf⟩ : Lp V 2 μ) = cls μ (Om f))
    (g : C₀(ℝ, ℂ)) {f : Mat n → V} (hf : Sob μ f) :
    ∃ f', Sob μ f' ∧ cls μ f' = F.Φ g (cls μ f) ∧ ∀ w, cls μ (Rw w f') = F.Φ g (cls μ (Rw w f)) :=
  hP n μ V (F.Φ g) hL hU hR hSG (comm_rR hC hO hL hU hR F hrep hΩ g) f hf
end GlobalTheory.CompanionTheory.WaveFc.Asm
