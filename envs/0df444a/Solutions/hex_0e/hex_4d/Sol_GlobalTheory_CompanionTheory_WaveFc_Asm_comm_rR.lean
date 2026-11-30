-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.comm_rR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:03:44.335245+00:00
-- url     : https://prove2.me/submissions/05912c21-b2d2-408f-90ff-240ffa556796

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_31.hex_dc.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_rR_cls
import Theorems.hex_2c.hex_9e.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_comm_of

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
    (g : C₀(ℝ, ℂ)) (h : G n) : F.Φ g * rR μ V h = rR μ V h * F.Φ g :=
  (comm_of hC hO hL hU hR F hrep hΩ (rR μ V h) (ContinuousLinearMap.id ℂ V) h
    (fun _ hf => rR_cls hC hO hL hU hR hf h) g).symm
end GlobalTheory.CompanionTheory.WaveFc.Asm
