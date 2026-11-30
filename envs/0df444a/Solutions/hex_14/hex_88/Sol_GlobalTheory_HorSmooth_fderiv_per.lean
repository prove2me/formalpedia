-- Prove2me | solution 1 for GlobalTheory.HorSmooth.fderiv_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:54.604401+00:00
-- url     : https://prove2.me/submissions/7912408a-03dd-4bb0-89d2-7cee1922751b

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HorSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (x : Fl g) (v : E) :
    fderiv ℂ (fun b' => per (τ b') x) b v =
      fun j => ∑ i, (x (Sum.inl i) : ℂ) * fderiv ℂ (fun b' => τ b' i j) b v := by
  have hd : ∀ i j, DifferentiableAt ℂ (fun b' => τ b' i j) b := fun i j =>
    (hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hb)
  have hH : HasFDerivAt (fun b' => per (τ b') x)
      (ContinuousLinearMap.pi fun j =>
        ∑ i, (x (Sum.inl i) : ℂ) • fderiv ℂ (fun b' => τ b' i j) b) b := by
    refine hasFDerivAt_pi.2 fun j => ?_
    have : (fun b' => per (τ b') x j) =
        fun b' => (∑ i, (x (Sum.inl i) : ℂ) * τ b' i j) + (x (Sum.inr j) : ℂ) := by
      funext b'
      simp [per, Matrix.vecMul, dotProduct]
    rw [this]
    refine (HasFDerivAt.fun_sum fun i _ => ?_).add_const _
    exact (hd i j).hasFDerivAt.const_mul _
  rw [hH.fderiv]
  funext j
  simp
end GlobalTheory.HorSmooth
