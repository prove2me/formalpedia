-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.Rd_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:55:32.723524+00:00
-- url     : https://prove2.me/submissions/9fdb8be7-254f-4e87-adde-f6be71c8b5f4

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_c2.hex_cb.Thm_GlobalTheory_CompanionTheory_GelLevi_fderiv_of_left
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_CompanionTheory_RCalc_mul_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution {x : Mat n → V} (hx : ContDiffOn ℝ ∞ x (GLs n)) {u : Mat n} (hu : u ∈ GLs n)
    (hinv : ∀ g ∈ GLs n, x (u * g) = x g) (X : Mat n) {g : Mat n} (hg : g ∈ GLs n) :
    Rd X x (u * g) = Rd X x g := by
  have hd : DifferentiableAt ℝ x (RCalc.mulL u g) := RCalc.differentiableAt_of_smooth hx (RCalc.mul_mem_GLs hu hg)
  have e : (fun y => x (RCalc.mulL u y)) =ᶠ[nhds g] x :=
    Filter.eventuallyEq_of_mem (RCalc.isOpen_GLs.mem_nhds hg) fun y hy => hinv y hy
  have h := fderiv_of_left (RCalc.mulL u) hd e (g * X)
  have e2 : u * g * X = RCalc.mulL u (g * X) := mul_assoc u g X
  show fderiv ℝ x (u * g) (u * g * X) = fderiv ℝ x g (g * X)
  rw [e2]
  exact h.symm
end GlobalTheory.CompanionTheory.GelLevi
