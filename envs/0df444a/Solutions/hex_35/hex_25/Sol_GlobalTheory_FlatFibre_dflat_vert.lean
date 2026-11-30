-- Prove2me | solution 1 for GlobalTheory.FlatFibre.dflat_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:05.864543+00:00
-- url     : https://prove2.me/submissions/a1bc44b3-b91c-4d91-b862-e04fb12bb229

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Theorems.hex_9b.hex_3e.Thm_GlobalTheory_FlatFibre_flat_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {P : Pt E g} (hP : P ∈ cov B g) (v : Fin g → ℂ) :
    dflat τ P (0, v) = flatOf (τ P.1) v := by
  have hd := flat_differentiableAt hτ hP
  let L : (Fin g → ℂ) →L[ℝ] Fl g := LinearMap.toContinuousLinearMap (flatOfLin (τ P.1))
  have h1 : HasFDerivAt (fun z => flat τ (P.1, z)) L P.2 := by
    have : (fun z => flat τ (P.1, z)) = L := by funext z; rfl
    rw [this]
    exact L.hasFDerivAt
  have hin : HasFDerivAt (fun z : Fin g → ℂ => (P.1, z))
      ((0 : (Fin g → ℂ) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (Fin g → ℂ))) P.2 :=
    (hasFDerivAt_const P.1 P.2).prodMk (hasFDerivAt_id P.2)
  have hd' : DifferentiableAt ℝ (flat τ) (P.1, P.2) := hd
  have h2 := hd'.hasFDerivAt.comp P.2 hin
  have h3 := congrArg (fun T => T v) (h1.unique h2)
  simpa [dflat, L, flatOfLin] using h3.symm
end GlobalTheory.FlatFibre
