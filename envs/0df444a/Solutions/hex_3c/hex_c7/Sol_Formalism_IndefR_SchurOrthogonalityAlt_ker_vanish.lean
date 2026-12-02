-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.ker_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:39.388154+00:00
-- url     : https://prove2.me/submissions/85a75405-8e33-469d-8921-7517292a8248

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (Z m : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hne : fderiv ℝ Φ (NormedSpace.exp (t • -Z) * m) (NormedSpace.exp (t • -Z) * -Z * m) ≠ 0) :
    NormedSpace.exp (t • -Z) * m ∈ tsupport Φ := by
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h0
  apply hne
  rw [h0]
  rfl
end Formalism.IndefR.SchurOrthogonalityAlt
