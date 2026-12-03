-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.foldr_gvT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:58:01.29197+00:00
-- url     : https://prove2.me/submissions/fefd1312-8ded-4c3d-ae94-e9ec59678abe

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_2a.hex_60.Thm_Formalism_IndefR_SchurOrthogonalityAlt_foldr_gvT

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ X ∈ l, X ∈ lieAt V τ) :
    ∃ c : ℝ, ∀ w, ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖ ≤ c * ‖w‖ := by
  obtain ⟨Ψ, -, -, e⟩ := foldr_gvT M τ l hl Φ hΦ hΦc
  exact ⟨_, fun w => by rw [e w]; exact gvT_norm_le M τ Ψ w⟩
end Formalism.IndefR.SchurOrthogonalityAlt
