-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gvT_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:37.135288+00:00
-- url     : https://prove2.me/submissions/b3552360-2f22-46f1-805c-b042f484ed0f

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_f2.hex_f4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvT_smooth
import Theorems.hex_12.hex_77.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sum_map_norm_nonneg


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
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) {ℓ : M.H τ →ₗ[ℂ] ℂ}
    {L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))} {C c : ℝ}
    (hC : ∀ w, SmoothVec (lieAt V τ) (M.rep τ) w →
      ‖ℓ w‖ ≤ C * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) w‖).sum)
    (hc : ∀ w, (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖).sum ≤ c * ‖w‖) (w : M.H τ) :
    ‖ℓ (gvT M τ Φ w)‖ ≤ |C| * c * ‖w‖ := by
  have h1 := hC _ (gvT_smooth M τ hΦ hΦc w)
  have h0 := sum_map_norm_nonneg (σ := M.rep τ) L (gvT M τ Φ w)
  calc ‖ℓ (gvT M τ Φ w)‖ ≤ C * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖).sum := h1
    _ ≤ |C| * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (gvT M τ Φ w)‖).sum :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * (c * ‖w‖) := mul_le_mul_of_nonneg_left (hc w) (abs_nonneg C)
    _ = |C| * c * ‖w‖ := by ring
end Formalism.IndefR.SchurOrthogonalityAlt
