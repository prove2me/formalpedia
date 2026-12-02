-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.norm_sub_radius_le_infDist_of_ball_subset_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:59.22401+00:00
-- url     : https://prove2.me/submissions/17f8c435-ec7c-4ebe-950f-0ce45cf474f2

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ}
    {s : Set (Ambient d)} {c y : Ambient d} {r : ℝ} (hs : s.Nonempty)
    (hball : ball c r ⊆ sᶜ) :
    r - ‖y - c‖ ≤ infDist y s := by
  rw [Metric.le_infDist hs]
  intro b hb
  have hbnot : b ∉ ball c r := fun hbmem ↦ (hball hbmem) hb
  have hrb : r ≤ dist b c := by
    simpa [Metric.mem_ball, not_lt] using hbnot
  have htriangle : dist b c ≤ dist b y + dist y c := dist_triangle _ _ _
  rw [sub_le_iff_le_add]
  calc
    r ≤ dist b c := hrb
    _ ≤ dist b y + dist y c := htriangle
    _ = dist y b + ‖y - c‖ := by
      rw [dist_comm b y, dist_eq_norm y c]
end MathLeanVanishingHorizonBoundaryReg.Internal
