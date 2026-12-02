-- Prove2me | solution 1 for Besicovitch.ForcesOneRectifiability.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:41.494859+00:00
-- url     : https://prove2.me/submissions/293f8a5b-78bf-4e60-9e44-b5b434413054

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
namespace ForcesOneRectifiability
theorem _root_.solution {β β' : ℝ≥0∞} (h : β ≤ β')
    (hβ : ForcesOneRectifiability X β) : ForcesOneRectifiability X β' := by
  intro s hs hfinite hdensity
  exact hβ s hs hfinite (hdensity.mono fun _ hx ↦ h.trans hx)
end ForcesOneRectifiability
end Besicovitch
