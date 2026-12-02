-- Prove2me | solution 1 for Besicovitch.setEDist_le_edist_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:45.372809+00:00
-- url     : https://prove2.me/submissions/206219fd-425c-45be-a0da-7f72487eeb99

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    setEDist s t ≤ edist x y := by
  exact iInf_le_of_le x <| iInf_le_of_le hx <| iInf_le_of_le y <| iInf_le_of_le hy le_rfl
end Besicovitch
