-- Prove2me | solution 1 for Besicovitch.setEDist_toReal_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:44.361149+00:00
-- url     : https://prove2.me/submissions/4d415bb3-17fe-41d5-a391-bdbd5c39a7d3

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Theorems.hex_26.hex_6e.Thm_Besicovitch_setEDist_ne_top

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution {Y : Type*} [PseudoMetricSpace Y] {u v : Set Y}
    (hu : u.Nonempty) (hv : v.Nonempty) (hpos : 0 < setEDist u v) :
    0 < (setEDist u v).toReal := by
  exact ENNReal.toReal_pos hpos.ne' (setEDist_ne_top hu hv)
end Besicovitch
