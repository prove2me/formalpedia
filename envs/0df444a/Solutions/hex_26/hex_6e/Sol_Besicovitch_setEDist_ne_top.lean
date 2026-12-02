-- Prove2me | solution 1 for Besicovitch.setEDist_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:11.199155+00:00
-- url     : https://prove2.me/submissions/36183ca2-a074-4974-aec2-c8d290213742

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Theorems.hex_28.hex_34.Thm_Besicovitch_setEDist_le_edist_of_mem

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
    (hu : u.Nonempty) (hv : v.Nonempty) : setEDist u v ≠ ∞ := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  exact ne_top_of_le_ne_top (edist_ne_top x y) (setEDist_le_edist_of_mem hx hy)
end Besicovitch
