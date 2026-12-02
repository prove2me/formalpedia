-- Prove2me | solution 1 for Besicovitch.setEDist_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:43.880182+00:00
-- url     : https://prove2.me/submissions/c7a862e8-85df-4c0d-97db-20260d01d790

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
theorem _root_.solution (s t : Set X) : setEDist s t = setEDist t s := by
  apply le_antisymm
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    simpa [edist_comm] using setEDist_le_edist_of_mem (s := s) (t := t) hx hy
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    simpa [edist_comm] using setEDist_le_edist_of_mem (s := t) (t := s) hy hx
end Besicovitch
