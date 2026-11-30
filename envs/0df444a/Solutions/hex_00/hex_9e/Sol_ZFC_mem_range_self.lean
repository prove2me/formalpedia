-- Prove2me | solution 1 for ZFC.mem_range_self
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:59:02.881403+00:00
-- url     : https://prove2.me/submissions/83851ab3-c122-4145-9858-0edec43332db

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic


universe u

variable {α : Type*} [Small.{u} α]
namespace ZFC

theorem _root_.solution (f : α → ZFC.{u}) (a : α) : f a ∈ range f := by
  first | exact _root_.ZFSet.mem_range_self | (apply _root_.ZFSet.mem_range_self <;> assumption)


end ZFC
