-- Prove2me | solution 1 for ZFC.mem_union
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:29:49.455109+00:00
-- url     : https://prove2.me/submissions/d4f04a0c-ef80-4466-8ef1-d96a382739c6

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u

variable {x y z : ZFC.{u}}
namespace ZFC

theorem _root_.solution : z ∈ x ∪ y ↔ z ∈ x ∨ z ∈ y := by
  exact _root_.ZFSet.mem_union


end ZFC
