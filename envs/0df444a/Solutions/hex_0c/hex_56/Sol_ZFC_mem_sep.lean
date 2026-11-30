-- Prove2me | solution 1 for ZFC.mem_sep
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:29.170136+00:00
-- url     : https://prove2.me/submissions/43207bd1-595a-4004-ba83-4cc5e9ab46ce

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {p : ZFC.{u} → Prop} {x y : ZFC.{u}} : y ∈ ZFC.sep p x ↔ y ∈ x ∧ p y := by
  exact _root_.ZFSet.mem_sep


end ZFC
