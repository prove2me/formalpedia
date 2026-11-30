-- Prove2me | solution 1 for ZFC.sep_subset
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:19.320448+00:00
-- url     : https://prove2.me/submissions/bafdd1dc-06d6-460d-b00a-9b1f785bfae9

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x : ZFC.{u}} {p : ZFC.{u} → Prop} : ZFC.sep p x ⊆ x := by
  exact _root_.ZFSet.sep_subset


end ZFC
