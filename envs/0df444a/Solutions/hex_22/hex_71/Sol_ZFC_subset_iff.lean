-- Prove2me | solution 1 for ZFC.subset_iff
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:48:34.736499+00:00
-- url     : https://prove2.me/submissions/803c41f4-e484-4d3b-bbb3-a854fc250329

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution {x y : PSet} : mk x ⊆ mk y ↔ x ⊆ y := by
  exact _root_.ZFSet.subset_iff


end ZFC
