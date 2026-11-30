-- Prove2me | solution 1 for ZFC.omega_zero
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:50:25.079867+00:00
-- url     : https://prove2.me/submissions/19a61e55-14b0-4a5b-b31f-f50b56dd3854

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega


universe u
namespace ZFC

theorem _root_.solution : ∅ ∈ omega := by
  exact _root_.ZFSet.omega_zero


end ZFC
