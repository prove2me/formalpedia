-- Prove2me | solution 1 for ZFC.pair_inj
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:47:56.633243+00:00
-- url     : https://prove2.me/submissions/6adb5880-9e9f-4b6f-8d4f-afedb63d636e

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod
import Theorems.hex_06.hex_33.Thm_ZFC_pair_injective


universe u
namespace ZFC

theorem _root_.solution {x y x' y' : ZFC} : pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  exact ZFC.pair_injective.eq_iff


end ZFC
