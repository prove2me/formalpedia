-- Prove2me | solution 1 for QseriesFormalization.Ch10.sameIdeal_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:20:33.092703+00:00
-- url     : https://prove2.me/submissions/6ff51ba1-9fc4-4ab9-b87d-336c096e8076

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_47.hex_ba.Thm_QseriesFormalization_Ch10_sameIdeal_iff_exists_norm_one_mul

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {x y z : PhiInt}
    (hxy : sameIdeal x y) (hyz : sameIdeal y z) : sameIdeal x z := by
  rw [sameIdeal_iff_exists_norm_one_mul] at hxy hyz ⊢
  rcases hxy with ⟨u, hu, rfl⟩
  rcases hyz with ⟨v, hv, rfl⟩
  refine ⟨v * u, ?_, by ring⟩
  rw [PhiInt.norm_mul, hu, hv]
  ring
end QseriesFormalization.Ch10
