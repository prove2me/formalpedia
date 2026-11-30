-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_ncard_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:39.098126+00:00
-- url     : https://prove2.me/submissions/ba9d44df-6c1f-4d54-b60b-a1645e1d456f

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
import Theorems.hex_a9.hex_86.Thm_SphereOddDegree_proj_fiber_ncard

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).ncard = 2 := by
  obtain ⟨x, rfl⟩ := RP.exists_rep q
  exact proj_fiber_ncard x
end SphereOddDegree
