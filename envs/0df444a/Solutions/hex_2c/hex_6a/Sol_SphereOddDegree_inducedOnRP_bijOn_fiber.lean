-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_bijOn_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:53:20.163308+00:00
-- url     : https://prove2.me/submissions/635f3429-75f3-48be-930a-50fc71a613e9

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
import Theorems.hex_f9.hex_0f.Thm_SphereOddDegree_inducedOnRP_mapsTo_fiber
import Theorems.hex_27.hex_c5.Thm_SphereOddDegree_inducedOnRP_image_fiber
import Theorems.hex_7e.hex_3f.Thm_SphereOddDegree_inducedOnRP_injOn_fiber

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (q : RP n) :
    Set.BijOn f (proj n ⁻¹' {q}) (proj n ⁻¹' {inducedOnRP f hf q}) := by
  obtain ⟨x, rfl⟩ := RP.exists_rep q
  exact ⟨inducedOnRP_mapsTo_fiber f hf (proj n x), inducedOnRP_injOn_fiber f hf x,
    (inducedOnRP_image_fiber f hf x).ge⟩
end SphereOddDegree
