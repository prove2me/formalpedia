-- Prove2me | solution 1 for SphereOddDegree.eq_projLiftPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:27.09449+00:00
-- url     : https://prove2.me/submissions/f92761a8-13f9-4a31-97df-a166c57a2088

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)
namespace SphereOddDegree
theorem _root_.solution {Γ : C(unitInterval, Sphere n)}
    (hΓ : proj n ∘ Γ = γ) (hΓ0 : Γ 0 = e) : Γ = projLiftPath n γ e h :=
  ((proj_isCoveringMap n).eq_liftPath_iff' h).mpr ⟨hΓ, hΓ0⟩
end SphereOddDegree
