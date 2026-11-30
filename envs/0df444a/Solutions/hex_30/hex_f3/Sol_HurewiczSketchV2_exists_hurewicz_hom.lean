-- Prove2me | solution 1 for HurewiczSketchV2.exists_hurewicz_hom
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:00:50.562406+00:00
-- url     : https://prove2.me/submissions/8c6c8fa8-3731-4b96-812e-a5f1756bbff0

import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Mathlib.Tactic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false


namespace HurewiczSketchV2

/-- Existence of the Hurewicz homomorphism in degree `r = n+2`.

For `r ≥ 2` and any pointed space `(Y,y)`, there is a canonical additive homomorphism
`h : π_r(Y,y) → H_r(Y;ℤ)`, the Hurewicz map.  On a based map `S^r → Y` representing
an element of `π_r`, it takes the homology class of the corresponding singular cycle;
it is a group homomorphism because `π_r` is abelian for `r ≥ 2`.  This child records only
the existence of this canonical additive map; bijectivity under the reduced-CW hypotheses
is the content of the two companion children. -/
theorem _root_.solution (n : ℕ) (Y : TopCat) (y : Y) :
    Nonempty (Additive (HomotopyGroup.Pi (n + 2) Y y) →+ SP4Homology.H (n + 2) Y)  := by
  intros
  exact instNonemptyOfInhabited


end HurewiczSketchV2
