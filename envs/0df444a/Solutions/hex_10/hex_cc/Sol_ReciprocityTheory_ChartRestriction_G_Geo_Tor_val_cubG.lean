-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.val_cubG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:53:25.724407+00:00
-- url     : https://prove2.me/submissions/43488ce5-463c-46f7-bc9d-91acac9f9791

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T T' : Over S}
attribute [local semireducible] cubG cubφ cubε

namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (ρ : T' ⟶ T) {z : T'.left} {J} (hJ : Good L.L z J) (x x' y : T ⟶ A) :
    val (cubG c x x' y) ρ.left z J = cubV c z J (ρ ≫ x) (ρ ≫ x') (ρ ≫ y) := val_cub c ρ hJ x x' y
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
