-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.symLiftN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:06.699456+00:00
-- url     : https://prove2.me/submissions/a4d92b43-2f42-4dcc-b8c3-2f9a6c25d559

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Theorems.hex_fe.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_univ_isAb
import Theorems.hex_75.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_pow
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_a9.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_symLift_odd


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} (Xo : Moduli D l)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) {N : ℕ} (hN : Odd N) {T : Over Xo.X} (t : T ⟶ Xo.univ.t.G) (ht : t ^ (N ^ 2) = 1) :
    ∃ U : ThetaGrp Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) T, SymLift Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (N ^ 2) t U :=
  exists_symLift_odd Xo.univ.t.cub hG (univ_isAb Xo) Xo.univ.t.sym t (k := N ^ 2) (by push_cast; rfl) hN.pow hN.pow ht ht
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
