-- Prove2me | solution 1 for GlobalTheory.UU.TorMul.torPt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:18.835868+00:00
-- url     : https://prove2.me/submissions/0ea678e2-18be-41e2-80be-594bae1e2827

import Mathlib
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_UU_TorMul_push_inj
import Theorems.hex_78.hex_cf.Thm_GlobalTheory_UU_TorMul_push_surj
import Theorems.hex_07.hex_44.Thm_GlobalTheory_UU_TorMul_coord_inv
import Theorems.hex_e9.hex_f4.Thm_GlobalTheory_UU_TorMul_torPt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TorMul
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (U : PreU I D A G) {W : Type} [CommRing W] [Algebra R W]
namespace GlobalTheory.UU.TorMul
theorem _root_.solution (hG : GlobalFnsSt) {a : Multiplicative D.X →* Wˣ} {x : TA R W ⟶ G}
    (h : U.TorPt a x) : U.TorPt a⁻¹ x⁻¹ := by
  refine (torPt_iff U _ _).2 fun e T ρ y hy => ?_
  obtain ⟨p, hp⟩ := push_surj e T (ρ ≫ x)
  obtain rfl : y = p⁻¹ := push_inj e T (by rw [hy, map_inv, hp]; exact map_inv (preHom ρ) x)
  exact coord_inv _ _ hG ((torPt_iff U _ _).1 h e T ρ p hp)
end GlobalTheory.UU.TorMul
