-- Prove2me | solution 1 for GlobalTheory.CoordCompare.wVal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:40:15.395933+00:00
-- url     : https://prove2.me/submissions/4983c632-0604-4b3c-aa20-f729a4be0608

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_28.hex_88.Thm_GlobalTheory_TorusCoord_im_one
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordCompare
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
open TorusCoord
variable (g : GtCoord I D e G) (g' : GtCoord I D' e G) (Φ : D'.P.A ⟶ D.P.A) (hp : g'.pG ≫ Φ = g.pG)
  (χ : D.X) (χ' : D'.X)
variable (w : LB.Iso D'.P.L (D.P.L.pull Φ.left))
namespace GlobalTheory.CoordCompare
theorem _root_.solution {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (z : Z.left) (J) (J') :
    wVal g' Φ χ' w (1 : Z ⟶ thickObj R I e G).left z J J' = 1 := by
  let T := (Over.map (thick R I e)).obj Z
  let f : (Z.left ⟶ D'.P.A.left) → (Z.left.presheaf.stalk z)ˣ :=
    fun ψ => gw w ψ z (J (ψ ≫ Φ.left)) (J' ψ)
  have e0 : ∀ k, (1 : Z ⟶ thickObj R I e G).left ≫ D'.Oφ g'.pG χ' k = D'.Oφ (1 : T ⟶ D'.P.A) χ' k :=
    fun k => (WeightPf.Oφ_comp ((Over.map (thick R I e)).map 1) g'.pG χ' k).trans
      (congrArg (D'.Oφ · χ' k) (im_one g'))
  refine (Finset.prod_congr rfl fun k _ => congrArg (fun ψ => f ψ ^ Oinvε k) (e0 k)).trans ?_
  rw [Fin.prod_univ_four]
  show f ((1 : T ⟶ D'.P.A) * (toUnit T ≫ D'.c χ')).left ^ (-1 : ℤ) * f (toUnit T ≫ D'.c χ').left ^ (1 : ℤ) *
    f (1 : T ⟶ D'.P.A).left ^ (1 : ℤ) * f (1 : T ⟶ D'.P.A).left ^ (-1 : ℤ) = 1
  rw [_root_.one_mul]
  simp
end GlobalTheory.CoordCompare
