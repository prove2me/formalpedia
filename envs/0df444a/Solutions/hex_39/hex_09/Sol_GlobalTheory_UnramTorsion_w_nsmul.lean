-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.w_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:11:52.647614+00:00
-- url     : https://prove2.me/submissions/925f668c-f5e4-4409-b40a-35bfda46c4b5

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_cc.hex_0b.Thm_GlobalTheory_UnramTorsion_w_th
import Theorems.hex_72.hex_54.Thm_GlobalTheory_TorusExt_add_val
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_TorusExt_nsmul_b
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_TorusExt_zero_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable {T : Over (Spec (CommRingCat.of R))} (ρ : TF (R := R) F ⟶ T) {z : (TF (R := R) F).left}
  {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J) {U : Type} [CommGroup U]
  (w : ((TF (R := R) F).left.presheaf.stalk z)ˣ →* U)
  (hw : ∀ (Y : Scheme.{0}) (K : Type) [Fintype K] (φ : K → (Y ⟶ D.P.A.left)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb D.P.L φ ε)) (r : T.left ⟶ Y), w (val t (ρ.left ≫ r) z J) = 1)
include hJ hw
namespace GlobalTheory.UnramTorsion
theorem _root_.solution (g : GtPtF D F) (b : T ⟶ D.P.A) (hb : ρ ≫ b = g.b) (χ : D.X) (k : ℕ) :
    w (charVal (k • g) χ z J) = w (charVal g χ z J) ^ k := by
  induction k with
  | zero => rw [zero_nsmul, zero_val χ hJ, map_one, pow_zero]
  | succ k ih =>
    have e := congrArg w (add_val (k • g) g χ hJ)
    have hk : (k • g).b = ρ ≫ b ^ k := by rw [nsmul_b, ← hb]; exact (map_pow (preHom ρ) _ _).symm
    have e' : w (th D z J (cP D _ χ) (k • g).b g.b) = 1 := by
      rw [hk, ← hb, ← comp_cP D ρ]; exact w_th ρ w hw _ _ _
    rw [map_mul, map_mul, e', _root_.mul_one, ih] at e
    rw [succ_nsmul, e, pow_succ]
end GlobalTheory.UnramTorsion
