-- Prove2me | solution 1 for GlobalTheory.SelfUnif.val_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:54.910961+00:00
-- url     : https://prove2.me/submissions/277c5583-1e3f-41d6-9f4a-47fc16f5d95a

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
namespace GlobalTheory.SelfUnif
theorem _root_.solution {Z : Scheme.{0}} (r : Z ⟶ (TK R).left) (z : Z) {J} (hJ : Good D.toPre.P.L z J) :
    val (D.toPre.tau 0 0) r z J = 1 ∧ val (D.toPre.psi 0) r z J * val D.toPre.rigK r z J = 1 := by
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (r ≫ jK R)
  let ρ : T ⟶ TK R := Over.homMk r rfl
  have v : ∀ a b : D.toPre.X, val (D.toPre.tau a b) r z J = val (D.toPre.tau 0 0) r z J := fun a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have v' : ∀ a : D.toPre.X, val (D.toPre.psi a) r z J = val (D.toPre.psi 0) r z J := fun a => by
    rw [Subsingleton.elim a 0]
  have c := val_cub D.toPre.cub ρ (z := z) hJ (toUnit _ ≫ D.toPre.c 0) (toUnit _ ≫ D.toPre.c 0) (toUnit _ ≫ D.toPre.c 0)
  rw [show cubV D.toPre.cub (T := T) z J (ρ ≫ toUnit _ ≫ D.toPre.c 0) (ρ ≫ toUnit _ ≫ D.toPre.c 0)
    (ρ ≫ toUnit _ ≫ D.toPre.c 0) = 1 by rw [c_one, comp_one, (isCub_cubV D.toPre.cub (T := T) hJ).face]] at c
  have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (v _ _) c)).symm.trans
    ((val_corr hJ (D.tau_bimult 0 0 0) r).trans (val_mul hJ _ _ _))
  have h := (mul_left_cancel e).symm
  refine ⟨h, ?_⟩
  have t := (val_mul hJ _ _ r).symm.trans h
  rw [val_mul hJ, val_mul hJ, val_inv, val_inv, v', mul_inv_cancel, _root_.one_mul, ← mul_inv] at t
  exact inv_eq_one.1 t
end GlobalTheory.SelfUnif
