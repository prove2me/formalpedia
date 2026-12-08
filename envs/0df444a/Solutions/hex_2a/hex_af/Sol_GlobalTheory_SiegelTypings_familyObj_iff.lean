-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.familyObj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:50:17.866321+00:00
-- url     : https://prove2.me/submissions/2ef6bc29-7a50-443b-98bc-09868af27a56

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_d4.hex_fe.Thm_P2M_GlobalTheory_SiegelTypings_family_iff__6a09828e822b
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_SiegelTypings_familyTriple_congr
import Theorems.hex_9e.hex_7d.Thm_GlobalTheory_SiegelTypings_zetaZPUnit_val
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_SiegelTypings_zetaZPUnit_pow
import Theorems.hex_69.hex_87.Thm_GlobalTheory_SiegelTypings_zeta_units
import Theorems.hex_c0.hex_df.Thm_GlobalTheory_SiegelTypings_isSiegelFamily_def
import Theorems.hex_c9.hex_2b.Thm_GlobalTheory_SiegelTypings_isUnit_zp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h p M : ℕ}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution (hp : p.Prime) (hM : 2 ≤ M) (hc : M.Coprime p) {X : Scheme.{0}} {s : X ⟶ Sp (ZP p M)}
    (u : SiegPre h M (zetaZP p M) s) : FamilyObj p u ↔
      IsSiegelFamily h p (M := M) (by omega) X (s ≫ spMap (Subring.inclusion (zp_eq_cycloLocal hp M).ge))
        u.A u.P (lvOf u) := by
  have h0 : M ≠ 0 := by omega
  have hu := isUnit_zp hp hc
  exact (family_iff' p (zetaZPUnit_val p h0) hp.ne_zero hM (zetaZPUnit_pow p h0) hu u).trans
    ((familyTriple_congr p (zp_eq_cycloLocal hp M) _ _ (zeta_units p h0) s u.A u.P (lvOf u)).trans
      (isSiegelFamily_def h0 _ _ _ _ _).symm)
end GlobalTheory.SiegelTypings
