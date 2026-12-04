-- Prove2me | solution 1 for GlobalTheory.oLinear_matrix_of_unifPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:18.684175+00:00
-- url     : https://prove2.me/submissions/d0061b4e-8426-4ded-9753-b585644a5535

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Definitions.hex_55.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearMatrixOfUnifPow
import Theorems.hex_e7.hex_d8.Thm_GlobalTheory_PowMatrixLinear_row_comm
import Theorems.hex_4c.hex_79.Thm_GlobalTheory_PowMatrixLinear_pullback_row
import Theorems.hex_69.hex_78.Thm_GlobalTheory_PowMatrixLinear_pullback_hom_ext
import Theorems.hex_a7.hex_f6.Thm_GlobalTheory_PowMatrixLinear_exists_torus_matrix
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_b2.hex_05.Thm_GlobalTheory_PowTorusProj_exists_torus_proj
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
attribute [local instance] PowMatrixLinear.splitTorus_isCommMonObj
open PowMatrixLinear
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (U' : Unif I D' A' G') (U : Unif I D A G) (_ : UnifPowOf2 pD pA pG U' U) (O : Type) [Ring O] [StarRing O] [Module O D.toPre.X] [Module (Matrix (Fin j) (Fin j) O) D'.toPre.X] (ιD : D.OAct O) (ιA : A.OAct O) (ιG : RingAct G O) (ιD' : D'.OAct (Matrix (Fin j) (Fin j) O)) (ιA' : A'.OAct (Matrix (Fin j) (Fin j) O)) (ιG' : RingAct G' (Matrix (Fin j) (Fin j) O)), U.OLinear O ιD ιA ιG → (∀ (m : (Matrix (Fin j) (Fin j) O)) (x : D'.toPre.X) (i : Fin j), pD.xe (m • x) i = ∑ l, m i l • pD.xe x l) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιD'.onB.act m ≫ pD.pw.pr i = ∏ l, pD.pw.pr l ≫ ιD.onB.act (m i l)) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιA'.act m ≫ pA.pr i = ∏ l, pA.pr l ≫ ιA.act (m i l)) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιG'.act m ≫ pG.pr i = ∏ l, pG.pr l ≫ ιG.act (m i l)) → U'.OLinear (Matrix (Fin j) (Fin j) O) ιD' ιA' ιG' := by
  intro R _ _ I j D D' A A' G G' _ _ _ _ pD pA pG U' U P O _ _ _ _ ιD ιA ιG ιD' ιA' ιG'
    hU hxe hD hA hG
  refine ⟨fun m => ?_, fun e m => ?_, fun e m => ?_⟩
  · refine Fan.IsLimit.hom_ext pA.lim _ _ fun i => ?_
    exact row_comm _ pA.pr U.gen.hom U.gen_hom U'.gen.hom P.gen_pr _ _ (fun l => hU.ext (m i l))
      _ _ i (pullback_row _ _ _ _ i (hG m i)) (hA m i)
  · refine pullback_hom_ext (thick R I e) pD.pw fun i => ?_
    exact row_comm _ _ (U.gt e).q (U.gt e).q_hom (U'.gt e).q (P.q_pr e) _ _
      (fun l => hU.q_lin e (m i l)) _ _ i (pullback_row _ _ _ _ i (hG m i))
      (pullback_row _ _ _ _ i (hD m i))
  · choose pr hi hc using GlobalTheory.PowTorusProj.exists_torus_proj R I j D D' A A' G G' pD pA pG U' U P e
    choose t ht hti using hU.i_lin e
    obtain ⟨t', h₁, h₂⟩ := exists_torus_matrix pD.xe pr hc (fun s l χ => star (m s l) • χ)
      (DistribSMul.toAddMonoidHom _ (star m)) (fun s χ l => by
        change pD.xe (star m • _) l = _
        rw [hxe, pD.xe.apply_symm_apply, Finset.sum_eq_single s]
        · rw [Pi.single_eq_same, Matrix.star_apply]
        · intro k _ hk
          rw [Pi.single_eq_of_ne hk, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ s) h)
      (fun s l => t (m s l)) (fun s l => ht (m s l))
    refine ⟨t', h₁, pullback_hom_ext (thick R I e) pG fun s => ?_⟩
    exact (row_comm pr _ (U.gt e).i (U.gt e).i_hom (U'.gt e).i hi _ _
      (fun l => (hti (m s l)).symm) _ _ s (h₂ s) (pullback_row _ _ _ _ s (hG m s))).symm
end GlobalTheory
