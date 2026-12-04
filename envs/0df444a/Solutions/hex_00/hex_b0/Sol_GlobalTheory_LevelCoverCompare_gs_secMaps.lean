-- Prove2me | solution 1 for GlobalTheory.LevelCoverCompare.gs_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:12:24.54628+00:00
-- url     : https://prove2.me/submissions/2991ee51-6e2f-44ec-9c1e-2beef278204c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_93.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeltaDatumCombinedCoefficient
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open GlobalTheory GlobalTheory.LevelCoverCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient
attribute [local instance] Over.cartesianMonoidalCategory
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {q : Y ⟶ X} {q' : Y' ⟶ X'} {pm : Y' ⟶ Y}
namespace GlobalTheory.LevelCoverCompare
theorem _root_.solution (w : LB.Iso L' (L.pull F)) (i : L.ι) (j : L'.ι) {Z : Scheme.{0}} (r : Z ⟶ Y') (z : Z)
    (hi : F (q' (r z)) ∈ L.U i) (hj : q' (r z) ∈ L'.U j) :
    gm r z (LB.wchart (L.pull F) (fun _ : Fin 1 => q') (fun _ _ => i) ⊓ LB.wchart L' (fun _ : Fin 1 => q') (fun _ => j))
      ((LB.linCombIso w (K := Fin 1) (fun _ => q') (fun _ => 1)).s (fun _ _ => i, fun _ => j)) =
      gw w (r ≫ q') z i j := by
  have hm : r z ∈ LB.wchart (L.pull F) (fun _ : Fin 1 => q') (fun _ _ => i) ⊓
      LB.wchart L' (fun _ : Fin 1 => q') (fun _ => j) :=
    ⟨Set.mem_iInter.2 fun _ => mem_pull.2 hi, Set.mem_iInter.2 fun _ => hj⟩
  change gm r z _ (∏ _k : Fin 1, (res _ (pullU q' _ (w.s (fun _ => i, j)))) ^ (1 : ℤ)) = _
  rw [Fin.prod_univ_one, zpow_one]
  exact (gm_res r z _ hm _).trans
    (gm_pull r q' z ((L.pull F).U (fun _ => i) ⊓ L'.U j) ⟨mem_pull.2 hi, hj⟩ _)
end GlobalTheory.LevelCoverCompare
