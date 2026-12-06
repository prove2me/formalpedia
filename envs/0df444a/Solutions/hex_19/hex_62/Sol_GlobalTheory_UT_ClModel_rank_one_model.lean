-- Prove2me | solution 1 for GlobalTheory.UT.ClModel.rank_one_model
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:36:39.488486+00:00
-- url     : https://prove2.me/submissions/2d1828eb-a69f-4706-82a1-8261dc900023

import Mathlib
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationData
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Definitions.hex_d8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionDegenerationLinearUniformisation
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundle
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_6d.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_RankOneModel
import Theorems.hex_9c.hex_2e.Thm_GlobalTheory_TateUnif_exists_unif_rank_one
import Theorems.hex_8d.hex_4a.Thm_GlobalTheory_TorsionIso_torsion_clause
import Theorems.hex_14.hex_63.Thm_GlobalTheory_UT_ClModel_balanced_all
import Theorems.hex_b7.hex_0f.Thm_GlobalTheory_UT_ClModel_familyRing_all
import Theorems.hex_90.hex_fb.Thm_GlobalTheory_UT_ClModel_functorial_all
import Theorems.hex_2c.hex_29.Thm_GlobalTheory_UT_ClModel_galois_all
import Theorems.hex_53.hex_9a.Thm_GlobalTheory_UT_ClModel_seriesVal_all
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_UT_EndBaseChange_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ClModel
theorem solution :
    ∃ (A : PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℚ))))) (G : Over (Spec (CommRingCat.of (PowerSeries ℚ))))
      (_ : GrpObj G) (_ : IsCommMonObj G) (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)))
      (U : Unif (maximalIdeal (PowerSeries ℚ)) D A G), Module.finrank ℤ D.toPre.X = 1 ∧
      Cl.Torsion U ∧ Cl.Galois U ∧ Cl.Functorial U ∧ Cl.FamilyRing U ∧ Cl.Balanced U ∧ Cl.SeriesVal D ∧
      (∃ (p : QkPt D.toPre (AlgebraicClosure (FractionRing (PowerSeries ℚ))) (3 ^ 2)) (x : _) (w : _),
        p.y ≠ 0 ∧ QkToAkU U.toUnifPre _ (3 ^ 2) p x ∧ TXFrame (3 ^ 2) p w) ∧
      ∃ (D' : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ))) (A' : PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℚ)))))
        (G' : Over (Spec (CommRingCat.of (PowerSeries ℚ)))) (_ : GrpObj G') (_ : IsCommMonObj G'),
        IsSemiAbelian G' ∧ Nonempty (Unif (maximalIdeal (PowerSeries ℚ)) D' A' G') ∧
          Nonempty (IsPullDeg (RingHom.id _) D.toPre D'.toPre) := by
  have hc : IsAdicComplete (maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have : CharZero (PowerSeries ℚ) := algebraRat.charZero _
  obtain ⟨A, G, _, _, D, U, hG, -, hX, -⟩ := GlobalTheory.TateUnif.exists_unif_rank_one
  have hR : AdmBase (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hT := GlobalTheory.TorsionIso.torsion_clause _ _ hR D A G hG U
  refine ⟨A, G, inferInstance, inferInstance, D, U, hX, hT, galois_all _ _ hR D A G hG U, functorial_all _ _ hR D A G hG U,
    familyRing_all _ _ hR D A G hG U, balanced_all _ _ hR D A G hG U, seriesVal_all _ hc D, ?_, ?_⟩
  · have : Nontrivial D.toPre.X := Module.nontrivial_of_finrank_pos (R := ℤ) (by omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : D.toPre.X)
    obtain ⟨h, hh⟩ := GlobalTheory.TorusExt.exists_iota (F := AlgebraicClosure (FractionRing (PowerSeries ℚ))) D.tau_bimult y
    obtain ⟨g, hg⟩ := (GlobalTheory.UT.gt_onto_divisible_kernel GlobalTheory.firstFiveLaws _ _ hR D
      (AlgebraicClosure (FractionRing (PowerSeries ℚ)))).2.1 (3 ^ 2) (by norm_num) h
    let p : QkPt D.toPre (AlgebraicClosure (FractionRing (PowerSeries ℚ))) (3 ^ 2) := ⟨y, g, h, hg, hh⟩
    obtain ⟨f, hf, -⟩ := hT (AlgebraicClosure (FractionRing (PowerSeries ℚ))) (3 ^ 2) (by norm_num)
    obtain ⟨w, hw⟩ := (GlobalTheory.UT.SymFrame.main GlobalTheory.firstFiveLaws _ _ hR D
      (AlgebraicClosure (FractionRing (PowerSeries ℚ))) (3 ^ 2) (by decide) p).1
    exact ⟨p, f p, w, hy, (hf.1 p _).2 rfl, hw⟩
  · obtain ⟨D', hD, A', U', hG', -⟩ := GlobalTheory.UT.EndBaseChange.main GlobalTheory.firstFiveLaws _ _ hR D A G hG U (PowerSeries ℚ)
      (RingHom.id _) hc Function.injective_id (by simp)
    exact ⟨D', A', _, inferInstance, inferInstance, hG', ⟨U'⟩, ⟨hD⟩⟩
