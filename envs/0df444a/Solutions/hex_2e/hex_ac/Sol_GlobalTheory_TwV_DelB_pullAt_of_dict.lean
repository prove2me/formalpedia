-- Prove2me | solution 1 for GlobalTheory.TwV.DelB.pullAt_of_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:02:56.671604+00:00
-- url     : https://prove2.me/submissions/bbc5f9c3-5aab-4a5c-871a-9e31039ae6aa

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaKernelFunctionAdelicPointsEqPullbackClassKeStatement
import Definitions.hex_d5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelFunctionLatticeTuplePairEqAdelicStatement
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicCharactersAtDetRationalIsometryRepLevelStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanksStatement
import Definitions.hex_8e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleKernelEqSmulPullbackClassKernel
import Theorems.hex_37.hex_98.Thm_GlobalTheory_TwV_DelB_reV_pull_submatrix
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_0f.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_DetTie_Pinned_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1e.hex_09.Thm_Formalism_MainNotions_G_KAat_IsCG1_pt
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_a0.hex_52.Thm_Formalism_MainNotions_G_KAat_IsCG_pt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_59.hex_07.Thm_GlobalTheory_T_adelicCharacters_at_det_rational_isometry_rep_level
import Theorems.hex_fc.hex_ae.Thm_GlobalTheory_T_kernelFunction_latticeTuple_pair_eq_adelic
import Theorems.hex_1f.hex_76.Thm_GlobalTheory_T_siteSystem_ranks_eq_datum_ranks
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_T_thetaKernelFunction_adelicPoints_eq_pullback_classKernel
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_1a.hex_84.Thm_PI_OddDualWeyl_Intw_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
namespace GlobalTheory.TwV.DelB
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → ∀ (d : Dec J std), ∀ j < D.R.m, d.PullAt S j) := by
  intro D _ _ _ _ _ _ _ _ u μ w hg Lv I H X _ std t J S hD d j hj La La' hLa hLa' z
  have hj1 : j + 1 ≤ D.R.m := hj
  have hj0 : j ≤ D.R.m := Nat.le_of_succ_le hj1
  obtain ⟨-, -, hr, -⟩ := GlobalTheory.T.siteSystem_ranks_eq_datum_ranks S
  rw [GlobalTheory.T.kernelFunction_latticeTuple_pair_eq_adelic S hD j hj1 (hr j) (hr (j + 1)) La La' hLa hLa']
  have hV := GlobalTheory.T.thetaKernelFunction_adelicPoints_eq_pullback_classKernel J.A J.dtU J.a J.pins J.tie S.Xi S.muT S.law j hj1 (clsAt X H j La.1 La.2)
    (clsAt X H (j + 1) La'.1 La'.2) (J.pt std j _ La) (J.pt std (j + 1) hj1 La') (d.gam j _ La) (d.mem j _ La)
    (d.gam (j + 1) hj1 La') (d.mem _ _ _) (d.kap j _ La) (d.kap (j + 1) hj1 La') (d.eq j _ La hLa) (d.eq _ _ La' hLa')
  have hN := (GlobalTheory.T.adelicCharacters_at_det_rational_isometry_rep_level J.A J.dtU J.a J.pins J.tie S.Xi S.muT S.law j hj (j + 1) hj1 (clsAt X H (j + 1) La'.1 La'.2)
    (J.pt std (j + 1) hj1 La') (d.gam (j + 1) hj1 La') (d.mem _ _ _) (d.kap (j + 1) hj1 La') (d.eq _ _ La' hLa')).2.2
  have e1 : d.eM j La = (gMat J j hj0 (d.gam j hj0 La)).submatrix (Fin.cast (hr j)) (Fin.cast (hr j)) := by
    unfold Dec.eM; rw [dif_pos ⟨hj0, hr j⟩]
  have e2 : d.eM (j + 1) La' = (gMat J (j + 1) hj1 (d.gam (j + 1) hj1 La')).submatrix (Fin.cast (hr (j + 1))) (Fin.cast (hr (j + 1))) := by
    unfold Dec.eM; rw [dif_pos ⟨hj1, hr (j + 1)⟩]
  have e3 : thCl (X := sysS H X std) t u μ (clsAt X H) j La La' =
      reV (hr j) (hr (j + 1)) ((t.rd u μ).Th t.seam t.amb j (clsAt X H j La.1 La.2) (clsAt X H (j + 1) La'.1 La'.2)) := by
    unfold thCl; rw [dif_pos ⟨hr j, hr (j + 1)⟩]
  have e4 : d.sP S j La La' = S.muT (j + 1) (Matrix.GeneralLinearGroup.det (d.kap j hj0 La).1) * d.chi (j + 1) hj1 La' /
      (S.muT (j + 1) (Matrix.GeneralLinearGroup.det (d.kap (j + 1) hj1 La').1) * d.chi j hj0 La) := by
    unfold Dec.sP; rw [dif_pos hj1]
  rw [e1, e2, e3, e4, ← reV_pull_submatrix]
  have key : ∀ a b c e k p : ℂ, c ≠ 0 → e ≠ 0 → c * e * k = a * b * p → k = a * b / (c * e) * p := by
    intro a b c e k p hc he h
    field_simp
    linear_combination h
  exact key _ _ _ _ _ _ hN (Units.ne_zero _)
    (hV (fun τ i k => z τ (Fin.cast (hr (j + 1)).symm i) (Fin.cast (hr j).symm k)))
end GlobalTheory.TwV.DelB
