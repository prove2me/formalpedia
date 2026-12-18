-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:21:23.007292+00:00
-- url     : https://prove2.me/submissions/62ec1f90-8262-4300-b852-e3fe711e9988

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_df.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrCoordRatioValueStatement
import Definitions.hex_b8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializationCoordRatioValueStatement
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_16.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBoundStatement
import Definitions.hex_78.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBoundStatement
import Definitions.hex_49.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameRelayBoundStatement
import Definitions.hex_59.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrLieModelLatticeStatement
import Definitions.hex_7c.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatioStatement
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Definitions.hex_92.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompleteDvrBoundStatement
import Definitions.hex_94.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameArchimedeanStatement
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_b6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameCombinedStatement
import Definitions.hex_a1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameTotalBoundStatement
import Definitions.hex_c7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameHeightEstimateStatement
import Definitions.hex_9f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameDegreeBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c9.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ram_pos
import Theorems.hex_2b.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Small_latExp_nonneg
import Theorems.hex_60.hex_39.Thm_GlobalTheory_CompanionTheory_Relay_root_origin_frame_combined
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_T_finite_residue_absolute_value
import Theorems.hex_d8.hex_dc.Thm_GlobalTheory_T_root_origin_frame_combined
import Theorems.hex_79.hex_cd.Thm_GlobalTheory_T_root_origin_frame_height_estimate
import Theorems.hex_29.hex_2b.Thm_GlobalTheory_T_root_origin_frame_total_bound
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_50.hex_14.Thm_PositivityTheory_HtPt_Mh_emb
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (SS : Finset ℕ) (RM : Top.RootModel (CMType H) (Dw.p + Dw.q)) (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys) (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (A : Subring RM.Ω) (p : ℕ) [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p) (ev : A →+* PadicAlgCl p), z ∈ Small.algPts p (mCoordIdeal RM.y) → (∀ x : A, Small.HasVal RM.y 0 (x : RM.Ω) z (ev x)) → FinRd.GoodRing Fr A → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io) (evT : A →+* T.Fr) (zT : letI := io.toAlgebra; FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), FinRd.IsIntPt Fr A ev la T io e y evT zT t → ∀ (zV : Spec (CommRingCat.of T.V) ⟶ Or.𝔐.X), FinRd.Roots.ReadsPt Or.𝔐.ξ A T evT zV → Or.𝔐.OmVB → 0 < Dw.p + Dw.q →
    (∀ p' : ℕ, p'.Prime → (p' : ℤ) ∣ discr E → p' ∈ SS) →
    ∀ (EC : Type) [AddCommGroup EC] [Module T.Fr EC] [Module T.V EC] [IsScalarTower T.V T.Fr EC]
      (MC : LieModel Or.𝔐.t.G (gen T zV) EC) (ρC : 𝓞 E →+* Module.End T.Fr EC), MC.IsActOf Or.𝔐.t.act.act ρC →
    ∀ (s : CMType H ⊕ CMType H) (σ : 𝓞 E →+* T.V), (∀ a, GlobalTheory.CompanionTheory.Ar.ValAt Or.𝔐.ξ zV (Or.𝔐.emb s a) (σ a)) →
    ∃ d d' : T.V, (∀ w ∈ lieEig Or MC ρC σ, d • w ∈ Or.𝔐.M.fibAt (Or.𝔐.V s) zV MC) ∧
      (∀ w ∈ Or.𝔐.M.fibAt (Or.𝔐.V s) zV MC, d' • w ∈ lieEig Or MC ρC σ) ∧
      (p : ℝ) ^ (-Small.latExp E SS p) ≤ absT p la T e (algebraMap T.V T.Fr d) ∧
      (p : ℝ) ^ (-Small.latExp E SS p) ≤ absT p la T e (algebraMap T.V T.Fr d') := by
  intro hG E _ _ _ _ H Dw l Xo c O _ β Y SS RM Sys Fx Or Fr A p _ z ev hz hval hA la T io e y evT zT t hI zV hR hOm hpq
    hSS EC _ _ _ _ MC ρC hact s σ hσ
  have hpla : (p : 𝓞 c.F) ∈ la.asIdeal := hI.1
  have he : 0 < e := hI.2.1.1
  obtain ⟨hmul, hone, hpos, hle⟩ := GlobalTheory.T.finite_residue_absolute_value E H l c p la T e he (ram_pos hpla)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hθ := Small.latExp_nonneg E SS (Fact.out : p.Prime)
  have hle1 : (p : ℝ) ^ (-Small.latExp E SS p) ≤ absT p la T e (algebraMap T.V T.Fr 1) := by
    rw [map_one, hone]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  by_cases hpS : p ∈ SS
  · obtain ⟨κz, h1, h2, h3⟩ := GlobalTheory.T.root_origin_frame_total_bound hG E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT
      zT t hI zV hR hOm hpq hpS EC MC ρC hact s σ hσ
    obtain ⟨h4, D, h5, h6⟩ := GlobalTheory.T.root_origin_frame_height_estimate E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT
      zT t hI zV hR hpS EC MC ρC s
    refine ⟨1, κz * D, fun w hw => ?_, fun w hw => ?_, hle1, ?_⟩
    · rw [one_smul]
      exact h4 (h1 hw)
    · rw [mul_smul]
      exact h2 _ (h6 w hw)
    · rw [map_mul, hmul, h3]
      have e1 : Small.latExp E SS p = Small.htExp p + (padicValInt p (discr E) : ℝ) / Module.finrank ℚ E := if_pos hpS
      rw [e1, neg_add, Real.rpow_add hp0]
      exact mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hp0.le _)
  · have hd : ¬ (p : ℤ) ∣ discr E := fun h => hpS (hSS p Fact.out h)
    have h1 := GlobalTheory.T.root_origin_frame_combined E H Dw l Xo c O β Y SS RM Sys Fx Or Fr A p z ev hz hval hA la T io e y evT zT t hI zV hR hpS hd
      EC MC ρC hact s σ hσ
    refine ⟨1, 1, fun w hw => ?_, fun w hw => ?_, hle1, hle1⟩
    · rw [one_smul, h1]
      exact hw
    · rw [one_smul, ← h1]
      exact hw
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
