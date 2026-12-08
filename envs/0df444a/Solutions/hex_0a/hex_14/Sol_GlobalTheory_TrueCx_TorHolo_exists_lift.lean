-- Prove2me | solution 1 for GlobalTheory.TrueCx.TorHolo.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:40:47.852236+00:00
-- url     : https://prove2.me/submissions/53d58a05-503b-41ca-bc1b-2493217e20c6

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVecC
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_66.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPair
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Theorems.hex_46.hex_5c.Thm_GlobalTheory_TrueCx_TorHolo_differentiableOn_domPt
import Theorems.hex_18.hex_97.Thm_GlobalTheory_TrueCx_TorHolo_exists_frames
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_68.hex_61.Thm_GlobalTheory_PointOfFrames_domPt_rmul_block
import Theorems.hex_3f.hex_e7.Thm_GlobalTheory_PointOfFrames_exists_frBor
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_db.hex_d9.Thm_GlobalTheory_TorsionHolomorphic_differentiableOn_matrix_mul
import Theorems.hex_f0.hex_00.Thm_GlobalTheory_TrueCx_PointWell_pt_lact
import Theorems.hex_46.hex_ab.Thm_GlobalTheory_TrueCx_domPt_stdFrame
import Theorems.hex_bd.hex_85.Thm_GlobalTheory_TrueCx_domTor_domPt
import Theorems.hex_f5.hex_86.Thm_GlobalTheory_TrueCx_torPt_eq_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_09.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_rmul__da3d10a12e1f
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_dom
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo Formalism.L2.PjFree
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.LieMet GlobalTheory.CxPts GlobalTheory.TrueCx
open GlobalTheory.AllWt (Psi)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.TorHolo
open GlobalTheory.TorsionHolomorphic ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r j : ℕ} {Tau : Type}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (X : Data E r) {B : Set W}
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  (Y : Model Xo c (RingHom.id c.F)) {σ : c.F →+* ℂ} {U : Unf Xo c σ r}
namespace GlobalTheory.TrueCx.TorHolo
theorem _root_.solution [Fintype Tau] (hU : IsUnf U) (e : Dw.p = j) (hσ : GoodEmb c σ) (T : Tau ≃ Psi H) (k : U.Comp)
    {n : ℕ} {B : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → TorPts Y σ} (hw : IsHolTo B fun b => (w b).1) {b₀ : Fin n → ℂ}
    (hb₀ : b₀ ∈ B) {z : Pt Tau j (r - j)} (hz : z ∈ DomI Tau j (r - j)) (h0 : w b₀ = domTor Y U hU e T k z) :
    ∃ s : (Fin n → ℂ) → (Tau × Fin j × Fin (r - j) → ℂ), DifferentiableAt ℂ s b₀ ∧ s b₀ = flat z ∧
      ∀ᶠ b in nhds b₀, domTor Y U hU e T k (unflat (s b)) = w b := by
  have hp := first_index_eq_of_unfolded U hU e k
  obtain ⟨B₁, x, hB₁, hb₁, hxd, hx⟩ := exists_frames Y hU hσ k hw hb₀ _ h0
  choose hx hxw using hx
  obtain ⟨m, hm, hm0, hmd, ht⟩ := PointOfFrames.exists_frBor U hU hσ k ⟨_, hx b₀ hb₁⟩ (domFr U hU e T k z)
    ((torPt_eq_iff Y).1 ((hxw b₀ hb₁).trans h0))
  obtain ⟨g, hg, β, hβ, h1⟩ := (hU.2.2.2.1 k k _ _).1 ht
  have h2 := eq_of_heq (Sigma.mk.inj h1).2
  have hl : ∀ b ∈ B₁, lact g (x b) ∈ (U.X k).dom := fun b hb => KU.lact_dom _ hg (hx b hb)
  refine ⟨fun b => flat (domPt (U.X k) (le_of_isUnf U hU e) (cmEquiv U hU T k) (lact g (x b))), ?_, ?_, ?_⟩
  · refine differentiableAt_pi.2 fun i => (differentiableOn_domPt _ _ _ hp hl (fun τ a c => ?_) _ _ _).differentiableAt
      (hB₁.mem_nhds hb₁)
    exact differentiableOn_matrix_mul (fun _ => (g : Matrix (Fin r) (Fin r) E).map τ.1) (fun b => mat (x b) τ) B₁
      (fun _ _ => differentiableOn_const _)
      (fun p q => differentiableOn_pi.1 (differentiableOn_pi.1 (differentiableOn_pi.1 hxd τ) p) q) a c
  · refine congrArg flat ?_
    rw [← domPt_stdFrame (U.X k) (le_of_isUnf U hU e) (cmEquiv U hU T k) hp hz, h2, domPt_rmul _ _ _ hβ,
      KU.lact_rmul', PointOfFrames.domPt_rmul_block _ _ _ _ m hm (hp ▸ hm0)]
  · filter_upwards [hB₁.mem_nhds hb₁] with b hb
    exact (domTor_domPt Y U hU e hσ T k ⟨_, hl b hb⟩).trans
      (((torPt_eq_iff Y).2 (PointWell.pt_lact hU k ⟨_, hx b hb⟩ hg)).trans (hxw b hb))
end GlobalTheory.TrueCx.TorHolo
