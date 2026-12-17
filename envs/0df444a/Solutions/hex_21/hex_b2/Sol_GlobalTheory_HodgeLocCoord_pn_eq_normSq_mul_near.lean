-- Prove2me | solution 1 for GlobalTheory.HodgeLocCoord.pn_eq_normSq_mul_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:27.180794+00:00
-- url     : https://prove2.me/submissions/8e254d24-0deb-44b9-b9fe-86242da4b365

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticEquationLocus
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_c7.hex_60.Thm_GlobalTheory_ProjVar_Var_fval_cx
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Mean4O GlobalTheory.Mean4 ReciprocityTheory.AnForm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocCoord
namespace GlobalTheory.HodgeLocCoord
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) {e : ℕ} (c' : AlgChart Y.str σ e)
    (p0 : Y.pts σ), p0 ∈ c'.finChart.source → ∀ (Δ : Y.Dv) (a : Y.Fnˣ) (U : Y.X.Opens), under p0 ∈ U →
    (∀ y' ∈ U, Δ.IsEqn y' a) → ∀ f : Y.Fn, Δ.GeneratesAt (under p0) f →
    ∃ g : (Fin e → ℂ) → ℂ, g (c'.finChart p0) ≠ 0 ∧ ∀ᶠ v in 𝓝 (c'.finChart p0), AnalyticAt ℂ g v ∧
      c'.finChart.symm v ∈ Var.eqnSet σ Δ a ∧ ∀ m : (cxSt F).Met Y σ Δ,
        (cxSt F).pn Y σ Δ m ((cxSt F).cx Y σ f) (c'.finChart.symm v) = ‖g v‖ ^ 2 * m.h a (c'.finChart.symm v) := by
  intro F _ _ Y σ e c' p0 hp0 Δ a U hU hE f hf
  have hu : UnitAt (under p0) (f * (a : Y.Fn)) := ((hE _ hU).generatesAt_iff).1 hf
  obtain ⟨W, hW, s, hs⟩ := hu.regAt.exists_fnOf
  have hWo : IsOpen (ptsIn Y.str σ W) := isOpen_ptsIn W
  have hUo : IsOpen (ptsIn Y.str σ U) := isOpen_ptsIn U
  have hA : AnalyticOnNhd ℂ (ev Y.str σ W s ∘ c'.finChart.symm)
      (c'.finChart.target ∩ c'.finChart.symm ⁻¹' ptsIn Y.str σ W) :=
    (c'.analyticOnNhd_finChart_iff hWo _).2 (c'.holo W s)
  have hl : c'.finChart.symm (c'.finChart p0) = p0 := c'.finChart.left_inv hp0
  have hp0W : p0 ∈ ptsIn Y.str σ W := mem_ptsIn.2 hW
  have hp0U : p0 ∈ ptsIn Y.str σ U := mem_ptsIn.2 hU
  refine ⟨ev Y.str σ W s ∘ c'.finChart.symm, ?_, ?_⟩
  · show ev Y.str σ W s (c'.finChart.symm (c'.finChart p0)) ≠ 0
    rw [hl, ← ratVal_fnOf hp0W (gen_mem hW), hs]
    exact ratVal_ne_zero hu
  · have hN : IsOpen (c'.finChart.target ∩ c'.finChart.symm ⁻¹' (ptsIn Y.str σ W ∩ ptsIn Y.str σ U)) :=
      c'.finChart.isOpen_inter_preimage_symm (hWo.inter hUo)
    have hm : c'.finChart p0 ∈ c'.finChart.target ∩ c'.finChart.symm ⁻¹' (ptsIn Y.str σ W ∩ ptsIn Y.str σ U) :=
      ⟨c'.finChart.map_source hp0, by rw [Set.mem_preimage, hl]; exact ⟨hp0W, hp0U⟩⟩
    filter_upwards [hN.mem_nhds hm] with v hv
    have hvW : c'.finChart.symm v ∈ ptsIn Y.str σ W := hv.2.1
    have hvE : c'.finChart.symm v ∈ Var.eqnSet σ Δ a := hE _ (mem_ptsIn.1 hv.2.2)
    refine ⟨hA v ⟨hv.1, hvW⟩, hvE, fun m => ?_⟩
    show Var.pn Y σ Δ m (Var.cx Y σ f) (c'.finChart.symm v) = _
    rw [Var.pn_eq (m := (m : Var.Met Y σ Δ)) hvE, Var.fval_cx, ← hs, ratVal_fnOf hvW (gen_mem hW)]
    rfl
end GlobalTheory.HodgeLocCoord
