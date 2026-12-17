-- Prove2me | solution 1 for GlobalTheory.LatChain.reads_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:53.703139+00:00
-- url     : https://prove2.me/submissions/343abdb5-f251-4a01-95ff-7ef31fccc521

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionUnitsGenericOpen
import Definitions.hex_9e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsPullbackAlongCoverMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_78.hex_9d.Thm_GlobalTheory_FrameGlue_PowGlue_gen_of_lies
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameGlue_Pull_unitAt_fnMap
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mean4O_RootLine_j_gen_specializes
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_Mean4O_RootLine_unitAt_fnMap
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_ProjSpace_comp_genericPoint_specializes
import Theorems.hex_3d.hex_d4.Thm_GlobalTheory_ProjSpace_fnMap_comp
import Theorems.hex_75.hex_b4.Thm_GlobalTheory_ProjSpace_fnMap_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_bc.Thm_P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory.FrameGlue.PowGlue GlobalTheory.TrueGeo.SmallSec
namespace GlobalTheory.LatChain
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (C : CxSt F) (A : Adl C Y) (p : ℕ)
    (V V' : Cover Y) (π : V'.X ⟶ V.X) (hπ : π (genericPoint V'.X) ⤳ genericPoint V.X), Lies V' V π →
    ∀ c : V.X → V.X.functionFieldˣ, Reads V p A c →
      Reads V' p A fun x => Units.map (SmallSec.fnMap π hπ).toMonoidHom (c (π x)) := by
  intro F _ _ Y C A p V V' π hπ hL c hR
  obtain ⟨hη, W, U, hW, hov, hunit, hnorm⟩ := hR
  obtain ⟨g, hgj, hgπ⟩ := hL
  have hη' := RootLine.j_gen_specializes V'
  have hg : g (genericPoint V'.G) ⤳ genericPoint V.G := specializes_of_eq (gen_of_lies V V' π hπ g hgj)
  obtain ⟨hηV, eV⟩ := V.φ_eq_fnMap
  obtain ⟨hηV', eV'⟩ := V'.φ_eq_fnMap
  have hφ : ∀ t, V'.φ t = fnMap g hg (V.φ t) := by
    intro t
    rw [eV', eV, ← ProjSpace.fnMap_comp g V.π hg hηV (ProjSpace.comp_genericPoint_specializes _ _ hg hηV) t]
    exact ProjSpace.fnMap_congr hgπ.symm _ _ _
  have hcc : ∀ f, fnMap V'.j hη' (fnMap π hπ f) = fnMap g hg (fnMap V.j hη f) := by
    intro f
    rw [← ProjSpace.fnMap_comp V'.j π hη' hπ (ProjSpace.comp_genericPoint_specializes _ _ hη' hπ),
      ← ProjSpace.fnMap_comp g V.j hg hη (ProjSpace.comp_genericPoint_specializes _ _ hg hη)]
    exact ProjSpace.fnMap_congr hgj.symm _ _ _
  have hval : ∀ x, (jm V' hη' ((Units.map (fnMap π hπ).toMonoidHom (c (π x)) : V'.X.functionFieldˣ)) :
      V'.G.functionField) = fnMap g hg (jm V hη (c (π x))) := by
    intro x
    exact hcc _
  refine ⟨hη', W, fun x => π ⁻¹ᵁ U (π x), hW, fun x hx => hov _ (hx.map π), ?_, ?_⟩
  · intro x z hz
    have hgz : V.j (g z) ∈ U (π x) := by
      have : V.j (g z) = π (V'.j z) := by rw [← Scheme.Hom.comp_apply, hgj, Scheme.Hom.comp_apply]
      rw [this]; exact hz
    have hπz : V.π (g z) = V'.π z := by rw [← Scheme.Hom.comp_apply, hgπ]
    have H := RootLine.unitAt_fnMap g hg (hunit (π x) (g z) hgz)
    rw [map_mul, ← hφ, hπz] at H
    rw [hval]
    exact H
  · intro v hv e y hy z yt e1 e2 x hyt
    have hz : V'.j (below z) ∈ π ⁻¹ᵁ U (π x) := by
      have h1 : (z ≫ V'.j) (IsLocalRing.closedPoint _) ∈ π ⁻¹ᵁ U (π x) := by
        rw [← e2]
        exact hyt (Set.mem_univ _)
      exact h1
    have hb : V'.π (below z) = below y.1 := by rw [← e1]; rfl
    have e1' : (z ≫ g) ≫ V.π = y.1 := by rw [Category.assoc, hgπ, e1]
    have e2' : spMap e.O.subtype ≫ (yt ≫ π) = (z ≫ g) ≫ V.j := by
      rw [← Category.assoc, e2, Category.assoc, Category.assoc, hgj]
    have hUa : ⊤ ≤ (yt ≫ π) ⁻¹ᵁ U (π x) := fun w hw => hyt hw
    have HV := hnorm v hv e y hy (z ≫ g) (yt ≫ π) e1' e2' (π x) hUa
    have hgz : V.j (g (below z)) ∈ U (π x) := by
      have : V.j (g (below z)) = π (V'.j (below z)) := by
        rw [← Scheme.Hom.comp_apply, hgj, Scheme.Hom.comp_apply]
      rw [this]; exact hz
    have hπz : V.π (g (below z)) = below y.1 := by rw [← Scheme.Hom.comp_apply, hgπ, hb]
    have hU := hunit (π x) (g (below z)) hgz
    rw [hπz] at hU
    rw [← valAt_fnMap g hg z hU.regAt, map_mul, ← hφ] at HV
    rw [hval]
    exact HV
end GlobalTheory.LatChain
