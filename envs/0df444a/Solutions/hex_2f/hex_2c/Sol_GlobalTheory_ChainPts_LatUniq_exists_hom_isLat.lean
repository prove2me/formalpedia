-- Prove2me | solution 1 for GlobalTheory.ChainPts.LatUniq.exists_hom_isLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:39:01.185239+00:00
-- url     : https://prove2.me/submissions/b41f8346-6f39-4a53-aa08-5d2b0c2ae555

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Theorems.hex_7b.hex_a6.Thm_GlobalTheory_ChainPts_LatUniq_exists_hom
import Theorems.hex_c8.hex_3c.Thm_GlobalTheory_ChainPts_LatUniq_exists_local
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_ChainPts_LatUniq_exists_frames
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_ChainPts_LatUniq_exists_ext
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_ChainPts_LatUniq_norm_le
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_38.hex_09.Thm_GlobalTheory_ChartFrames_exists_frames
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_0f.hex_37.Thm_GlobalTheory_HTLine_Dvd_exists_local
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_MatchParts_norm_le
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_SS_PlacesExt_exists_local
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_27.hex_38.Thm_GlobalTheory_SchemeHomsFromPoints_exists_local
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_47.hex_39.Thm_GlobalTheory_TestPts_exists_special_V
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_61.hex_45.Thm_GlobalTheory_UnitTheta_norm_le
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.LatUniq
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀}
namespace GlobalTheory.ChainPts.LatUniq
theorem _root_.solution (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) [IsDiscreteValuationRing (Z.i.c.V W)]
    {B : Vert.Model (Z.i.c.V W)} (hN : GlobalTheory.IsNormalScheme B.X) {h : B.X ⟶ Z.X} {a : Fin Z.m}
    (ha : ((h ⁻¹ᵁ (Z.U a).1 : B.X.Opens) : Set B.X).Nonempty) {r : ℕ} {x : Fin r → Letter Dw} {d b : Bool}
    {F G : B.X.Modules} (vF : GlobalTheory.VB.IsVB F r) (vG : GlobalTheory.VB.IsVB G r)
    {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} {s' : ∀ a : Fin Z.m, Fin r → Γ(G, h ⁻¹ᵁ (Z.U a).1)}
    (hF : IsLat Z h x d b F s) (hG : IsLat Z h x d b G s') : ∃ u : F ⟶ G, ∀ i, u.app _ (s a i) = s' a i := by
  refine exists_hom vG ha (hF.frame a) (hG.frame a) fun z => ?_
  obtain ⟨z₀, hz, hz₀⟩ := GlobalTheory.TestPts.exists_special_V hp hW B z
  obtain ⟨V, e, e', hx, he, he'⟩ := exists_frames vF vG z₀
  obtain ⟨V', e₂, t, k₁, k₂⟩ := exists_local he he' (hF.frame a) (hG.frame a) hx fun j l =>
    exists_ext hp hW hN h ha (U := V) (∑ i, coef true he (hF.frame a) j i * coef false he' (hG.frame a) l i)
      (fun y w k₁ k₂ k₃ => norm_le hF hG a he he' j l y w k₁ k₂ k₃) hx hz₀
  exact ⟨V', e₂, t, hz.mem_open V'.isOpen k₁, k₂⟩
end GlobalTheory.ChainPts.LatUniq
