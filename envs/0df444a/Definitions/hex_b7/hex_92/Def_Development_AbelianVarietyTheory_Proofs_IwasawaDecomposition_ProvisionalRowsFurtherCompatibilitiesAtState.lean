-- Prove2me | Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProvisionalRowsFurtherCompatibilitiesAtState
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProvisionalRowsFurtherCompatibilitiesAtState
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T08:57:43.278658+00:00
-- url     : https://prove2.me/theorems/b792d24b-b9c1-5f97-b923-601953a65af2
-- title:
--   Provisional Rows Further Compatibilities At State
-- statement:
--   Definitions and structural lemmas for Provisional Rows Further Compatibilities At State, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProvisionalRowsFurtherCompatibilitiesAtState.lean

import Mathlib
import Definitions.hex_6b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsAre
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationFreeStageTrueGroupColumnChoiceStep
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_52.hex_97.Thm_Formalism_L2_Forms_TwPTied_latT
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_Mem_R3_Rw_Bare_coeff_cenPull
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.Mem.R3.Rw.Ties
section Gen
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] {O : Type} [CommRing O] {φ : O →+* ℂ} {σ : K →+* ℂ}
def castEq {m m' : Mat1 K G} (h : m = m') : (Fin m'.n → K) ≃ₗ[K] (Fin m.n → K) := h ▸ LinearEquiv.refl K _
theorem forms_cast {m m' : Mat1 K G} {s : Sp1 O φ G} (h : m = m') (t : Tie1 σ m s) :
    FormsTie σ (t.j.comp (castEq h).toLinearMap) m'.H m'.E s.e := by
  subst h; exact t.forms
theorem lat_cast {m m' : Mat1 K G} {s : Sp1 O φ G} (h : m = m') (t : Tie1 σ m s) :
    OLatTie σ s.lat (t.j.comp (castEq h).toLinearMap) m'.N := by
  subst h; exact t.latT
theorem cen_cast {m m' : Mat1 K G} {s : Sp1 O φ G} (h : m = m') (t : Tie1 σ m s)
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (a : MonoidAlgebra K G)
    (ha : ∀ g, σ (a.coeff g) = (z : MonoidAlgebra ℂ G).coeff g) (x) :
    s.act z (t.j (castEq h x)) = t.j (castEq h ((m'.op a).mulVec x)) := by
  subst h; exact t.cen z a ha x
end Gen
theorem stdIso_dat {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : TwDat X.B}
    {Wt : Set X.B.places.Pl} (z : Dat X I hX T Wt) : StdIso X px (z.R.eG.trans z.cG) := by
  obtain ⟨plg, iso, h1, -, -, h4⟩ := z.pins.keep.grp
  have hP : z.R.Pg = (X.B.primes px).vGs := z.lev.Pg
  refine ⟨plg.trans (Equiv.subtypeEquivRight fun x => by rw [hP]; exact Iff.rfl), iso, h1, fun g kv => ?_⟩
  exact (z.idG g (plg kv).1 _ (plg kv).2).symm.trans (h4 g kv)
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
set_option maxHeartbeats 2000000 in

theorem mLU_eq (Z Z' : w.Lt) (hX : B.fields.Ok) {Xg Xg' : Finset (Gc B w.px → B.LL)} {tr tr' : TrI B w.px} (h1 : Xg' = Xg)
    (h2 : tr' = tr) (a : w.I.ι) (i : Fin (w.st Z').toD7.R.m) :
    HEq (mLU (w.st Z) w.I hX Xg tr a ((i : ℕ) + 1))
      (lMat (D := (w.st Z').toD7) (famR (w.st Z') w.I hX Set.univ Xg' tr').A (lev0 w.I) (chr0 w.I) i (tAll w.I a)) := by
  subst h1; subst h2
  have e : mLU (w.st Z') w.I hX Xg' tr' a ((i : ℕ) + 1) =
      lMat (D := (w.st Z').toD7) (famR (w.st Z') w.I hX Set.univ Xg' tr').A (lev0 w.I) (chr0 w.I) i (tAll w.I a) := by
    have hi : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ (w.st Z').toD7.R.m := ⟨by omega, i.2⟩
    unfold mLU
    rw [dif_pos hi]
    exact (by with_unfolding_all exact ((Eq.refl (lMat (D := (w.st Z').toD7) (famR (w.st Z') w.I hX Set.univ Xg' tr').A (lev0 w.I) (chr0 w.I) i (tAll w.I a))) :))
  exact (by with_unfolding_all exact ((heq_of_eq e) :))
variable {Z₀ : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl} {z₀ : Dat (w.st Z₀) w.I hX T Wt} {q : RowPk w z₀} {o : q.Over}
set_option maxHeartbeats 2000000 in

theorem mL_all (m : Moved o) (i : Fin (w.st o.Z).toD7.R.m) (a : w.I.ι) :
    q.p.mL a ((i : ℕ) + 1) =
      lMat (D := (w.st o.Z).toD7) (famR (w.st o.Z) w.I hX Set.univ m.z.Xg m.z.tr).A (lev0 w.I) (chr0 w.I) i (tAll w.I a) := by
  have h := mLU_eq Z₀ o.Z hX m.Xg m.tr a i
  have h' := q.mL a ((i : ℕ) + 1)
  exact (by with_unfolding_all exact ((eq_of_heq ((heq_of_eq h').trans h)) :))
set_option maxHeartbeats 4000000 in

def allT (h : o.Fits) (m : Moved o) (s : Side0 o) :
    AllT (w.st o.Z).toD7 (famR (w.st o.Z) w.I hX Set.univ m.z.Xg m.z.tr).A (lev0 w.I) (chr0 w.I) (lev1 w.I) (chr1 w.I) s.p0
      (tAll w.I) (m.z.R.eG.trans m.z.cG) where
  jA μ := (by with_unfolding_all exact ((m.t.tA true μ).j :))
  jA0 μ := (by with_unfolding_all exact ((m.t.tA false μ).j :))
  eMt i μ := (by with_unfolding_all exact ((castEq (mL_all m i μ)) :))
  formsA μ := (by with_unfolding_all exact ((m.t.tA true μ).forms :))
  latA μ := (by with_unfolding_all exact ((m.t.tA true μ).latT :))
  formsAtBottomLevel μ := (by with_unfolding_all exact ((m.t.tA false μ).forms :))
  latA0 μ := (by with_unfolding_all exact ((m.t.tA false μ).latT :))
  formsL i μ := (by with_unfolding_all exact ((forms_cast (mL_all m i μ) (q.p.tL μ ((i : ℕ) + 1))) :))
  latL i μ := (by with_unfolding_all exact ((lat_cast (mL_all m i μ) (q.p.tL μ ((i : ℕ) + 1))) :))
  cen μ z a ha := by
    have hs := stdIso_dat m.z
    have hc := h.cen _ hs
    let z' : Subalgebra.center ℂ (MonoidAlgebra ℂ (Gc B w.px)) := Bare.cenPull (m.z.R.eG.trans m.z.cG) z
    have hz := Bare.coeff_cenPull (m.z.R.eG.trans m.z.cG) z
    have ha' : ∀ g, (w.st o.Z).toD7.what₂.embLL (a.coeff g) = (z' : MonoidAlgebra ℂ (Gc B w.px)).coeff g :=
      fun g => (ha g).trans (hz g).symm
    refine ⟨fun x => ?_, fun x => ?_, fun i x => ?_⟩
    · have h1 := hc.amb μ ((by with_unfolding_all exact (z :))) z' ((by with_unfolding_all exact (hz :))) ((m.t.tA true μ).j ((by with_unfolding_all exact (x :))))
      have h2 := (m.t.tA true μ).cen z' a ha' ((by with_unfolding_all exact (x :)))
      exact (by with_unfolding_all exact ((eq_of_heq ((heq_of_eq h1).trans (heq_of_eq h2))) :))
    · have h1 := s.is _ hs μ ((by with_unfolding_all exact (z :))) z' ((by with_unfolding_all exact (hz :))) ((m.t.tA false μ).j ((by with_unfolding_all exact (x :))))
      have h2 := (m.t.tA false μ).cen z' a ha' ((by with_unfolding_all exact (x :)))
      exact (by with_unfolding_all exact ((eq_of_heq ((heq_of_eq h1).trans (heq_of_eq h2))) :))
    · have h1 := hc.mt μ ((i : ℕ) + 1) ((by with_unfolding_all exact (z :))) z' ((by with_unfolding_all exact (hz :))) ((q.p.tL μ ((i : ℕ) + 1)).j (castEq (mL_all m i μ) ((by with_unfolding_all exact (x :)))))
      have h2 := cen_cast (mL_all m i μ) (q.p.tL μ ((i : ℕ) + 1)) z' ((by with_unfolding_all exact (a :))) ((by with_unfolding_all exact (ha' :))) ((by with_unfolding_all exact (x :)))
      exact (by with_unfolding_all exact ((h1.trans h2) :))
end GlobalTheory.Mem.R3.Rw.Ties
end


