-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TwP.til_fv_eq_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:18:58.350496+00:00
-- url     : https://prove2.me/submissions/bae62140-1805-4ec4-a744-68cfdef50894

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a9.hex_6d.Thm_Formalism_L2_Col_Deco_N_act
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_62.hex_0a.Thm_GlobalTheory_Mem_Col2_TilX_TDat_fv_mk
import Theorems.hex_70.hex_36.Thm_GlobalTheory_Mem_Col2_TilX_dualL_le_Lsh
import Theorems.hex_66.hex_d3.Thm_GlobalTheory_Mem_Col2_TilX_hform_one_single
import Theorems.hex_0a.hex_28.Thm_GlobalTheory_Mem_Col2_TilX_lastCoordinateUniformizerVector_eq_single
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1600000
namespace GlobalTheory.Mem.Col2.TwP
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (hg : gramN (I.rec7 l Z) B.R.m le_rfl = 1) (u : B.Word) (a : I.ι)
    {lat : (I.stp u a B.R.m).Cl → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)}
    (hsu : ∀ c, lat c = ((I.stp u a B.R.m).rep c).1.1.deco.1.L)
    {res : ∀ v : (I.atT l u a).vT, 𝓞 B.host.E →+* (I.atT l u a).Fv v}
    (L : LevelCompatibleLattices (D := I.rec7 l Z) (I.fm l u a) (B.T u) res B.R.m le_rfl lat) (hres : res = I.resT l u a)
    (hL : ∀ v c (z : LdG (I.rec7 l Z) B.R.m le_rfl (lat c)) (h : z.1 ∈ ((I.stp u a B.R.m).rep c).1.1.deco.1.N),
      L.pr v c z = Submodule.Quotient.mk ⟨z.1, h⟩)
    (v : (I.atT l u a).vT) (c : (I.stX a).Cl) (x : ↥(LdG (I.rec7 l Z) B.R.m le_rfl (lat ((I.fm l u a).til c))))
    (r : 𝓞 (I.rec7 l Z).host.E)
    (hr : (r : (I.rec7 l Z).host.E) = hform (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) B.R.m le_rfl) (z0v B X u)
      (((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))).1 *ᵥ x.1)) :
    (I.fm l u a).fv B.R.m v ((I.fm l u a).til c) (L.pr v _ x) = res v r := by
  have hPr := (base_fields_primes_ok B X).2.1
  have hm := (I.stp u a B.R.m).mv_smul (I.perIn u a).b0 ((I.perIn u a).tilPt c)
  obtain ⟨m, hmm⟩ : ∃ m, m = (I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c) := ⟨_, rfl⟩
  rw [← hmm] at hm hr
  have hx1 : x.1 ∈ ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)).1.1.deco.1.Lsh := by
    have h1 := x.2
    have h2 : x.1 ∈ dualL (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) B.R.m le_rfl)
      (lat ((I.fm l u a).til c)) := h1
    rw [hg] at h2
    have h3 := Eq.mp (congrArg (fun M => x.1 ∈ dualL (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) 1 M)
      (hsu ((I.fm l u a).til c))) h2
    exact dualL_le_Lsh (E := B.host.E) _ (fun _ => rfl) _ h3
  obtain ⟨xv, hxv⟩ : ∃ xv : Sp B.fields.E (B.R.N B.R.m), xv = x.1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 B.fields.E, s = cO B.fields.E ((B.primes X).piT u) := ⟨_, rfl⟩
  have hsN : s • xv ∈ ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)).1.1.deco.1.N := by
    refine ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)).1.1.deco.2.smul_Lsh_mem_N (fun P => ?_) (hxv ▸ hx1)
    rw [hs, cO_cO]
    exact decoFin_mem_of_mem_divs P.2
  have h0 : ((show 𝓞 (I.rec7 l Z).host.E from s) • x).1 = s • xv := by rw [hxv]; rfl
  have h1 := hL v _ ((show 𝓞 (I.rec7 l Z).host.E from s) • x) (h0 ▸ hsN)
  have h2 := L.pr_smul v _ (show 𝓞 (I.rec7 l Z).host.E from s) x
  have hne := ((l.fmL u a).lev B.R.m).fv_ne v ((I.perIn u a).tilC c)
  have h3 := TDat.fv_mk ((I.atIn u a).A B.R.m) v ((I.perIn u a).tilC c) hne ⟨s • xv, hsN⟩
  have hlev := (l.lev u a).lev B.R.m
  have h4 := hlev.f_act (I.perIn u a).b0 m ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)) v (s • xv)
  have h5 := (hlev.N_act (I.perIn u a).b0 m ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)) (s • xv)).2 hsN
  have h4' := congrArg (fun d => ((I.atIn u a).A B.R.m).f (I.perIn u a).b0 d v
    (((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ (s • xv))) hm
  have h5' := Eq.mp (congrArg (fun d => ((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ (s • xv) ∈
    ((I.atIn u a).A B.R.m).N (I.perIn u a).b0 d) hm) h5
  have h6 := (l.ovr u a).f_til c.1 ((I.stX a).rep c) v _ h5'
  obtain ⟨rv, hrv⟩ : ∃ rv : 𝓞 B.fields.E, rv = r := ⟨_, rfl⟩
  have hr' : algebraMap (𝓞 B.fields.E) B.fields.E rv = star (((B.primes X).piT u : 𝓞 B.fields.E) : B.fields.E) *
      (((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ xv) (Br.iL (N_m_succ B.R)) := by
    rw [hg, lastCoordinateUniformizerVector_eq_single] at hr
    rw [hrv, hxv]
    refine hr.trans ((hform_one_single (A := B.host.E) (ι := Fin (B.R.N B.R.m)) _ (Br.iL (N_m_succ B.R)) _ _).trans ?_)
    rfl
  have h7 : ((I.perIn u a).tz * (((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ (s • xv)) (Br.iL (N_m_succ B.R))) =
      algebraMap (𝓞 B.fields.E) B.fields.E (s * rv) := by
    have e1 : (((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ (s • xv)) (Br.iL (N_m_succ B.R)) =
        algebraMap (𝓞 B.fields.E) B.fields.E s * (((I.stp u a B.R.m).gam (I.perIn u a).b0 m).1 *ᵥ xv) (Br.iL (N_m_succ B.R)) := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, Algebra.smul_def]
    rw [e1, map_mul, hr']
    show star (((B.primes X).piT u : 𝓞 B.fields.E) : B.fields.E) * _ = _
    ring
  have h8 : ((I.atIn u a).A B.R.m).f (I.perIn u a).b0 ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)) v (s • xv) =
      Ideal.Quotient.mk v.1.asIdeal (s * rv) := by
    refine h4.symm.trans (h4'.trans (h6.trans ?_))
    rw [h7]
    exact reduction_coe _ _
  have hresv : res v = Ideal.Quotient.mk v.1.asIdeal := congrFun hres v
  subst hxv hrv
  have hs0 : Ideal.Quotient.mk v.1.asIdeal s ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, hs]
    exact conj_piT_notMem hPr u v
  obtain ⟨pv, hpv⟩ : ∃ pv : ((I.atIn u a).A B.R.m).lv v ((I.perIn u a).tilC c), pv = L.pr v _ x := ⟨_, rfl⟩
  have h2' : (L.pr v _ ((show 𝓞 (I.rec7 l Z).host.E from s) • x) : ((I.atIn u a).A B.R.m).lv v ((I.perIn u a).tilC c)) =
      (Ideal.Quotient.mk v.1.asIdeal s : Res v.1) • pv := by
    rw [hpv]
    have h2a := h2
    rw [hresv] at h2a
    exact h2a
  have h9 : ((I.atIn u a).A B.R.m).fv v ((I.perIn u a).tilC c) ((Ideal.Quotient.mk v.1.asIdeal s : Res v.1) • pv) =
      Ideal.Quotient.mk v.1.asIdeal (s * rv) := by
    exact (congrArg (fun w => ((I.atIn u a).A B.R.m).fv v ((I.perIn u a).tilC c) w) (h2'.symm.trans h1)).trans (h3.trans h8)
  rw [map_smul, smul_eq_mul, map_mul] at h9
  rw [hresv, ← hpv]
  exact mul_left_cancel₀ (M₀ := Res v.1) hs0 h9
end GlobalTheory.Mem.Col2.TwP
