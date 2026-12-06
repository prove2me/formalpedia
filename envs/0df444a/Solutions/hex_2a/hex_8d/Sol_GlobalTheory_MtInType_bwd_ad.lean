-- Prove2me | solution 1 for GlobalTheory.MtInType.bwd_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:16.597661+00:00
-- url     : https://prove2.me/submissions/469bcadd-e978-4e3a-bf93-604b8d8b7b36

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_98.hex_18.Thm_GlobalTheory_MtInType_mem_stdJ_iff
import Theorems.hex_76.hex_e5.Thm_GlobalTheory_MtInType_stdX_eq
import Theorems.hex_75.hex_56.Thm_GlobalTheory_MtInType_red_J
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_EX_HostVal_J_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_MtInRat_toGf_surjective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} {hr : D.R.r ≤ V.rank} {Pg Q : Finset (Pl D.host.E)} {chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
  {c : CoefA V} {P : principalLevelFrame.RowPsi V V.rank} {e : ReciprocityTheory.Aut.GQ D.host.E V.rank ≃* Formalism.L2.Theta.GQ V}
  {G₀ : Type} [Group G₀] {eG : G₀ ≃* G0 Pg D.R.r} {P₀ : Subgroup G₀} {ψ₀ : P₀ →* D.what₂.LLˣ}
local notation "LE" => levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)
local notation "LP" => datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi
set_option maxHeartbeats 4000000
namespace GlobalTheory.MtInType
theorem _root_.solution (hg : V.gram = 1) (hU : UnitFr P) (hR : RatIso P e)
    (red : (LE).Q →* G₀)
    (hred : ∀ q : (LE).Q, eG (red q) =
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (Formalism.UG.bc (swapAE D) ((q : Bridge.Gf V) : GL _ _)))
    {F : Bridge.Gf V → c.W}
    (hAut : ∀ (γ : ReciprocityTheory.Aut.GQ D.host.E V.rank) (g : Formalism.AUTREP.GAf D.host.E V.rank),
      F (toGf P (↑γ * g)) = c.coef.ρ (e γ) (F (toGf P g)))
    (law : ∀ κ (hJ : κ ∈ stdJ (LP)) (g : Formalism.AUTREP.GAf D.host.E V.rank),
        F (toGf P (g * κ)) = ((stdX (LP) ⟨κ, hJ⟩ : ℂˣ) : ℂ) • F (toGf P g)) :
    F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (LE).J (LE).χ := by
  intro γ h k
  have hs : Function.Surjective (toGf P) := GlobalTheory.MtInRat.toGf_surjective P
  have key : ∀ (γ' : ReciprocityTheory.Aut.GQ D.host.E V.rank) (g k' : Formalism.AUTREP.GAf D.host.E V.rank) (hkJ : toGf P k' ∈ (LE).J),
      F (Bridge.ratF V (e γ') * toGf P g * toGf P k') = (((LE).χ ⟨_, hkJ⟩ : ℂˣ) : ℂ) • c.coef.ρ (e γ') (F (toGf P g)) := by
    intro γ' g k' hkJ
    have hQk := (LE).J_le hkJ
    have hr1 := red_J hr Pg Q chi xi red eG hred _ hkJ
    have hP : red ⟨_, hQk⟩ ∈ P₀ := by rw [hr1]; exact P₀.one_mem
    have hJ := (mem_stdJ_iff hr Pg Q chi xi hg hU red eG P₀ ψ₀ hred _).2 ⟨hQk, hP⟩
    have hX := stdX_eq hr Pg Q chi xi hg hU red eG P₀ ψ₀ hred _ hJ hQk hP
    have hch := (LE).ch_J ⟨_, hkJ⟩
    have h1 := hAut γ' (g * k')
    have h2 := law k' hJ g
    have e1 : Bridge.ratF V (e γ') * toGf P g * toGf P k' = toGf P (↑γ' * (g * k')) := by
      calc _ = toGf P (↑γ' * g) * toGf P k' := by rw [(hR γ').1, (toGf P).map_mul ↑γ' g]
        _ = toGf P (↑γ' * g * k') := ((toGf P).map_mul _ _).symm
        _ = _ := by rw [mul_assoc]
    have h1' : (⟨red ⟨_, hQk⟩, hP⟩ : P₀) = 1 := Subtype.ext hr1
    have hval : stdX (LP) ⟨k', hJ⟩ = (LE).χ ⟨_, hkJ⟩ := by
      rw [hX, h1', map_one, mul_one]
      exact hch
    refine (congrArg F e1).trans (h1.trans ((congrArg (c.coef.ρ (e γ')) h2).trans ((map_smul _ _ _).trans ?_)))
    rw [hval]
  have hgh : toGf P (Function.surjInv hs h) = h := Function.surjInv_eq hs h
  have hk' : toGf P (Function.surjInv hs k.1) = k.1 := Function.surjInv_eq hs k.1
  have hkJ : toGf P (Function.surjInv hs k.1) ∈ (LE).J := by rw [hk']; exact k.2
  have hk2 : (⟨_, hkJ⟩ : (LE).J) = k := Subtype.ext hk'
  have hmain := key (e.symm γ) (Function.surjInv hs h) (Function.surjInv hs k.1) hkJ
  rw [hk2, e.apply_symm_apply γ, hgh, hk'] at hmain
  exact hmain
end GlobalTheory.MtInType
