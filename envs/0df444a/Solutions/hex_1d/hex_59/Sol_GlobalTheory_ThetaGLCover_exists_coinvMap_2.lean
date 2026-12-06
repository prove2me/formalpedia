-- Prove2me | solution 2 for GlobalTheory.ThetaGLCover.exists_coinvMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:21.410995+00:00
-- url     : https://prove2.me/submissions/dacfe2f7-c677-47fa-9ed5-c464619ef52c

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingTopEmb
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatSweepSmoothlyInduced
import Definitions.hex_e4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankFiltrationExists
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_28.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfFiniteDimensional
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_ThetaGLCover_isSmooth_levRep
import Theorems.hex_97.hex_93.Thm_GlobalTheory_ThetaGLCover_exists_indEquiv
import Theorems.hex_d0.hex_62.Thm_GlobalTheory_ThetaGLCover_leftOp_apply
import Theorems.hex_81.hex_16.Thm_GlobalTheory_ThetaGLCover_coinvMk_surjective
import Theorems.hex_f1.hex_69.Thm_GlobalTheory_ThetaGLCover_mem_rel_of_coinvMk
import Theorems.hex_c1.hex_85.Thm_GlobalTheory_ThetaGLCover_isSmooth_coinvRep
import Theorems.hex_49.hex_b0.Thm_GlobalTheory_ThetaGLCover_finiteDimensional_coinv
import Theorems.hex_ad.hex_af.Thm_GlobalTheory_ThetaGLCover_exists_indLower_coinv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_2e.hex_d8.Thm_GlobalTheory_RankStrataProof_continuous_lAct
import Theorems.hex_1d.hex_3e.Thm_GlobalTheory_RankStrataProof_lAct_mul
import Theorems.hex_c4.hex_39.Thm_GlobalTheory_RankStrataProof_lAct_one
import Theorems.hex_b7.hex_c4.Thm_GlobalTheory_RankStrataProof_lAct_val
import Theorems.hex_c0.hex_33.Thm_GlobalTheory_RealInd_hasFiniteLength_of_finiteDimensional
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_SmGL_FinitenessModel_hasFiniteLength_of_finiteDimensional
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open GlobalTheory GlobalTheory.ThetaGLCover
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
namespace GlobalTheory.ThetaGLCover
theorem _root_.solution (e : c ⊕ d ≃ a) {κ : ℕ} (hκ : κ = Fintype.card c) {ψ : GL b k →* ℂˣ}
    (hψ : IsSmoothChar ψ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ (Levi k (Two c d)) W),
      IsSmooth τ ∧ HasFiniteLength τ ∧
    ∃ q : SB (RankIn k a b {κ}) →ₗ[ℂ] IndSpLower (two e) τ, Function.Surjective q ∧
      (∀ g (Φ Φ' : SB (RankIn k a b {κ})), (∀ x, Φ'.1 x = (rChar k a b g : ℂ) * Φ.1 (rAct _ x g)) →
        q Φ' = parIndLower (two e) τ g (q Φ)) ∧
      ∀ Φ, q Φ = 0 → Φ ∈ Submodule.span ℂ {w : SB (RankIn k a b {κ}) | ∃ (h : GL b k)
        (Ψ : SB (RankIn k a b {κ})), ∀ x, w.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) - Ψ.1 x} := by
  haveI := finiteDimensional_coinv e hκ hψ
  refine ⟨_, _, _, coinvRep e {κ} ψ, isSmooth_coinvRep _ _ _,
    FinitenessModel.hasFiniteLength_of_finiteDimensional _, ?_⟩
  refine (exists_indEquiv (k := k) (b := b) e hκ).elim fun E hE => ?_
  refine (exists_indLower_coinv e (isSmooth_levRep (k := k) (b := b) e {κ})
    (coinvMk e {κ} ψ) (leftOp e {κ} ψ) (coinvMk_surjective e {κ} ψ) (mem_rel_of_coinvMk e {κ} ψ)).elim
    fun q hh => ?_
  have h1 := hh.1
  have hq := hh.2.1
  have h2 := hh.2.2
  refine ⟨q ∘ₗ E.toLinearMap, h1.comp E.surjective, fun g Φ Φ' h => ?_, fun Φ hΦ => ?_⟩
  · have : E Φ' = parIndLower (two e) (levRep k b e {κ}) g (E Φ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        rw [parIndLower_apply, hE, hE, h, map_mul, rAct_mul, Units.val_mul, mul_assoc])))
    exact (congrArg q this).trans (hq _ _)
  · have h3 := h2 (E Φ) hΦ
    rw [← E.symm_apply_apply Φ]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ h3 : E Φ ∈ Submodule.comap E.symm.toLinearMap _)
    rintro w ⟨h, z, hw⟩
    obtain ⟨Ψ, rfl⟩ := E.surjective z
    let Ψ' : SB (RankIn k a b {κ}) := twist (sbRep (lAct {κ}) (lAct_one _) (lAct_mul _)
      (continuous_slice (lAct {κ}) (continuous_lAct _))) ψ h Ψ
    have hΨ' : ∀ x, Ψ'.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) := fun _ => rfl
    clear_value Ψ'
    have : w = E (Ψ' - Ψ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        have h4 : rAct _ (colL e {κ} y h).1 x = lAct _ (rAct _ y.1 x) h := Subtype.ext (by
          show (rAct _ (lAct _ y.1 h) _).1 = _
          rw [rAct_val, lAct_val, lAct_val, rAct_val, Matrix.mul_assoc])
        rw [hw, Submodule.coe_sub, Pi.sub_apply, leftOp_apply, hE, hE, hE, Submodule.coe_sub, Pi.sub_apply,
          hΨ', h4]
        ring)))
    refine Submodule.subset_span ⟨h, Ψ, fun x => ?_⟩
    rw [this, LinearEquiv.coe_coe, E.symm_apply_apply, Submodule.coe_sub, Pi.sub_apply, hΨ']
end GlobalTheory.ThetaGLCover
