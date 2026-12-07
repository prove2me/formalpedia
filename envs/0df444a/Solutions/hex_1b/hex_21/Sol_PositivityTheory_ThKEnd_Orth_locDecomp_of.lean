-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.locDecomp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:13.389969+00:00
-- url     : https://prove2.me/submissions/60d3ea8b-cebf-48bc-83c7-6bce9af4d019

import Definitions.hex_5a.hex_77.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_PairLocOf
import Definitions.hex_61.hex_6e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_Imports
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Theorems.hex_54.hex_3c.Thm_PositivityTheory_ThKEnd_Orth_rapid_rt
import Theorems.hex_3a.hex_2e.Thm_PositivityTheory_ThKEnd_Orth_exists_op
import Theorems.hex_89.hex_e7.Thm_PositivityTheory_ThKEnd_Orth_mem_vals
import Theorems.hex_74.hex_04.Thm_PositivityTheory_ThKEnd_Orth_comes_of
import Theorems.hex_95.hex_8c.Thm_PositivityTheory_ThKEnd_Orth_upd_sb
import Theorems.hex_e3.hex_0c.Thm_PositivityTheory_ThKEnd_Orth_upd_cof
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_64.hex_e0.Thm_PositivityTheory_KCo_Near_symm
import Theorems.hex_ff.hex_b4.Thm_PositivityTheory_KCo_action_uniqueness
import Theorems.hex_19.hex_44.Thm_PositivityTheory_ThKEnd_Orth_decomp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution (hB : ThetaBasic) (hE : EpsOf) (hU : PositivityTheory.ThKF.Unimod) (hP : TriplePair) (hK : KDecay) (hF : SoFin) (hS : PolSch)
    (hD : DictSt) (hN : GoodNe) (h1 : KReal) (h2 : KFin) (h3 : KCoinv) : LocDecomp := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT f ⟨Φ, hΦ, Φ', hΦ', e⟩ hr v hv hv₁
  obtain ⟨p, p', -⟩ := hP F E σ B a a' G X om om' hT
  obtain ⟨R, hR⟩ := h1 F E σ B a a' G X om om' hT
  obtain ⟨Rf, hf⟩ := h2 F E σ B a a' G X om om' hT
  obtain ⟨k, k', -⟩ := (h3 F E σ B a a' G X om om' R Rf ⟨hT, hR, hf⟩).1 v hv
  obtain ⟨d1, d2⟩ := hK F E σ B a a' G X om om' hT
  obtain ⟨⟨t⟩, -⟩ := hN F E σ B a a' G X om om' hT v hv
  obtain ⟨A, hA⟩ := exists_op hD p t
  obtain ⟨A', hA'⟩ := exists_op hD p' t
  obtain ⟨q, hq⟩ := ((Rf.p v).domRestrict (SB _)).exists_rightInverse_of_surjective (by rw [LinearMap.range_domRestrict, hf.onto v])
  let ρ : UAt σ G.W (evFin F v) → Module.End ℂ (Rf.Pi v) := fun h => Rf.p v ∘ₗ A h ∘ₗ (SB _).subtype ∘ₗ q
  have r' : ∀ h, ∀ φ ∈ SB _, ρ h (Rf.p' v φ) = Rf.p' v (A' h φ) := fun h φ hφ =>
    hf.equiv v h.1 h.2 _ (q _).2 φ hφ _ (hA h _ (q _).2).1 _ (hA' h φ hφ).1 (hA h _ (q _).2).2 (hA' h φ hφ).2 (LinearMap.congr_fun hq _)
  have r₀ : ∀ h, ∀ φ ∈ SB _, ρ h (Rf.p v φ) = Rf.p v (A h φ) := fun h φ hφ => by
    obtain ⟨ψ, hψ, e⟩ : Rf.p v φ ∈ (SB _).map (Rf.p' v) := hf.onto' v ▸ Submodule.mem_top
    rw [← e, r' h ψ hψ]
    exact (hf.equiv v h.1 h.2 φ hφ ψ hψ _ (hA h φ hφ).1 _ (hA' h ψ hψ).1 (hA h φ hφ).2 (hA' h ψ hψ).2 e.symm).symm
  have ρ1 := fun h φ hφ => (⟨_, (hA h φ hφ).1, (hA h φ hφ).2, r₀ h φ hφ⟩ :
    ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, h.1)) φ φ₁ ∧ ρ h (Rf.p v φ) = Rf.p v φ₁)
  have ρ2 := fun h φ hφ => (⟨_, (hA' h φ hφ).1, (hA' h φ hφ).2, r' h φ hφ⟩ :
    ∃ φ₁ ∈ SB _, Acts (evFin F v) (om' (1, h.1)) φ φ₁ ∧ ρ h (Rf.p' v φ) = Rf.p' v φ₁)
  have := hf.nontriv v
  have key := decomp ρ (fun h => rt h.1) (fun N hN => hf.irred v N fun h hh φ hφ φ₁ _ hA₁ hm => by
      rw [action_uniqueness F _ v _ φ hφ _ _ hA₁ (hA ⟨h, hh⟩ φ hφ).2, ← r₀ _ φ hφ]
      exact hN _ _ hm) (rapid σ G.W) (fun h x hx => rapid_rt h.1 hx) hr (e ▸ sub_mem
    (mem_vals hB hE hU p (hf.onto v) (fun φ hφ => (k φ hφ).1) ρ1 _
      (fun Ψ hΨ => ⟨hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p Ψ hΨ, d1 Ψ (hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p Ψ hΨ)⟩)
      (fun _ ⟨f, a, φ, b, c, e⟩ => ⟨f, φ, b, c, e, fun ψ hψ => ⟨f, a, _, upd_sb b hψ, upd_cof c v ψ, rfl⟩⟩) Φ hΦ)
    (mem_vals hB hE hU p' (hf.onto' v) (fun φ hφ => (k' φ hφ).1) ρ2 _
      (fun Ψ hΨ => ⟨(hF F E σ B _ _ _ _ _ _ _ _ _ _ _ _ p').2.2.1 Ψ hΨ, (d2 Ψ hΨ).2.1⟩)
      (fun _ ⟨f, φ, b, c, o, e⟩ => ⟨f, φ, b, c, e, fun ψ hψ => ⟨f, _, upd_sb b hψ, upd_cof c v ψ, by
        rwa [Function.update_of_ne hv₁.symm], rfl⟩⟩) Φ' hΦ'.2))
  exact ⟨comes_of (hf.onto v) ρ1 key, comes_of (hf.onto' v) ρ2 key⟩
end PositivityTheory.ThKEnd.Orth
