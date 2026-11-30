-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bounds_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:26:13.328582+00:00
-- url     : https://prove2.me/submissions/e09196aa-239c-4809-b448-a0ce5a30f1ce

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_04.hex_52.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_iter_chain
import Theorems.hex_4a.hex_3d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_two_mul_card_evens_le
import Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_expC_of
import Theorems.hex_63.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_kerChain_of_pchain
import Theorems.hex_1a.hex_72.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_smul_mem_of_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (h12 : CocyclesToWachVectorsBound W) (h36 : WachVectorSubmoduleChainBound W)
    (hR : RhoLift W) : LocalLiftingConditions W := by
  intro d T₁ T₂ F b S η m hset
  obtain ⟨s, hs, H12⟩ := h12 d T₁ T₂ F b S η m hset
  obtain ⟨e, he, H36⟩ := h36 d T₁ T₂ F b S η m hset
  have hR' := hR d T₁ T₂ F b S η m hset
  have hl : 11 ≤ PD.p := hset.2.1
  have hn : Even n := hset.2.2.1
  refine ⟨e + s, expC_of PD.p hl _ η S s e hs he, ?_, ?_⟩
  · intro FF _ _ _ _ g _
    obtain ⟨F₂, w, hch12, -, hhyp, hcls⟩ := H12 FF g
    obtain ⟨Fs, hch36, hP⟩ := iter_chain (lenO := lenOl PD (O := O)) (m := m)
      (c := lenC (finrank LL T₂.V) m PD.p (hpar n b S + η) S)
      (fun c Bs => ∀ (f : FF) (hf : f ∈ F₂), f ∈ Bs → ∀ j : ℕ, ∃ u : W.DD T₁,
        Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c u ∧
        Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (j + e)) • w c ⟨f, hf⟩ - W.map F u))
      (fun c => c ∈ evens n d) (fun c A Bs hBA hA f hf hfB => hA f hf (hBA hfB)) F₂ 6 3
      (fun c hc A hA => by
        obtain ⟨⟨F', hF', hch, hPc⟩, -⟩ :=
          H36 c hc FF A ((w c).comp (Submodule.inclusion hA)) (fun f => hhyp c hc _)
        exact ⟨F', hch, fun f _ hfF j => hPc ⟨f, hfF⟩ j⟩)
      (evens n d).toList (fun c hc => Finset.mem_toList.1 hc) F₂ le_rfl
    have hcard := two_mul_card_evens_le hn d
    rw [Finset.length_toList] at hch36
    refine kerChain_of_pchain F g n m _ (e + s) Fs _ _ ?_ ?_ (hch12.trans hch36) ?_
    · omega
    · omega
    · intro f hf
      have hf2 : f ∈ F₂ := hch36.le hf
      obtain ⟨κ, hκ, hsum⟩ := hcls ⟨f, hf2⟩
      refine smul_mem_of_sum F (evens n d) κ _ e s (fun c hc => ?_) hsum
      obtain ⟨u, hu, hpn⟩ := hP c (Finset.mem_toList.2 hc) f hf2 hf 0
      rw [zero_add] at hpn
      exact hR' c hc (w c ⟨f, hf2⟩) u (κ c) e hu (hκ c hc) hpn
  · intro hm z hz
    obtain ⟨F₂, w, -, h0, hhyp, hcls⟩ :=
      H12 O (LinearMap.toSpanSingleton O ↥(latticeFiniteCocycles PD T₂.L) ⟨z, hz⟩)
    have h1 : (1 : O) ∈ F₂ := by rw [h0 hm]; trivial
    obtain ⟨κ, hκ, hsum⟩ := hcls ⟨1, h1⟩
    have hg1 : ((LinearMap.toSpanSingleton O ↥(latticeFiniteCocycles PD T₂.L) ⟨z, hz⟩ 1 : ↥(latticeFiniteCocycles PD T₂.L)) :
        G → T₂.V) = z := by
      simp [LinearMap.toSpanSingleton_apply]
    rw [hg1] at hsum
    rw [show e + s + 3 * S = (e + 3 * S) + s by omega]
    refine smul_mem_of_sum F (evens n d) κ z (e + 3 * S) s (fun c hc => ?_) hsum
    obtain ⟨u, hu, hpn⟩ := (H36 c hc O F₂ (w c) (fun f => hhyp c hc f)).2 hm ⟨1, h1⟩ 0
    rw [zero_add] at hpn
    exact hR' c hc (w c ⟨1, h1⟩) u (κ c) (e + 3 * S) hu (hκ c hc) hpn
end Formalism.MainNotions.RamifiedCoefficientChains.S9
