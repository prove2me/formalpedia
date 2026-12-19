-- Prove2me | solution 1 for GlobalTheory.DomModels.domSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:46:55.811934+00:00
-- url     : https://prove2.me/submissions/b52eada3-4445-4c73-a1a6-d2cb2f854fbc

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOnLocalizedModelStatement
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomTrans
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHoldsStatement
import Definitions.hex_ce.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHoldsStatement
import Definitions.hex_72.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHoldsStatement
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
import Definitions.hex_85.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueSt
import Definitions.hex_4c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAmpleCoverLevelsStatement
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfConeStatement
import Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominationHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d2.hex_eb.Thm_GlobalTheory_ExtAtProof_extAtSt
import Theorems.hex_2a.hex_1c.Thm_GlobalTheory_T_ample_on_localized_model
import Theorems.hex_ca.hex_35.Thm_GlobalTheory_T_exists_finite_ample_cover_levels
import Theorems.hex_18.hex_76.Thm_GlobalTheory_T_fine_data_of_cone
import Theorems.hex_cf.hex_f8.Thm_GlobalTheory_T_free_closed_holds
import Theorems.hex_1a.hex_d7.Thm_GlobalTheory_T_free_trait_holds
import Theorems.hex_68.hex_4f.Thm_GlobalTheory_T_independent_spread_holds
import Theorems.hex_a6.hex_f5.Thm_GlobalTheory_TorRef_domTrans
import Theorems.hex_e2.hex_7b.Thm_GlobalTheory_TorRef_extendSt
import Theorems.hex_85.hex_84.Thm_GlobalTheory_TorRef_freeSt_of
import Theorems.hex_10.hex_c9.Thm_GlobalTheory_TorRef_glueSt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DomModels
namespace GlobalTheory.DomModels
theorem _root_.solution : DomSt := by
  have hFree : FreeSt := freeSt_of GlobalTheory.T.free_closed_holds GlobalTheory.T.independent_spread_holds GlobalTheory.T.free_trait_holds
  intro E _ _ _ H D hD Xo
  obtain ⟨s, M, hM1, hC⟩ := GlobalTheory.T.exists_finite_ample_cover_levels E H D hD Xo
  refine ⟨s, insert 1 (M.image (· ^ 2)), ?_, ?_⟩
  · intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact one_pos
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hN
      exact pow_pos (hM1 m hm) 2
  · intro l c hg Z hZ p W hp hW b₀ hb₀
    obtain ⟨I, _, R, _, a, b, ω, C, hcov, hamp, hdom⟩ := hC l c hg
    obtain ⟨i, b', hb'b, hb'ω, hD'⟩ := hdom p W hp hW b₀ hb₀
    obtain ⟨m, hmM, hm⟩ := hamp i
    have hZC : Dominates Z (C i) (b i) := by
      refine GlobalTheory.T.ample_on_localized_model hFree extendSt GlobalTheory.ExtAtProof.extAtSt glueSt E H D l (Xo l) c Z (R i) (a i) (b i) (ω i) (C i) m
        (hcov.2.1 i).1 (hcov.2.1 i).2.1 (hcov.2.1 i).2.2 (hM1 m hmM) hm fun z => ?_
      obtain ⟨R', _, _, _, ξ, t, hmap, P, k, γ, hCN, hξ, hEt, -, hTor, hfine, hcone⟩ := hZ z
      exact ⟨R', _, _, _, ξ, t, hmap, P, hCN, hξ, hEt.1,
        GlobalTheory.T.fine_data_of_cone E H R' t P k 1 γ hCN hTor hcone (hfine 1 (Finset.mem_insert_self _ _)),
        GlobalTheory.T.fine_data_of_cone E H R' t P k (m ^ 2) γ hCN hTor hcone
          (hfine (m ^ 2) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmM)))⟩
    have h := domTrans E H D l (Xo l) c (𝓞 c.F) (R i) (c.V W) (algebraMap (𝓞 c.F) c.F) (ω i) (c.V W).subtype Z (C i)
      (s.Y p W hp hW ⟨l, c, hg p hp⟩) (b i) b' hb'ω (hcov.2.1 i).2.1 hZC hD'
    rwa [hb'b] at h
end GlobalTheory.DomModels
