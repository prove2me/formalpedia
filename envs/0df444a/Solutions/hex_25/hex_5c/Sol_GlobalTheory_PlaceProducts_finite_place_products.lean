-- Prove2me | solution 1 for GlobalTheory.PlaceProducts.finite_place_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:08:13.840076+00:00
-- url     : https://prove2.me/submissions/5a4599b2-66fe-437e-8697-b4edd85bfdea

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_96.hex_97.Thm_GlobalTheory_PlaceProducts_inf_peT
import Theorems.hex_26.hex_51.Thm_GlobalTheory_PlaceProducts_comp_peT
import Theorems.hex_2f.hex_fc.Thm_GlobalTheory_PlaceProducts_mem_idAt
import Theorems.hex_1c.hex_6f.Thm_GlobalTheory_PlaceProducts_mem_grpAt
import Theorems.hex_ef.hex_e4.Thm_GlobalTheory_PlaceProducts_exists_list
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_PlaceProducts_hom_loc_one
import Theorems.hex_25.hex_09.Thm_GlobalTheory_PlaceProducts_hom_loc_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.PlaceProducts
theorem _root_.solution : ∀ (D : D7) (S : HSp D) (L : Lat S) (P : Pl D → Prop) (κ : GA D S), IsSelfDualC S L →
    InK S L P κ → ∀ Fs : Finset (Pl D), ∃ l : List (GA D S), (∀ y ∈ l, ∃ v, P v ∧ InK S L (· = v) y) ∧
      (∀ i j, infPart D (Formalism.L2.Theta.mt S l.prod i j) = infPart D (Formalism.L2.Theta.mt S κ i j)) ∧
      (∀ w ∈ Fs, ∀ i j, GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S l.prod i j) =
        GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S κ i j)) ∧
      ∀ w, w ∉ Fs → ∀ i j, GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S l.prod i j) =
        GlobalTheory.FinPl.compAt D w ((1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j) := by
  intro D S L P κ _ hκ Fs
  obtain ⟨l, hl, hp⟩ := exists_list S L P hκ (Fs.filter P) fun v hv => (Finset.mem_filter.1 hv).2
  have hK := mem_grpAt.1 hκ.1
  refine ⟨l, hl, fun i j => ?_, fun w hw i j => ?_, fun w hw i j => ?_⟩
  · rw [hp, locM_apply, hom_loc_zero (infPart D) (inf_peT _)]
    have := (mem_idAt.1 (hK i j)).1
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · rw [hp, locM_apply]
    by_cases hPw : P w
    · have hc : compAt D w (peT D (Fs.filter P)) = 1 := by
        rw [comp_peT, if_pos (Finset.mem_filter.2 ⟨hw, hPw⟩)]
      exact hom_loc_one (compAt D w) hc _ _
    · have hc : compAt D w (peT D (Fs.filter P)) = 0 := by
        rw [comp_peT, if_neg fun h => hPw (Finset.mem_filter.1 h).2]
      have := (mem_idAt.1 (hK i j)).2 w hPw
      rw [map_sub, sub_eq_zero] at this
      rw [hom_loc_zero (compAt D w) hc]
      exact this.symm
  · have e1 : mt S l.prod i j = peT D (Fs.filter P) * mt S κ i j +
        (1 - peT D (Fs.filter P)) * (1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j := by rw [hp, locM_apply]
    refine (congrArg (compAt D w) e1).trans (hom_loc_zero (compAt D w) ?_ _ _)
    rw [comp_peT, if_neg fun h => hw (Finset.mem_filter.1 h).1]
end GlobalTheory.PlaceProducts
