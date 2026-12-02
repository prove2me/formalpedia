-- Prove2me | solution 1 for LateralTheory.E.CechSigmaProof.CechSigma_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:33.995916+00:00
-- url     : https://prove2.me/submissions/46a9d98c-2add-40f1-a23a-fbc8675cc998

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
import Theorems.hex_7a.hex_5d.Thm_LateralTheory_E_CechSigmaProof_cov_surj
import Theorems.hex_08.hex_ec.Thm_LateralTheory_E_CechSigmaProof_eqv_of_arrowIso
import Theorems.hex_6f.hex_be.Thm_LateralTheory_E_CechSigmaProof_eqv_of_comp_left
import Theorems.hex_9c.hex_47.Thm_LateralTheory_E_ZariskiLocalCech_eqv_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
namespace LateralTheory.E.CechSigmaProof
theorem _root_.solution (hL : LevelIso) : ZariskiLocalCech.CechSigma := by
  unfold LevelIso at hL
  intro hH R _ F Y X g O ι V hV hc hn
  obtain ⟨_, hA2, hA3, -⟩ := hH
  have hc' : g ⁻¹ᵁ O ≤ ⨆ j, g ⁻¹ᵁ V j := by
    rw [← Scheme.Hom.preimage_iSup]; exact pre_le g hc
  have := cov_surj O V hV hc
  have := cov_surj (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)) hc'
  have e1 : Eqv R (cechAug (cov O V hV)) F := hA2 R _ F
  have e2 : Eqv R (cechAug (cov (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)))) F := hA2 R _ F
  have e3 : Eqv R (Arrow.mapCechNerve (arr g O V hV)) F := by
    refine hA3 R _ F fun m => ?_
    obtain ⟨e⟩ := hL g O V hV m.unop.len
    have e' : Arrow.mk (disc.map ((Arrow.mapCechNerve (arr g O V hV)).app m)) ≅
        Arrow.mk (sch.map (Limits.Sigma.map fun j : Fin (m.unop.len + 1) → ι => g ∣_ (⨅ k, V (j k)))) :=
      (disc.mapArrow).mapIso e
    exact eqv_of_arrowIso e' (hn _)
  have w : Arrow.mapCechNerve (arr g O V hV) ≫ cechAug (cov O V hV) =
      cechAug (cov (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j))) ≫ sch.map (g ∣_ O) := by
    have h := (Arrow.mapAugmentedCechNerve (arr g O V hV)).w
    exact h
  have h4 : Eqv R (cechAug (cov (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j))) ≫ sch.map (g ∣_ O)) F := by
    rw [← w]; exact ZariskiLocalCech.eqv_comp e3 e1
  exact eqv_of_comp_left e2 h4
end LateralTheory.E.CechSigmaProof
