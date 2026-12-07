-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_KFock_piProdSch__2821d6960c62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:28:28.904516+00:00
-- url     : https://prove2.me/submissions/7bc4d243-9973-48c7-8c18-5182ce8b4464

import Mathlib
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_3f.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_PiProdSchAlt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_d7.hex_f7.Thm_GlobalTheory_SchwartzHadamard_exists_schwartz_prod
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.SiegelWeilFormula.KFock
theorem _root_.solution (W : Type) [Fintype W] (S : W → 𝓢(V, ℂ)) :
    ∃ T : 𝓢(W → V, ℂ), ∀ y, T y = ∏ w, S w (y w) := by
  revert S
  change PositivityTheory.SiegelWeilFormula.KFock.PS V W
  refine Fintype.induction_empty_option (P := fun α (_ : Fintype α) => PositivityTheory.SiegelWeilFormula.KFock.PS V α)
    ?_ ?_ ?_ W
  · intro α β _ e hα S
    letI : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨T, hT⟩ := hα (fun a => S (e a))
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (PositivityTheory.SiegelWeilFormula.KFock.reidxCLE e) T,
      fun y => ?_⟩
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hT]
    exact Fintype.prod_equiv e _ _ (fun a => rfl)
  · intro S
    refine ⟨PositivityTheory.SiegelWeilFormula.KFock.oneSch, fun y => ?_⟩
    show (1 : ℂ) = _
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  · intro α _ hα S
    obtain ⟨T₀, hT₀⟩ := hα (fun a => S (some a))
    obtain ⟨f, hf⟩ := GlobalTheory.SchwartzHadamard.exists_schwartz_prod (S none) T₀
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (PositivityTheory.SiegelWeilFormula.KFock.optCLE α) f,
      fun y => ?_⟩
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hf, Fintype.prod_option]
    show S none (y none) * T₀ (fun a => y (some a)) = _
    rw [hT₀]
end PositivityTheory.SiegelWeilFormula.KFock
