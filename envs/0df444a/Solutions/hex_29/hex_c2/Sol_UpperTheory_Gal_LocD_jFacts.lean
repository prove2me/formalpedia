-- Prove2me | solution 1 for UpperTheory.Gal.LocD.jFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:52:14.734813+00:00
-- url     : https://prove2.me/submissions/08f7ed71-75d1-4fbc-8e90-003bb178e888

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Definitions.hex_1a.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnMixed
import Definitions.hex_78.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_JacquetBorelNontrivialOfCharacterSupport
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportOfPrincipalSeriesSubquotient
import Definitions.hex_72.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSegmentRepLengthOneUnramified
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjective
import Definitions.hex_1e.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_LocDescOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_49.hex_8b.Thm_GlobalTheory_CompanionTheory_GeoLink_geometricLemma
import Theorems.hex_0a.hex_6a.Thm_GlobalTheory_CompanionTheory_SphSupp_hasSupport_prinSeries
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_69.hex_d1.Thm_GlobalTheory_bernsteinZelevinskyFiniteness_holds
import Theorems.hex_fa.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_geometricLemma
import Theorems.hex_a7.hex_63.Thm_UpperTheory_V_AlgebraTools_jqMult
import Theorems.hex_25.hex_5d.Thm_UpperTheory_jacquet_borel_nontrivial_of_character_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD
namespace UpperTheory.Gal.LocD
theorem _root_.solution : JFacts := by
  intro E _ _ _ _ n V _ _ π hi ω hω h
  have hs : IsSmooth π := h.isSmooth (isSmooth_parInd _ _)
  have hsupp := GlobalTheory.CompanionTheory.SphSupp.hasSupport_prinSeries n ω hω ⟨V, π, hs, hi⟩ h
  obtain ⟨hf, -, hm⟩ := UpperTheory.V.AlgebraTools.jqMult UpperTheory.Lit.Mix.geometricLemma GlobalTheory.bernsteinZelevinskyFiniteness_holds
    E n V π ω hs hω h
  refine ⟨hs, UpperTheory.jacquet_borel_nontrivial_of_character_support UpperTheory.Lit.Mix.geometricLemma UpperTheory.Lit.Mix.polynomialRing E n V π _ hsupp fun y hy => ?_,
    hf, fun μ hμ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    rfl
  · have h1 := lt_of_lt_of_le (Nat.pos_of_ne_zero fun e => hμ (Submodule.finrank_eq_zero.1 e)) (hm μ)
    obtain ⟨w⟩ := (Nat.card_pos_iff.1 h1).1
    exact ⟨w.1, w.2⟩
end UpperTheory.Gal.LocD
