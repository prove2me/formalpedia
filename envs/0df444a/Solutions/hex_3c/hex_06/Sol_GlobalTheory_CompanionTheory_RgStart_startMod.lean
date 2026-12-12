-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStart.startMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:04:59.892994+00:00
-- url     : https://prove2.me/submissions/91b622b0-2a8d-4058-bc6f-420c9c8d1625

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_05.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfCommute
import Theorems.hex_02.hex_cb.Thm_GlobalTheory_CompanionTheory_RgStart_exists_char
import Theorems.hex_1e.hex_2e.Thm_GlobalTheory_CompanionTheory_RgStart_exists_kType
import Theorems.hex_da.hex_a4.Thm_GlobalTheory_CompanionTheory_RgStart_scalar_of_commute
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_CompanionTheory_RgStart_intWt
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_c9.hex_66.Thm_GlobalTheory_CuspRep_RankOne_exists_char
import Theorems.hex_88.hex_c2.Thm_GlobalTheory_KFinIrr_kMod_irred
import Theorems.hex_20.hex_6e.Thm_GlobalTheory_KTypeExists_exists_kType
import Theorems.hex_24.hex_37.Thm_GlobalTheory_Published_SvN_exists_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStart
open Formalism.REAL (GlRel KHighest IsWeight qdet)
open CompanionTheory.D.LK (IsKMod)
open CompanionTheory.RgExh
namespace GlobalTheory.CompanionTheory.RgStart
theorem _root_.solution : CompanionTheory.RgExh.Fin.StartMod := by
  intro n ε H _ _ _ σ hσ hirr hH D E hK
  obtain ⟨μ, S₀, hS₀⟩ := exists_kType hσ
  obtain ⟨v, hv0, -, -⟩ := hK.hw μ S₀ hS₀
  haveI : Nontrivial D := ⟨⟨v, 0, hv0⟩⟩
  refine ⟨⟨inferInstanceAs (Nontrivial D), GlobalTheory.KFinIrr.kMod_irred n ε H σ D E inferInstance hσ hirr hK⟩, ?_,
    intWt hσ hirr hK⟩
  exact exists_char E fun u => scalar_of_commute hσ hirr hK _ fun a b =>
    Formalism.REAL.qDetCentral _ n E hK.gl u a b
end GlobalTheory.CompanionTheory.RgStart
