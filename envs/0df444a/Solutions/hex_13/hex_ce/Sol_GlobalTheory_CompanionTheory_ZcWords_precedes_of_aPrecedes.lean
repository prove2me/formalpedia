-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcWords.precedes_of_aPrecedes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:49.99029+00:00
-- url     : https://prove2.me/submissions/349bed6e-98b8-4a89-8375-a046d9c6c018

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightAntisymmetricEqStatement
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEq
import Theorems.hex_e0.hex_fd.Thm_GlobalTheory_CompanionTheory_ZcWords_val_sNu_iterate
import Theorems.hex_d1.hex_fe.Thm_GlobalTheory_CompanionTheory_ZcWords_image_carrier
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_CompanionTheory_ZcWords_carrier_subset
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcWords
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZcWords
theorem _root_.solution {Δ Δ' : Segment k} (h : Comb.APrecedes sNu (toA Δ) (toA Δ')) : Δ.Precedes Δ' := by
  obtain ⟨⟨⟨Γ, hΓ⟩, h1, h2⟩, j, hj, hs⟩ := h
  refine ⟨⟨⟨Segment.ofFirst Γ.start.1 Γ.start.2 Γ.len Γ.len_pos, ?_⟩, fun e => h1 (carrier_subset e),
    fun e => h2 (carrier_subset e)⟩, j, hj, ?_⟩
  · have e : toA (Segment.ofFirst Γ.start.1 Γ.start.2 Γ.len Γ.len_pos) = Γ := rfl
    rw [← image_carrier, e, hΓ, Set.image_union, image_carrier, image_carrier]
  · exact (congrArg Subtype.val hs).trans (val_sNu_iterate _ j)
end GlobalTheory.CompanionTheory.ZcWords
