-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegQuot.stdQuotGeneric_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:50:02.530101+00:00
-- url     : https://prove2.me/submissions/ab3f0363-60ab-402b-8744-e4fefc1d59f8

import Mathlib
import Definitions.hex_d7.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_StdIrrQuotGeneric
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_9b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardQuotientGenericOfIrreducible
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_41.hex_87.Thm_GlobalTheory_SmGL_IrrQuot_exists_irreducible_smooth_quotient
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegQuot
namespace GlobalTheory.CompanionTheory.BZSegQuot
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.StdIrrQuotGeneric k → GlobalTheory.BZSeg.ProdIrrFiniteLength k →
    GlobalTheory.BZSeg.StdQuotGeneric k := by
  intro k _ _ _ _ hI hL h N Δ x hd hΔ ho W _ _ τ f hf hW
  have hs : IsSmooth τ := (IsSubquotient.of_surjective f hf).isSmooth (isSmooth_prodIrr x hd)
  have hl : HasFiniteLength τ := IsFiniteLength.of_surjective (hL h N x hd)
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ τ f) hf
  obtain ⟨Y, _, _, τ', -, hi, q, hq⟩ := GlobalTheory.SmGL.IrrQuot.exists_irreducible_smooth_quotient τ hs hl hW
  obtain ⟨ψ, hc, h1, hg⟩ := hI h N Δ x hd hΔ ho Y τ' (q.comp f) (hq.comp hf) hi
  refine ⟨ψ, hc, h1, nontrivial_twJacquet_of_surjective q.toLinearMap hq (fun u v => ?_) hg⟩
  refine Submodule.subset_span ⟨u, q v, ?_⟩
  rw [map_sub, map_smul]
  exact congrArg (· - _) (q.isIntertwining _ _ (u : GL (Fin N) k) v)
end GlobalTheory.CompanionTheory.BZSegQuot
