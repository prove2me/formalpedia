-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSeg.Unlinked.isIrreducible_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:14.03409+00:00
-- url     : https://prove2.me/submissions/0855a156-a94f-4736-ab09-e5234250155a

import Mathlib
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_34.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoSegmentNongenericQuotient
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_7b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducible
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_65.hex_b7.Thm_GlobalTheory_CompanionTheory_BZSeg_TwoSeg_not_isGeneric_quotRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg GlobalTheory.CompanionTheory.BZSeg.Unlinked
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.BZSeg.Unlinked
theorem _root_.solution {ψ : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (π : Representation ℂ (GL (Fin N) k) V) [Nontrivial V] (hπ : IsSmooth π)
    (hr : Module.rank ℂ (TwJacquet π (unipB k (Fin N)) (whitChar ψ N)) ≤ 1)
    (hsub : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W)
      (f : σ.IntertwiningMap π), Function.Injective f → Nontrivial W → IsGeneric σ)
    (hquo : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (GL (Fin N) k) W)
      (f : π.IntertwiningMap τ), Function.Surjective f → Nontrivial W → IsGeneric τ) :
    π.IsIrreducible := by
  have hbt : (⊥ : Subrepresentation π) ≠ ⊤ := by
    intro e
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h2 : v ∈ (⊤ : Subrepresentation π).toSubmodule := trivial
    rw [← e] at h2
    exact hv h2
  haveI : Nontrivial (Subrepresentation π) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨fun S => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hb, ht⟩ := hc
  have hinj : Function.Injective (subIncl π S) := Subtype.val_injective
  have hSn : Nontrivial S.toSubmodule := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hb (Subrepresentation.toSubmodule_injective ?_)
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : S.toSubmodule) 0)
  have hrange : LinearMap.range (subIncl π S).toLinearMap = S.toSubmodule := Submodule.range_subtype _
  have hQn : Nontrivial (V ⧸ LinearMap.range (subIncl π S).toLinearMap) := by
    refine Submodule.Quotient.nontrivial_iff.2 ?_
    rw [hrange]
    intro e
    exact ht (Subrepresentation.toSubmodule_injective e)
  have hσ := hsub _ S.toRepresentation (subIncl π S) hinj hSn
  exact GlobalTheory.CompanionTheory.BZSeg.TwoSeg.not_isGeneric_quotRep hψ h1 π _ (subIncl π S) hinj hπ hr hσ
    (hquo _ _ (quotProj π _ (subIncl π S)) (Submodule.mkQ_surjective _) hQn)
end GlobalTheory.CompanionTheory.BZSeg.Unlinked
