-- Prove2me | solution 1 for GlobalTheory.HeckeGal.exists_abHom_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:50:14.222792+00:00
-- url     : https://prove2.me/submissions/dbfea581-5b85-4577-a8f9-fd836696c878

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousBijectiveAbelianizationOfAlgEqui
import Definitions.hex_38.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAbelianizedGaloisHomOfClosureIso
import Theorems.hex_e6.hex_62.Thm_GlobalTheory_HeckeGal_conjGal_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_HeckeGal_continuous_galHom_of_fix
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_HeckeGal_continuous_liftAb
import Theorems.hex_27.hex_45.Thm_GlobalTheory_HeckeGal_liftAb_toAb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HeckeGal
namespace GlobalTheory.HeckeGal
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (E' Ω' : Type) [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω']
    (φ : Ω ≃+* Ω') (j : E →+* E'), (∀ x, φ (algebraMap E Ω x) = algebraMap E' Ω' (j x)) →
    ∃ ρ : GlobalTheory.HeckeGal.Gab E' Ω' →* GlobalTheory.HeckeGal.Gab E Ω, Continuous ρ ∧
      ∀ (τ : Formalism.ConjugateSelfDual.G E' Ω') (σ : Formalism.ConjugateSelfDual.G E Ω), (∀ z, φ (σ z) = τ (φ z)) →
        ρ (GlobalTheory.HeckeGal.toAb E' Ω' τ) = GlobalTheory.HeckeGal.toAb E Ω σ := by
  intro E Ω _ _ _ _ _ E' Ω' _ _ _ _ _ φ j hφ
  haveI : Algebra.IsIntegral E' Ω' := (IsAlgClosure.isAlgebraic (R := E') (K := Ω')).isIntegral
  haveI : IsClosed ((commutator (Formalism.ConjugateSelfDual.G E Ω)).topologicalClosure : Set (Formalism.ConjugateSelfDual.G E Ω)) :=
    Subgroup.isClosed_topologicalClosure _
  let c := conjGal φ j hφ
  have hc : Continuous c :=
    continuous_galHom_of_fix c fun y => ⟨φ y, fun τ hτ => by
      rw [conjGal_apply, hτ, RingEquiv.symm_apply_apply]⟩
  let r : Formalism.ConjugateSelfDual.G E' Ω' →* Gab E Ω := (toAb E Ω).comp c
  have hr : Continuous r := QuotientGroup.continuous_mk.comp hc
  refine ⟨liftAb r hr, continuous_liftAb r hr, fun τ σ h => ?_⟩
  rw [liftAb_toAb]
  show toAb E Ω (c τ) = toAb E Ω σ
  congr 1
  ext z
  rw [conjGal_apply, ← h, RingEquiv.symm_apply_apply]
end GlobalTheory.HeckeGal
