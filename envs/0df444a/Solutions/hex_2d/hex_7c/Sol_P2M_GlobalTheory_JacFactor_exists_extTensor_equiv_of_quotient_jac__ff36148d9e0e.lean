-- Prove2me | solution 1 for P2M_GlobalTheory_JacFactor_exists_extTensor_equiv_of_quotient_jac__ff36148d9e0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:05:28.663232+00:00
-- url     : https://prove2.me/submissions/8c88530d-dc7e-4ac0-b8a2-466fed01c71e

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleTensorOfJacquetSubquotient
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_bb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBijectiveOfIsSubquotient
import Theorems.hex_03.hex_c7.Thm_P2M_GlobalTheory_JacFactor_exists_extTensor_of_isSubquotient_jac__690690eeccfc
import Theorems.hex_ef.hex_68.Thm_GlobalTheory_JacFactor_isIrreducible_extTensor
import Theorems.hex_33.hex_fe.Thm_GlobalTheory_JacFactor_exists_bijective_of_isSubquotient
import Theorems.hex_32.hex_67.Thm_GlobalTheory_SchurAdm_schur_admissible
import Theorems.hex_6a.hex_10.Thm_GlobalTheory_SchurAdmissibility_schur_admissible
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.JacFactor
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.ZelevinskyPolynomialRing →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsSmooth π → π.IsIrreducible → ∀ (a b : ℕ) (h : a + b = n) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (GL (Fin a) k × GL (Fin b) k) Y), IsSmooth τ → τ.IsIrreducible →
    ∀ q : (jac₂ (stdSum h) π).IntertwiningMap τ, Function.Surjective q →
    ∃ (W W' : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : AddCommGroup W') (_ : Module ℂ W')
      (σ : Representation ℂ (GL (Fin a) k) W) (ρ : Representation ℂ (GL (Fin b) k) W'),
      IsSmooth σ ∧ σ.IsIrreducible ∧ IsSmooth ρ ∧ ρ.IsIrreducible ∧
      ∃ ψ : τ.IntertwiningMap (extTensor σ ρ), Function.Bijective ψ := by
  intro hBZ hGL _ k _ _ _ _ n V _ _ π hπ hirr a b h Y _ _ τ _ hτ q hq
  obtain ⟨W, W', i1, i2, i3, i4, σ, ρ, hσs, hσ, hρs, hρ, hsub⟩ :=
    GlobalTheory.JacFactor.exists_extTensor_of_isSubquotient_jac₂ hGL π hπ hirr h τ hτ
      (IsSubquotient.of_surjective q hq)
  have hSσ := GlobalTheory.SchurAdm.schur_admissible _ (GlobalTheory.SplitWeil.KO k (Fin a)) GlobalTheory.SplitFlip.isOpen_KO
    GlobalTheory.SplitFlip.isCompact_KO W σ hσ ((hBZ k).1 (Fin a) W σ hσs hσ)
  have hSρ := GlobalTheory.SchurAdm.schur_admissible _ (GlobalTheory.SplitWeil.KO k (Fin b)) GlobalTheory.SplitFlip.isOpen_KO
    GlobalTheory.SplitFlip.isCompact_KO W' ρ hρ ((hBZ k).1 (Fin b) W' ρ hρs hρ)
  obtain ⟨ψ, hψ⟩ := GlobalTheory.JacFactor.exists_bijective_of_isSubquotient hτ
    (GlobalTheory.JacFactor.isIrreducible_extTensor σ ρ hσ hρ hSσ hSρ) hsub
  exact ⟨W, W', i1, i2, i3, i4, σ, ρ, hσs, hσ, hρs, hρ, ψ, hψ⟩
end GlobalTheory.JacFactor
