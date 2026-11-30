-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.continuous_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:47.06541+00:00
-- url     : https://prove2.me/submissions/f4b58c72-990f-4ffe-b512-189e5cc40c0c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Theorems.hex_36.hex_28.Thm_GlobalTheory_Published_StrongApprox_evalV_single_ne
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution (u : Pl F) : Continuous (inc u) := by
  classical
  cases u with
  | inl w =>
    exact (continuous_single w).prodMk continuous_const
  | inr v =>
    have hS : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) :=
      Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite
    let f : Fv F v → RestrictedProduct (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletion F)
        (fun u => (u.adicCompletionIntegers F : Set (u.adicCompletion F))) (Filter.principal {v}ᶜ) :=
      fun a => ⟨Pi.single v a, fun u hu => by
        rw [Set.mem_setOf_eq, Pi.single_eq_of_ne hu]; exact zero_mem _⟩
    have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single v)
    have h2 : Continuous (singleV F v) := by
      refine ((RestrictedProduct.continuous_inclusion hS).comp hf).congr fun a => ?_
      refine Subtype.ext (funext fun u => ?_)
      by_cases h : u = v
      · subst h
        exact (Pi.single_eq_same u a).trans (StrongApprox.evalV_single_same u a).symm
      · exact (Pi.single_eq_of_ne h a).trans (StrongApprox.evalV_single_ne h a).symm
    exact continuous_const.prodMk h2
end GlobalTheory.CompanionTheory.PlaneSA
