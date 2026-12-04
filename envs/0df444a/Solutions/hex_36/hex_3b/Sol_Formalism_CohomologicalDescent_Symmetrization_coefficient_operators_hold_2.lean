-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.coefficient_operators_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:53.626141+00:00
-- url     : https://prove2.me/submissions/716949cb-36d2-4349-aa2e-3fa2dfe879cd

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_48.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_commute_abstract_holds
import Theorems.hex_8e.hex_23.Thm_Formalism_CohomologicalDescent_Symmetrization_jucys_murphy_commute_holds
import Theorems.hex_7c.hex_ba.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_C_jucysMurphyPoly
import Theorems.hex_90.hex_2e.Thm_Formalism_CohomologicalDescent_Symmetrization_XComm_of
import Theorems.hex_1f.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_AAComm_of
import Theorems.hex_b0.hex_eb.Thm_Formalism_CohomologicalDescent_Symmetrization_content_surjective
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
import Theorems.hex_9f.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_surjective
import Theorems.hex_e6.hex_30.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_coeff_of_commute_C
import Theorems.hex_00.hex_93.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_prod_X_sub_C_mem_subring
import Theorems.hex_2b.hex_89.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_expand_coeff
import Theorems.hex_88.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_descendToCoinvariants_toSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : CoeffOps := by
  intro O K R P M _ _ _ _ _ _ _ _ _ _ _ _ EM hEM n
  have hAA := AAComm_of symmetric_commute_abstract_holds jucys_murphy_commute_holds K R P M EM hEM n
  have hX := XComm_of jucys_murphy_commute_holds K R P M EM hEM n
  set p := (AApoly K EM n : (Module.End K (Tens R P M n))[X]) with hp
  have hperm : ∀ (a : ℕ) (σ : Equiv.Perm (Fin n)), Commute (perm K σ) (p.coeff a) :=
    fun a σ => commute_coeff_of_commute_C _ _ (hAA σ).2.1 a
  have hxc : ∀ (a : ℕ) (j : Fin n), Commute (p.coeff a) (xJM K EM j) := fun a j =>
    (commute_coeff_of_commute_C _ _ (commute_C_jucysMurphyPoly K EM _ (fun i => hX j i)) a).symm
  have hcc : ∀ a b : ℕ, Commute (p.coeff a) (p.coeff b) := fun a b =>
    commute_coeff_of_commute_C _ _ (commute_C_jucysMurphyPoly K EM _ (hxc a)) b
  have h1 : ∀ (a : ℕ) (z : Tens R P M n), descendToCoinvariants (p.coeff a) (toSym K z) = toSym K (p.coeff a z) :=
    fun a z => descendToCoinvariants_toSym _ (hperm a) z
  refine ⟨fun a => descendToCoinvariants (p.coeff a.val), fun a z => h1 a.val z, ?_, ?_, ?_⟩
  · intro a b
    refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := toSym_surjective (k := K) y
    simp only [Module.End.mul_apply]
    rw [h1, h1, h1, h1]
    have := congrArg (fun U : Module.End K (Tens R P M n) => U z) (hcc a.val b.val).eq
    simp only [Module.End.mul_apply] at this
    rw [this]
  · intro t z
    rw [jucysMurphyProduct_expand_coeff]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply, map_add,
      map_smul, map_sum, h1, ← hp]
  · intro L hL a y hy m
    let abelian₂ : AddSubgroup (Tens R P M n) :=
      { carrier := {z | ∀ g, z g ∈ L (cont g)}
        add_mem' := fun ha hb g => (L _).add_mem (ha g) (hb g)
        zero_mem' := fun g => (L _).zero_mem
        neg_mem' := fun ha g => (L _).neg_mem (ha g) }
    have hmem : p.coeff a.val ∈ stabilizerSubring (K := K) abelian₂ :=
      coeff_prod_X_sub_C_mem_subring (stabilizerSubring (K := K) abelian₂) n (fun j => xJM K EM j) (fun j z hz => hL j z hz) a.val
    let rep : Sym (R × P) n → (Fin n → R × P) := Function.surjInv content_surjective
    have hrep : ∀ m, cont (rep m) = m := Function.surjInv_eq _
    let z : Tens R P M n := fun g => if g = rep (cont g) then y (cont g) else 0
    have hz : ∀ g, z g ∈ L (cont g) := by
      intro g
      simp only [z]
      split_ifs
      · exact hy _
      · exact (L _).zero_mem
    have hzy : toSym K z = y := by
      funext m'
      rw [toSym_apply_sum_fiber, Finset.sum_eq_single (rep m')]
      · simp only [z, hrep, if_true]
      · intro g hg hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [z, hg, if_neg hne]
      · intro h
        exact absurd (by simp [hrep]) h
    have hcy : descendToCoinvariants (p.coeff a.val) y = toSym K (p.coeff a.val z) := by rw [← h1, hzy]
    show descendToCoinvariants (p.coeff a.val) y m ∈ L m
    rw [hcy, toSym_apply_sum_fiber]
    refine Submodule.sum_mem _ fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have := hmem z hz g
    rwa [hg] at this
end Formalism.CohomologicalDescent.Symmetrization
