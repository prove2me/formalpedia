-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.coefficient_operators_hold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:55:35.296232+00:00
-- url     : https://prove2.me/submissions/c13d3c4b-80f4-4193-8420-d9e83ed3476e

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_88.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_descendToCoinvariants_toSym
import Theorems.hex_2b.hex_89.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_expand_coeff
import Theorems.hex_e6.hex_30.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_coeff_of_commute_C
import Theorems.hex_00.hex_93.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_prod_X_sub_C_mem_subring
import Theorems.hex_90.hex_2e.Thm_Formalism_CohomologicalDescent_Symmetrization_XComm_of
import Theorems.hex_8e.hex_23.Thm_Formalism_CohomologicalDescent_Symmetrization_jucys_murphy_commute_holds
import Theorems.hex_87.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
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
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem toSym_single_aux {kk ι MM : Type} [CommRing kk] [AddCommGroup MM] [Module kk MM]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (g : Fin n → ι) (u : MM) :
    toSym kk (Pi.single g u : (Fin n → ι) → MM) = Pi.single (cont g) u := by
  funext m
  simp only [toSym, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  by_cases h : cont g = m
  · subst h; rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hg; simp at hg
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, Ne.symm h]
    · intro b hb; simp at hb; have : b ≠ g := by rintro rfl; exact h hb
      simp [Pi.single_apply, this]
theorem solution : CoeffOps := by
  intro O K R P M _ _ _ _ _ _ _ _ _ _ _ _ EM hEM n
  set x : Fin n → Module.End K (Tens R P M n) := fun j => xJM K EM j with hx
  set Q : (Module.End K (Tens R P M n))[X] := AApoly K EM n with hQ
  have hAApoly : Q = (List.ofFn fun j => (X - C (x j))).prod := rfl
  have hxc : ∀ i j, Commute (x i) (x j) := fun i j => XComm_of jucys_murphy_commute_holds K R P M EM hEM n i j
  have hperm : ∀ (a : ℕ) (σ : Equiv.Perm (Fin n)), Commute (perm K σ) (Q.coeff a) :=
    fun a σ => commute_coeff_of_commute_C _ _ (lowering_operators_commute K R P M EM hEM n σ).2.1 a
  have hcc : ∀ a b : ℕ, Commute (Q.coeff a) (Q.coeff b) := by
    intro a b
    have hb : Q.coeff b ∈ Subring.centralizer (Set.range x) := by
      rw [hAApoly]; apply coeff_prod_X_sub_C_mem_subring; intro j
      rw [Subring.mem_centralizer_iff]; rintro _ ⟨i, rfl⟩; exact (hxc i j).eq
    have ha : Q.coeff a ∈ Subring.centralizer {Q.coeff b} := by
      rw [hAApoly]; apply coeff_prod_X_sub_C_mem_subring; intro j
      rw [Subring.mem_centralizer_iff]; rintro _ rfl
      rw [Subring.mem_centralizer_iff] at hb
      exact (hb (x j) ⟨j, rfl⟩).symm
    rw [Subring.mem_centralizer_iff] at ha
    exact (ha _ rfl).symm
  choose rep hrep using fun m : Sym (R × P) n => cont_surj_aux m
  have hsurj : ∀ y : Sym (R × P) n → M, toSym K (∑ m, Pi.single (rep m) (y m) : Tens R P M n) = y := by
    intro y; rw [map_sum]; simp_rw [toSym_single_aux, hrep]; exact Finset.univ_sum_single y
  refine ⟨fun a => descendToCoinvariants (Q.coeff a.val), ?_, ?_, ?_, ?_⟩
  · intro a z; exact descendToCoinvariants_toSym _ (fun σ => hperm a.val σ) z
  · intro a b
    show _ * _ = _ * _
    refine LinearMap.ext fun y => ?_
    rw [← hsurj y]
    simp only [Module.End.mul_apply, descendToCoinvariants_toSym _ (fun σ => hperm _ σ)]
    rw [← Module.End.mul_apply, (hcc a.val b.val).eq, Module.End.mul_apply]
  · intro t z
    rw [jucysMurphyProduct_expand_coeff]
    simp [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, map_smul,
      descendToCoinvariants_toSym _ (fun σ => hperm _ σ)]
    rfl
  · intro L hL a y hy m
    let Sr : Subring (Module.End K (Tens R P M n)) :=
      { carrier := {T | ∀ z : Tens R P M n, (∀ g, z g ∈ L (cont g)) → ∀ g, T z g ∈ L (cont g)}
        mul_mem' := fun hT hS z hz g => hT _ (hS z hz) g
        one_mem' := fun z hz => hz
        add_mem' := fun hT hS z hz g => add_mem (hT z hz g) (hS z hz g)
        zero_mem' := fun z _ g => zero_mem _
        neg_mem' := fun hT z hz g => neg_mem (hT z hz g) }
    have hmem : Q.coeff a.val ∈ Sr := by
      rw [hAApoly]; apply coeff_prod_X_sub_C_mem_subring; intro j z hz g; exact hL j z hz g
    have hz : ∀ g, (∑ m', Pi.single (rep m') (y m') : Tens R P M n) g ∈ L (cont g) := by
      intro g; rw [Finset.sum_apply]; refine Submodule.sum_mem _ (fun m' _ => ?_)
      by_cases h : g = rep m'
      · subst h; simp [hrep, hy]
      · simp [Pi.single_apply, h]
    rw [← hsurj y, descendToCoinvariants_toSym _ (fun σ => hperm _ σ), toSym_apply_sum_fiber]
    refine Submodule.sum_mem _ (fun g hg => ?_)
    rw [← (Finset.mem_filter.mp hg).2]
    exact hmem _ hz g

