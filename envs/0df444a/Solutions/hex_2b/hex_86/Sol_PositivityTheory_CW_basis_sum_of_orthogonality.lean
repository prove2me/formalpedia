-- Prove2me | solution 1 for PositivityTheory.CW.basis_sum_of_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:41:52.019802+00:00
-- url     : https://prove2.me/submissions/f6401f64-edb8-41db-8437-a550570ce32e

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
import Definitions.hex_7a.hex_41.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_WordFiltrationCommute
import Theorems.hex_b9.hex_4a.Thm_PositivityTheory_CW_EigenSumRepresentation_inner_basis
import Theorems.hex_50.hex_27.Thm_PositivityTheory_CW_EigenSumRepresentation_inner_h
import Theorems.hex_db.hex_37.Thm_PositivityTheory_CW_EigenSumRepresentation_inner_fc
import Theorems.hex_b4.hex_9b.Thm_PositivityTheory_CW_EigenSumRepresentation_beta_sum
import Theorems.hex_da.hex_a0.Thm_PositivityTheory_CW_EigenSumRepresentation_eig_sum
import Theorems.hex_6c.hex_ac.Thm_PositivityTheory_CW_EigenSumRepresentation_mem_nc_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open PositivityTheory PositivityTheory.CW
open EigenSumRepresentation
namespace PositivityTheory.CW
theorem _root_.solution : A0 → FunctionalCalculusLaws → EigenspacesOrthogonalAlt → BasisSumAsFormValues := by
  intro _ _ h11c n ε V _ _ E hM ι b μ hB φ S hS
  classical
  set T : Finset ι := S ∪ S.biUnion (fun i => (nc ε).biUnion (fun p => (b.repr (E p.1 p.2 (b i))).support)) with hT
  refine ⟨T, Finset.subset_union_left, fun f => ?_⟩
  have hsupp : ∀ i ∈ S, ∀ p ∈ nc ε, (b.repr (E p.1 p.2 (b i))).support ⊆ T := by
    intro i hi p hp j hj
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_biUnion.2 ⟨p, hp, hj⟩⟩
  set H : V := ∑ j ∈ T, starRingEnd ℂ (f (b j)) • b j with hH
  have hinner : ∀ y, (b.repr y).support ⊆ T → inner ℂ H y = f y := fun y hy => inner_h hB.on f T y hy
  have hfib : ∑ ν ∈ image μ T, (∑ j ∈ T with μ j = ν, starRingEnd ℂ (f (b j)) • b j) = H :=
    Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem μ hj) _
  have heig : ∀ ν, Eig ε E ν (∑ j ∈ T with μ j = ν, starRingEnd ℂ (f (b j)) • b j) := fun ν =>
    eig_sum hB.eig _ (fun j => starRingEnd ℂ (f (b j))) ν (fun j hj => (Finset.mem_filter.1 hj).2)
  have hdiag : ∑ ν ∈ image μ T, beta ε E (fc b μ φ) (∑ j ∈ T with μ j = ν, starRingEnd ℂ (f (b j)) • b j)
      (∑ j ∈ T with μ j = ν, starRingEnd ℂ (f (b j)) • b j) = beta ε E (fc b μ φ) H H := by
    rw [← hfib, beta_sum (v := fun ν => ∑ j ∈ T with μ j = ν, starRingEnd ℂ (f (b j)) • b j)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_eq_single_of_mem l hl]
    intro k _ hk
    exact h11c n ε V E hM ι b μ hB φ k l _ _ hk (heig k) (heig l)
  rw [← Complex.re_sum, hdiag]
  have hterm : ∀ p ∈ nc ε, ∀ i ∈ S, ‖b.repr (E p.1 p.2 H) i‖ = ‖f (E p.2 p.1 (b i))‖ := by
    intro p hp i hi
    have hsw : (p.2, p.1) ∈ nc ε := mem_nc_swap hp
    have hsign : adjSign ε p.1 p.2 = -1 := by
      simp only [nc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [adjSign, hp]
    rw [← inner_basis hB.on, ← inner_conj_symm, hM.uni p.1 p.2 H (b i), hinner _ (hsupp i hi _ hsw), hsign]
    simp
  have hbeta : beta ε E (fc b μ φ) H H =
      ∑ p ∈ nc ε, ∑ i ∈ S, ((φ (μ i) * ‖f (E p.2 p.1 (b i))‖ ^ 2 : ℝ) : ℂ) := by
    unfold beta
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_fc hB.on μ φ S hS]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hterm p hp i hi]
  rw [hbeta, Finset.sum_comm]
  simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => mem_nc_swap hp) (fun p hp => mem_nc_swap hp)
    (fun p _ => rfl) (fun p _ => rfl) (fun p _ => rfl)
end PositivityTheory.CW
