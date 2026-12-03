-- Prove2me | solution 1 for CSPIdealMem.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T05:09:41.421585+00:00
-- url     : https://prove2.me/submissions/22dd598e-ef6b-4983-ae72-be9a34838ebb

import Mathlib
import Definitions.hex_1e.hex_1e.Def_CSPIdealMem_Indicator
open scoped BigOperators
open Classical
namespace CSPIdealMem

theorem eta_Tt {α : Type} [Fintype α] [DecidableEq α] {n d k : ℕ}
    (t : (Fin k → α) → α) (φ : Fin k → Fin n → α) :
    Tt t (fun j => eta d (φ j)) = eta d (fun x => t (fun j => φ j x)) := by
  funext S b
  unfold Tt
  let a0 : Fin k → (↥S.1 → α) := fun j => restr S.1 (φ j)
  rw [Finset.sum_eq_single a0]
  · have he : (fun x : ↥S.1 => t (fun j => a0 j x)) = restr S.1 (fun x => t (fun j => φ j x)) := rfl
    have hp : (∏ j, eta d (φ j) S (a0 j)) = 1 := by simp [eta,a0]
    rw [he,hp]
    unfold eta
    by_cases h : restr S.1 (fun x => t (fun j => φ j x)) = b <;> simp [h]
  · intro a ha hne
    have hj : ∃ j, a j ≠ a0 j := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨j,hj⟩ := hj
    have hz : ∏ i, eta d (φ i) S (a i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [eta,a0,Ne.symm hj]
    simp [hz]
  · simp

theorem Tt_prod_update {α : Type} [Fintype α] {n d k : ℕ}
    [DecidableEq (Fin k)] (m : Fin k → Bd α n d) (i : Fin k) (x : Bd α n d)
    (S : Sd n d) (a : Fin k → (↥S.1 → α)) :
    (∏ j, Function.update m i x j S (a j)) =
       x S (a i) * ∏ j ∈ Finset.univ.erase i, m j S (a j) := by
  have he : (fun j => Function.update m i x j S (a j)) =
      Function.update (fun j => m j S (a j)) i (x S (a i)) := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]

noncomputable def TtML {α : Type} [Fintype α] {n d k : ℕ}
    (t : (Fin k → α) → α) :
    MultilinearMap ℚ (fun _ : Fin k => Bd α n d) (Bd α n d) where
  toFun := Tt t
  map_update_add' := by
    intro inst m i x y
    funext S b
    change Tt t (Function.update m i (x+y)) S b =
      Tt t (Function.update m i x) S b + Tt t (Function.update m i y) S b
    unfold Tt
    simp_rw [@Tt_prod_update α _ n d k inst]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> simp [Pi.add_apply,add_mul]
  map_update_smul' := by
    intro inst m i c x
    funext S b
    change Tt t (Function.update m i (c • x)) S b = c * Tt t (Function.update m i x) S b
    unfold Tt
    simp_rw [@Tt_prod_update α _ n d k inst]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem indicator_closed {α : Type} [Fintype α] [DecidableEq α] {n d k : ℕ}
    (t : (Fin k → α) → α) (R : Set (Fin n → α)) (ht : PreservesRel t R) :
    ClosedUnder t (V d R) := by
  intro h hh
  let g : R → Bd α n d := fun r => eta d r.val
  have he : Set.range g = eta d '' R := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩; exact ⟨r.val,r.property,rfl⟩
    · rintro ⟨r,hr,rfl⟩; exact ⟨⟨r,hr⟩,rfl⟩
  have hex : ∀ j, ∃ c : R → ℚ, (∑ i : R, c i • g i) = h j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [he]
    exact hh j
  choose c hs using hex
  let M : MultilinearMap ℚ (fun _ : Fin k => Bd α n d) (Bd α n d) := TtML t
  change M h ∈ V d R
  rw [← show (fun j => ∑ i : R, c j i • g i) = h from funext hs, M.map_sum]
  apply Submodule.sum_mem
  intro r hr
  rw [M.map_smul_univ]
  apply Submodule.smul_mem
  change Tt t (fun j => eta d ((r j).val)) ∈ V d R
  rw [eta_Tt]
  exact Submodule.subset_span ⟨_,ht (fun j => (r j).val) (fun j => (r j).property),rfl⟩

end CSPIdealMem
open CSPIdealMem
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n d k : ℕ} (t : (Fin k → α) → α) :
    (∀ φ : Fin k → Fin n → α,
      Tt t (fun j => eta d (φ j)) = eta d (fun x => t (fun j => φ j x))) ∧
    ∀ R : Set (Fin n → α), PreservesRel t R → ClosedUnder t (V d R) :=
  ⟨eta_Tt t,indicator_closed t⟩
