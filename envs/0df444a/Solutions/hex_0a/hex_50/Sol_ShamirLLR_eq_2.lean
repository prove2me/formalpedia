-- Prove2me | solution 1 for ShamirLLR.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:40:53.986618+00:00
-- url     : https://prove2.me/submissions/4a60db8e-f74b-42aa-a7e7-07380bc19513

import Mathlib
import Definitions.hex_60.hex_bc.Def_ShamirLLR_evalTuples
import Definitions.hex_82.hex_00.Def_ShamirLLR_deltaClass
import Definitions.hex_79.hex_82.Def_ShamirLLR_insec

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LLR2
open ShamirLLR IsingLTL.BeliefProp

lemma tv_tri {X : Type*} [Fintype X] (P Q R : X → ℝ) :
    tvDist P Q ≤ tvDist P R + tvDist R Q := by
  unfold tvDist
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

lemma tv_symm {X : Type*} [Fintype X] (P Q : X → ℝ) : tvDist P Q = tvDist Q P := by
  unfold tvDist; simp_rw [abs_sub_comm]

lemma kern_bit {p : ℕ} (h : ZMod p → Bool) (b : Bool) (z : ZMod p) :
    kern (bitMap h) b z = if h z = b then 1 else 0 := by
  unfold kern bitMap
  cases b <;> cases h z <;> simp

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma shamir_eq (a : ι → ZMod p) (d : ℕ) (s : ZMod p) (f : ι → ZMod p → Bool) :
    shamirLaw a d s f =
      codeLaw a d (fun i => bitMap (fun z => f i (s + a i * z))) := by
  funext y
  unfold shamirLaw codeLaw
  congr 1
  simp_rw [kern_bit, Finset.prod_boole]
  simp only [Finset.mem_univ, forall_const]
  rw [Finset.sum_boole]
  congr 2
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'; intro i
  have : s + ∑ j : Fin d, R j * a i ^ (j.val + 1) = s + a i * momentForm a d i R := by
    unfold momentForm; rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
  rw [this]

lemma indep_eq (a : ι → ZMod p) (ha : ∀ i, a i ≠ 0) (s : ZMod p) (f : ι → ZMod p → Bool) :
    indepLaw (fun i => bitMap (fun z => f i (s + a i * z))) = indepLaw (fun i => bitMap (f i)) := by
  funext y
  unfold indepLaw
  apply Finset.prod_congr rfl; intro i _
  congr 1
  have hb : Function.Bijective (fun z : ZMod p => s + a i * z) := by
    apply Finite.injective_iff_bijective.mp
    intro x x' hx
    have := mul_left_cancel₀ (ha i) (add_left_cancel hx)
    exact this
  exact Fintype.sum_bijective _ hb _ _ (fun z => by simp [kern_bit])

lemma le_delta (a : ι → ZMod p) (d : ℕ) (g : ι → ZMod p → Bool) :
    tvDist (codeLaw a d (fun i => bitMap (g i))) (indepLaw (fun i => bitMap (g i))) ≤ delta a d := by
  unfold delta
  exact le_ciSup (f := fun g : ι → ZMod p → Bool => tvDist (codeLaw a d (fun i => bitMap (g i))) (indepLaw (fun i => bitMap (g i)))) (Finite.bddAbove_range _) g

theorem main (a : ι → ZMod p) (ha : ∀ i, a i ≠ 0) (d : ℕ) : insec a d ≤ 2 * delta a d := by
  unfold insec
  apply ciSup_le; intro f
  apply ciSup_le; intro s
  apply ciSup_le; intro s'
  rw [shamir_eq, shamir_eq]
  set g := fun i z => f i (s + a i * z)
  set g' := fun i z => f i (s' + a i * z)
  have h1 := le_delta a d g
  have h2 := le_delta a d g'
  have e1 : indepLaw (fun i => bitMap (g i)) = indepLaw (fun i => bitMap (f i)) := indep_eq a ha s f
  have e2 : indepLaw (fun i => bitMap (g' i)) = indepLaw (fun i => bitMap (f i)) := indep_eq a ha s' f
  rw [e1] at h1; rw [e2] at h2
  calc _ ≤ _ := tv_tri _ _ (indepLaw (fun i => bitMap (f i)))
    _ ≤ delta a d + delta a d := by
        apply add_le_add h1
        rw [tv_symm]; exact h2
    _ = _ := by ring

end LLR2

open ShamirLLR in
theorem solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (m d : ℕ) (hd : 1 ≤ d) (hdm : d < m)
    (a : Fin m → ZMod p) (ha : a ∈ evalTuples p m) :
    insec a d ≤ 2 * delta a d := by
  unfold evalTuples at ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact LLR2.main a ha.1 d

