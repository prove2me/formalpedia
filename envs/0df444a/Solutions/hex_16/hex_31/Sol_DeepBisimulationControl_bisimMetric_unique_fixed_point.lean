-- Prove2me | solution 1 for DeepBisimulationControl.bisimMetric_unique_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:12:09.186146+00:00
-- url     : https://prove2.me/submissions/bda2904f-ab61-46ed-a084-da9bbc108a2d

import Mathlib
import Definitions.hex_85.hex_1e.Def_DeepBisimulationControl_Basic

open Filter Topology

namespace DeepBisimulationControl

theorem _root_.solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (hP : IsKernel P) (R : S → A → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsPseudometric (bisimMetric P R c) ∧
    bisimOperator P R c (bisimMetric P R c) = bisimMetric P R c ∧
    ∀ d : S → S → ℝ, bisimOperator P R c d = d → d = bisimMetric P R c := by
  classical
  have prodCouple (s t : S) (a : A) : IsCoupling (P s a) (P t a)
      (fun x y => P s a x * P t a y) := by
    exact ⟨fun x y => mul_nonneg (hP.1 ..) (hP.1 ..),
      fun x => by rw [← Finset.mul_sum, hP.2, mul_one],
      fun y => by rw [← Finset.sum_mul, hP.2, one_mul]⟩
  have costShift (mu nu : S → ℝ) (hmu : ∑ x, mu x = 1)
      (g : S → S → ℝ) (hg : IsCoupling mu nu g) (d e : S → S → ℝ)
      (B : ℝ) (hb : ∀ x y, d x y ≤ e x y + B) :
      (∑ x, ∑ y, g x y * d x y) ≤ (∑ x, ∑ y, g x y * e x y) + B := by
    calc
      _ ≤ ∑ x, ∑ y, g x y * (e x y + B) := Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) (hg.1 x y)
      _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hg.2.1, hmu, one_mul]
  let cost (d g : S → S → ℝ) := ∑ x, ∑ y, g x y * d x y
  let W (d : S → S → ℝ) (s t : S) (a : A) := wasserstein1 d (P s a) (P t a)
  have lower (d : S → S → ℝ) (s t : S) (a : A) (b : ℝ)
      (h : ∀ g, IsCoupling (P s a) (P t a) g → b ≤ cost d g) : b ≤ W d s t a :=
    le_csInf ⟨_, _, prodCouple s t a, rfl⟩ (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)
  have point (d e : S → S → ℝ) (x y : S) : d x y ≤ e x y + dist d e := by
    have H := (dist_le_pi_dist (d x) (e x) y).trans (dist_le_pi_dist d e x)
    rw [Real.dist_eq] at H
    linarith [le_abs_self (d x y - e x y)]
  have upper (d : S → S → ℝ) (s t : S) (a : A) (g) (hg : IsCoupling (P s a) (P t a) g) :
      W d s t a ≤ cost d g := by
    unfold W wasserstein1
    apply csInf_le
    swap
    · exact ⟨g,hg,rfl⟩
    refine ⟨-dist (0 : S → S → ℝ) d, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    have H := costShift _ _ (hP.2 s a) f hf 0 d _ (point 0 d)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at H
    linarith
  have wshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t a) :
      W d s t a ≤ W e s t a + B := by
    apply sub_le_iff_le_add.mp
    apply lower
    intro g hg
    exact sub_le_iff_le_add.mpr ((upper d s t a g hg).trans (costShift _ _ (hP.2 ..) g hg d e B hb))
  let F := bisimOperator P R c
  let Q (d : S → S → ℝ) (s t : S) (a : A) := (1-c)*|R s a - R t a| + c * W d s t a
  have qle (d s t a) : Q d s t a ≤ F d s t := le_ciSup (Set.finite_range _).bddAbove a
  have fshift (d e : S → S → ℝ) (B) (hb : ∀ x y, d x y ≤ e x y + B) (s t) :
      F d s t ≤ F e s t + c*B := by
    apply ciSup_le
    intro a
    have H := mul_le_mul_of_nonneg_left (wshift d e B hb s t a) hc0
    have J := qle e s t a
    change (1-c)*_ + c * W d s t a ≤ _
    dsimp only [Q] at J
    linarith
  have contract : ContractingWith ⟨c,hc0⟩ F := by
    refine ⟨hc1, LipschitzWith.of_dist_le_mul fun d e => ?_⟩
    change dist (F d) (F e) ≤ c * dist d e
    apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
    intro s
    apply (dist_pi_le_iff (mul_nonneg hc0 dist_nonneg)).2
    intro t
    rw [Real.dist_eq, abs_le]
    have H := fshift e d _ (point e d) s t
    rw [dist_comm e d] at H
    constructor <;> linarith [fshift d e _ (point d e) s t]
  have wnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t a) : 0 ≤ W d s t a :=
    lower _ _ _ _ _ fun g hg => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hg.1 x y) (h x y)
  have fnn (d : S → S → ℝ) (h : ∀ x y, 0 ≤ d x y) (s t) : 0 ≤ F d s t := by
    let a : A := Classical.arbitrary A
    exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hc1.le) (abs_nonneg _))
      (mul_nonneg hc0 (wnn d h s t a))).trans (qle d s t a)
  let D (n : ℕ) := F^[n] 0
  have step (n) : D (n+1) = F (D n) := Function.iterate_succ_apply' ..
  have inc (n : ℕ) : D n ≤ D (n+1) := by
    induction n with
    | zero => exact fnn 0 (fun _ _ => le_rfl)
    | succ n ih =>
      rw [step (n+1), step n]
      intro s t
      simpa only [mul_zero, add_zero, step n] using fshift (D n) (D (n+1)) 0 (fun x y => by simpa using ih x y) s t
  let L := contract.fixedPoint F
  have lim (s t : S) : Tendsto (fun n => D n s t) atTop (𝓝 (L s t)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (contract.tendsto_iterate_fixedPoint 0) s) t)
  have ident : bisimMetric P R c = L := by
    funext s t
    have mono : Monotone (fun n => D n s t) := monotone_nat_of_le_succ fun n => inc n s t
    exact tendsto_nhds_unique (tendsto_atTop_ciSup mono
      ⟨L s t, by rintro _ ⟨n,rfl⟩; exact mono.ge_of_tendsto (lim s t) n⟩) (lim s t)
  rw [ident]
  refine ⟨?_, contract.fixedPoint_isFixedPt, fun d hd => contract.fixedPoint_unique hd⟩
  have preserves (d : S → S → ℝ) (hd : IsPseudometric d) : IsPseudometric (F d) := by
    obtain ⟨diag,nn,sym,tri⟩ := hd
    have wd (s : S) (a : A) : W d s s a = 0 := by
      apply le_antisymm _ (wnn d nn ..)
      let g (x y : S) := if x = y then P s a x else 0
      have hg : IsCoupling (P s a) (P s a) g :=
        ⟨fun x y => by dsimp [g]; split <;> simp [hP.1], fun x => by simp [g],
          fun y => by simp [g]⟩
      simpa [cost,g,ite_mul,diag] using upper d s s a g hg
    have ws (s t : S) (a : A) : W d s t a ≤ W d t s a := by
      apply lower
      intro g hg
      have H := upper d s t a (fun x y => g y x) ⟨fun x y => hg.1 y x,hg.2.2,hg.2.1⟩
      unfold cost at H ⊢
      rw [Finset.sum_comm] at H
      simpa only [sym] using H
    have wt (s t u : S) (a : A) : W d s u a ≤ W d s t a + W d t u a := by
      apply sub_le_iff_le_add'.mp
      apply lower
      intro g hg
      apply sub_le_iff_le_add'.mpr
      apply sub_le_iff_le_add.mp
      apply lower
      intro f hf
      let T (x y z : S) := f x y * g y z / P t a y
      have tn (x y z) : 0 ≤ T x y z := div_nonneg (mul_nonneg (hf.1 ..) (hg.1 ..)) (hP.1 ..)
      have row (x y) : ∑ z, T x y z = f x y := by
        simp only [T, ← Finset.sum_div, ← Finset.mul_sum, hg.2.1]
        by_cases h : P t a y = 0
        · have H := Finset.single_le_sum (f := fun i => f i y) (fun i _ => hf.1 i y) (Finset.mem_univ x)
          rw [hf.2.2, h] at H
          simp [h, le_antisymm H (hf.1 x y)]
        · field_simp
      have col (y z) : ∑ x, T x y z = g y z := by
        simp only [T, ← Finset.sum_div, ← Finset.sum_mul, hf.2.2]
        by_cases h : P t a y = 0
        · have H := Finset.single_le_sum (f := fun i => g y i) (fun i _ => hg.1 y i) (Finset.mem_univ z)
          rw [hg.2.1, h] at H
          simp [h, le_antisymm H (hg.1 y z)]
        · field_simp
      let j (x z : S) := ∑ y, T x y z
      have hj : IsCoupling (P s a) (P u a) j := by
        refine ⟨fun x z => Finset.sum_nonneg fun y _ => tn x y z, ?_, ?_⟩
        · intro x
          simp only [j, Finset.sum_comm (f := fun z y => T x y z), row, hf.2.1]
        · intro z
          simp only [j, Finset.sum_comm (f := fun x y => T x y z), col, hg.2.2]
      apply sub_le_iff_le_add.mpr
      apply (upper d s u a j hj).trans
      have perm (k : S → S → S → ℝ) :
          (∑ x, ∑ z, ∑ y, k x y z) = ∑ x, ∑ y, ∑ z, k x y z :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      unfold cost
      simp only [j, Finset.sum_mul]
      rw [perm]
      calc
        _ ≤ ∑ x, ∑ y, ∑ z, T x y z * (d x y + d y z) := Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (tri x y z) (tn x y z)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, row]
          rw [Finset.sum_comm (f := fun x y => ∑ z, T x y z * d y z)]
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, col]
    refine ⟨fun s => le_antisymm (ciSup_le fun a => ?_) (fnn d nn s s), fnn d nn, ?_, ?_⟩
    · change (1-c)*|R s a - R s a| + c * W d s s a ≤ 0
      simp [wd]
    · have one (s t) : F d s t ≤ F d t s := by
        apply ciSup_le
        intro a
        apply le_trans _ (qle d t s a)
        change (1-c)*|R s a - R t a| + c*W d s t a ≤ (1-c)*|R t a - R s a| + c*W d t s a
        rw [abs_sub_comm (R s a)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ws s t a) hc0)
      exact fun s t => le_antisymm (one s t) (one t s)
    · intro s t u
      apply ciSup_le
      intro a
      apply le_trans _ (add_le_add (qle d s t a) (qle d t u a))
      have H := mul_le_mul_of_nonneg_left (wt s t u a) hc0
      have J := mul_le_mul_of_nonneg_left (abs_sub_le (R s a) (R t a) (R u a)) (sub_nonneg.mpr hc1.le)
      change (1-c)*_ + c*W d s u a ≤ (1-c)*_ + c*W d s t a + ((1-c)*_ + c*W d t u a)
      linarith
  have dp (n : ℕ) : IsPseudometric (D n) := by
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => by simp [D]⟩
    | succ n ih => rw [step]; exact preserves _ ih
  exact ⟨fun s => tendsto_nhds_unique (lim s s) (by simpa only [(dp _).1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))),
    fun s t => ge_of_tendsto (lim s t) (Eventually.of_forall fun n => (dp n).2.1 s t),
    fun s t => tendsto_nhds_unique (lim s t) ((lim t s).congr fun n => (dp n).2.2.1 t s),
    fun s t u => le_of_tendsto_of_tendsto' (lim s u) ((lim s t).add (lim t u)) fun n => (dp n).2.2.2 s t u⟩

end DeepBisimulationControl
