-- Prove2me | solution 1 for DeepBisimulationControl.pi_bisim_metric_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:24:22.630448+00:00
-- url     : https://prove2.me/submissions/c4c3e985-6305-4a3e-89f0-6c00e123acc3

import Mathlib
import Definitions.hex_85.hex_1e.Def_DeepBisimulationControl_Basic

open Filter Topology

namespace DeepBisimulationControl

theorem _root_.solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (hP : IsKernel P) (R : S → A → ℝ) (gamma c : ℝ)
    (hg0 : 0 ≤ gamma) (hg1 : gamma < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (sigma : ℕ → S → A) (hsigma : IsPolicyIteration P R gamma sigma) :
    ∃ (K : ℕ) (sigmaStar : S → A),
      IsOptimalPolicy P R gamma (detPolicy sigmaStar) ∧ (∀ k, K ≤ k → sigma k = sigmaStar) ∧
      IsPseudometric (piBisimMetric P R c (detPolicy sigmaStar)) ∧
      piBisimOperator P R c (detPolicy sigmaStar) (piBisimMetric P R c (detPolicy sigmaStar)) =
        piBisimMetric P R c (detPolicy sigmaStar) ∧
      (∀ d : S → S → ℝ, IsPseudometric d → piBisimOperator P R c (detPolicy sigmaStar) d = d →
        ∀ s t, piBisimMetric P R c (detPolicy sigmaStar) s t ≤ d s t) ∧
      (∀ s t, Tendsto (fun n => policyIterationMetric P R c sigma n s t) atTop
        (𝓝 (piBisimMetric P R c (detPolicy sigmaStar) s t))) := by
  classical
  have stableStep (k : ℕ) (h : ∀ s a, qValue P R gamma (detPolicy (sigma k)) s a ≤
      qValue P R gamma (detPolicy (sigma k)) s (sigma k s)) : sigma (k+1) = sigma k :=
    funext fun s => (hsigma k s).2 (h s)
  have stableTail (K : ℕ) (h : sigma (K+1) = sigma K) :
      ∀ n, sigma (K+n) = sigma K := by
    have hmax (s a) := (hsigma K s).1 a
    simp only [h] at hmax
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change sigma ((K+n)+1) = sigma K
      rw [stableStep (K+n) (by simpa only [ih] using hmax), ih]
  let T (pi : S → A → ℝ) (v : S → ℝ) (x : S) :=
    policyReward R pi x + gamma * ∑ y, policyKernel P pi x y * v y
  have rows (pi : S → A → ℝ) (hp : IsPolicy pi) (x : S) :
      (∀ y, 0 ≤ policyKernel P pi x y) ∧ ∑ y, policyKernel P pi x y = 1 := by
    refine ⟨fun y => Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 ..) (hP.1 ..), ?_⟩
    simp only [policyKernel, Finset.sum_comm (f := fun y a => pi x a * P x a y),
      ← Finset.mul_sum, hP.2, mul_one, hp.2]
  have bell (pi : S → A → ℝ) (hp : IsPolicy pi) (x : S) :
      policyValue P R gamma pi x = T pi (policyValue P R gamma pi) x := by
    let K : S → S → ℝ := policyKernel P pi
    let r : S → ℝ := policyReward R pi
    let M : Matrix S S ℝ := Matrix.of K
    let u : ℕ → S → ℝ := fun n x => gamma ^ n * ((M ^ n).mulVec r) x
    let V : ℕ → S → ℝ := fun N x => ∑ n ∈ Finset.range N, u n x
    let Br : ℝ := ∑ x : S, |r x|
    have hK_nonneg (i j) := (rows pi hp i).1 j
    have hK_sum (i) : ∑ j, K i j = 1 := (rows pi hp i).2
    have hr_le : ∀ x, |r x| ≤ Br := fun x =>
      Finset.single_le_sum (fun y _ => abs_nonneg (r y)) (Finset.mem_univ x)
    have hu_zero : ∀ x, u 0 x = r x := by
      intro x
      change gamma ^ 0 * (((M ^ 0).mulVec r) x) = r x
      rw [pow_zero, pow_zero, one_mul, Matrix.one_mulVec]
    have hu_succ : ∀ n x, u (n + 1) x = gamma * ∑ x', K x x' * u n x' := by
      intro n x
      have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        rfl
      change gamma ^ (n + 1) * (((M ^ (n + 1)).mulVec r) x) = _
      rw [hM, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      change gamma ^ (n + 1) * (K x x' * ((M ^ n).mulVec r) x') =
        gamma * (K x x' * (gamma ^ n * ((M ^ n).mulVec r) x'))
      ring
    have hV_zero : ∀ x, V 0 x = 0 := fun _ => rfl
    have hV_succ : ∀ N x, V (N + 1) x = r x + gamma * ∑ x', K x x' * V N x' := by
      intro N x
      change ∑ n ∈ Finset.range (N + 1), u n x = _
      rw [Finset.sum_range_succ', hu_zero x, add_comm]
      congr 1
      calc ∑ n ∈ Finset.range N, u (n + 1) x
          = ∑ n ∈ Finset.range N, gamma * ∑ x', K x x' * u n x' :=
            Finset.sum_congr rfl fun n _ => hu_succ n x
        _ = gamma * ∑ n ∈ Finset.range N, ∑ x', K x x' * u n x' := by
            rw [← Finset.mul_sum]
        _ = gamma * ∑ x', ∑ n ∈ Finset.range N, K x x' * u n x' := by
            rw [Finset.sum_comm]
        _ = gamma * ∑ x', K x x' * V N x' := by
            congr 1
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [← Finset.mul_sum]
    have hM_bound : ∀ n x, |((M ^ n).mulVec r) x| ≤ Br := by
      intro n
      induction n with
      | zero =>
        intro x
        have h0 : ((M ^ 0).mulVec r) x = r x := by
          rw [pow_zero, Matrix.one_mulVec]
        rw [h0]
        exact hr_le x
      | succ n ih =>
        intro x
        have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          rfl
        rw [hM]
        calc |∑ x', K x x' * ((M ^ n).mulVec r) x'|
            ≤ ∑ x', |K x x' * ((M ^ n).mulVec r) x'| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x', K x x' * |((M ^ n).mulVec r) x'| := by
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [abs_mul, abs_of_nonneg (hK_nonneg x x')]
          _ ≤ ∑ x', K x x' * Br :=
              Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (ih x') (hK_nonneg x x')
          _ = Br := by
              rw [← Finset.sum_mul, hK_sum x, one_mul]
    have hu_bound : ∀ x n, ‖u n x‖ ≤ gamma ^ n * Br := by
      intro x n
      rw [Real.norm_eq_abs]
      change |gamma ^ n * ((M ^ n).mulVec r) x| ≤ gamma ^ n * Br
      rw [abs_mul, abs_of_nonneg (pow_nonneg hg0 n)]
      exact mul_le_mul_of_nonneg_left (hM_bound n x) (pow_nonneg hg0 n)
    have hu_summable : ∀ x, Summable (fun n => u n x) := by
      intro x
      have h1 : Summable (fun n : ℕ => gamma ^ n * Br) :=
        (summable_geometric_of_lt_one hg0 hg1).mul_right Br
      have h2 : Summable (fun n : ℕ => ‖u n x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hu_bound x) h1
      exact h2.of_norm
    have hV_tendsto : ∀ x, Tendsto (fun N => V N x) atTop (𝓝 (policyValue P R gamma pi x)) := by
      intro x
      exact ((hu_summable x).hasSum).tendsto_sum_nat
    have h := (hV_tendsto x).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique h
    change Tendsto (fun n => V (n+1) x) _ _
    simp only [hV_succ]
    exact tendsto_const_nhds.add ((tendsto_finsetSum _ fun y _ =>
      (hV_tendsto y).const_mul (K x y)).const_mul gamma)
  have comparison (pi : S → A → ℝ) (hp : IsPolicy pi) (v w : S → ℝ)
      (h : ∀ x, v x - w x ≤ T pi v x - T pi w x) : v ≤ w := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun y => v y - w y)
      ⟨x, Finset.mem_univ x⟩
    have H := h i
    dsimp [T] at H
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib] at H
    simp_rw [← mul_sub] at H
    have B := Finset.sum_le_sum (s := Finset.univ) (fun j hj =>
      mul_le_mul_of_nonneg_left (hi j hj) ((rows pi hp i).1 j))
    rw [← Finset.sum_mul, (rows pi hp i).2, one_mul] at B
    have J := H.trans (mul_le_mul_of_nonneg_left B hg0)
    have := hi x (Finset.mem_univ x)
    by_contra! hn
    nlinarith
  have det (p : S → A) : IsPolicy (detPolicy p) := by
    constructor
    · intro x a
      simp only [detPolicy]
      split <;> norm_num
    · intro x
      simp [detPolicy]
  let v (k : ℕ) := policyValue P R gamma (detPolicy (sigma k))
  have act (p : S → A) (k x) : T (detPolicy p) (v k) x =
      qValue P R gamma (detPolicy (sigma k)) x (p x) := by
    simp [T, v, policyKernel, policyReward, detPolicy, ite_mul, qValue]
  have own (k x) : v k x = qValue P R gamma (detPolicy (sigma k)) x (sigma k x) :=
    (bell _ (det _) x).trans (act _ _ _)
  have inc (k) : v k ≤ v (k+1) := by
    apply comparison _ (det _) 
    intro x
    exact sub_le_sub ((own k x).le.trans (by rw [act]; exact (hsigma k x).1 _))
      (bell _ (det _) x).ge
  have mono : Monotone v := monotone_nat_of_le_succ inc
  obtain ⟨K,N,hKN,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := sigma) (fun _ => Set.mem_univ _)
  have eqv : v K = v (K+1) := le_antisymm (inc K) (by
    have h := mono (show K+1 ≤ N by omega)
    simpa only [v, ← he] using h)
  have greedy (x a) : qValue P R gamma (detPolicy (sigma K)) x a ≤ v K x := by
    apply ((hsigma K x).1 a).trans
    rw [← act, eqv]
    exact (bell _ (det _) x).ge
  have tail := stableTail K (stableStep K (fun x a => (greedy x a).trans (own K x).le))
  have optimal : IsOptimalPolicy P R gamma (detPolicy (sigma K)) := by
    refine ⟨det _, fun x => ?_⟩
    have bound (pi : S → A → ℝ) (hp : IsPolicy pi) : policyValue P R gamma pi ≤ v K := by
      apply comparison _ hp
      intro y
      apply sub_le_sub (bell _ hp y).le
      change T pi (v K) y ≤ v K y
      calc
        _ = ∑ a, pi y a * qValue P R gamma (detPolicy (sigma K)) y a := by
          simp only [T, policyReward, policyKernel, qValue, mul_add, Finset.sum_add_distrib,
            Finset.sum_mul,
            Finset.mul_sum, v]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ a, pi y a * v K y := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (greedy y a) (hp.1 ..)
        _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
    apply le_antisymm
    · exact le_ciSup ⟨v K x, by rintro _ ⟨p,rfl⟩; exact bound _ p.2 x⟩
        (⟨detPolicy (sigma K),det _⟩ : {p // IsPolicy p})
    · letI : Nonempty {p : S → A → ℝ // IsPolicy p} := ⟨⟨_, det (sigma K)⟩⟩
      exact ciSup_le fun p => bound _ p.2 x
  let pi := detPolicy (sigma K)
  let p : S → Unit → S → ℝ := fun x _ => policyKernel P pi x
  let r : S → Unit → ℝ := fun x _ => policyReward R pi x
  have hker : IsKernel p := ⟨fun x _ y => (rows pi (det _) x).1 y,
    fun x _ => (rows pi (det _) x).2⟩
  have metric (P : S → Unit → S → ℝ) (hP : IsKernel P) (R : S → Unit → ℝ) :
      IsPseudometric (bisimMetric P R c) ∧
      bisimOperator P R c (bisimMetric P R c) = bisimMetric P R c ∧
      (∀ d, bisimOperator P R c d = d → d = bisimMetric P R c) ∧
      ∀ d, Tendsto (fun n : ℕ => (bisimOperator P R c)^[n] d) atTop (𝓝 (bisimMetric P R c)) := by
    classical
    have prodCouple (s t : S) (a : Unit) : IsCoupling (P s a) (P t a)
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
    let W (d : S → S → ℝ) (s t : S) (a : Unit) := wasserstein1 d (P s a) (P t a)
    have lower (d : S → S → ℝ) (s t : S) (a : Unit) (b : ℝ)
        (h : ∀ g, IsCoupling (P s a) (P t a) g → b ≤ cost d g) : b ≤ W d s t a :=
      le_csInf ⟨_, _, prodCouple s t a, rfl⟩ (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)
    have point (d e : S → S → ℝ) (x y : S) : d x y ≤ e x y + dist d e := by
      have H := (dist_le_pi_dist (d x) (e x) y).trans (dist_le_pi_dist d e x)
      rw [Real.dist_eq] at H
      linarith [le_abs_self (d x y - e x y)]
    have upper (d : S → S → ℝ) (s t : S) (a : Unit) (g) (hg : IsCoupling (P s a) (P t a) g) :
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
    let Q (d : S → S → ℝ) (s t : S) (a : Unit) := (1-c)*|R s a - R t a| + c * W d s t a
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
      let a : Unit := Classical.arbitrary Unit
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
    refine ⟨?_, contract.fixedPoint_isFixedPt, fun d hd => contract.fixedPoint_unique hd, contract.tendsto_iterate_fixedPoint⟩
    have preserves (d : S → S → ℝ) (hd : IsPseudometric d) : IsPseudometric (F d) := by
      obtain ⟨diag,nn,sym,tri⟩ := hd
      have wd (s : S) (a : Unit) : W d s s a = 0 := by
        apply le_antisymm _ (wnn d nn ..)
        let g (x y : S) := if x = y then P s a x else 0
        have hg : IsCoupling (P s a) (P s a) g :=
          ⟨fun x y => by dsimp [g]; split <;> simp [hP.1], fun x => by simp [g],
            fun y => by simp [g]⟩
        simpa [cost,g,ite_mul,diag] using upper d s s a g hg
      have ws (s t : S) (a : Unit) : W d s t a ≤ W d t s a := by
        apply lower
        intro g hg
        have H := upper d s t a (fun x y => g y x) ⟨fun x y => hg.1 y x,hg.2.2,hg.2.1⟩
        unfold cost at H ⊢
        rw [Finset.sum_comm] at H
        simpa only [sym] using H
      have wt (s t u : S) (a : Unit) : W d s u a ≤ W d s t a + W d t u a := by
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
  have op : bisimOperator p r c = piBisimOperator P R c pi := by
    funext d x y
    simp [bisimOperator, piBisimOperator, p, r]
  have mt : bisimMetric p r c = piBisimMetric P R c pi := by
    exact congrArg (fun F : (S → S → ℝ) → S → S → ℝ => fun x y => ⨆ n : ℕ, (F^[n] 0) x y) op
  obtain ⟨hm,hf,hu,hl⟩ := metric p hker r
  rw [mt] at hm hf hu hl
  rw [op] at hf hu hl
  refine ⟨K,sigma K,optimal,?_,hm,hf,?_,?_⟩
  · intro k hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact tail n
  · intro d _ h x y
    rw [hu d h]
  · let D := policyIterationMetric P R c sigma
    have shift (n : ℕ) : D (K+n) = (piBisimOperator P R c pi)^[n] (D K) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        change piBisimOperator P R c (detPolicy (sigma (K+n))) (D (K+n)) = _
        rw [tail, ih]
    intro x y
    apply (tendsto_add_atTop_iff_nat K).mp
    simpa only [Nat.add_comm _ K, ← shift, D] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hl (D K)) x) y)

end DeepBisimulationControl
