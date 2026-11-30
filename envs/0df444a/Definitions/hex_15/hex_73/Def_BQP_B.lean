-- Prove2me | Definitions.hex_15.hex_73.Def_BQP_B
-- name    : BQP_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:57:44.212522+00:00
-- url     : https://prove2.me/theorems/1573158e-9762-5cba-925e-ae2787855ee6
-- title:
--   Objective recursion, Lemma 2.1 and Lemma 2.2 (value form)
-- statement:
--   The objective as a recursion, Lemma 2.1 and Lemma 2.2 in value form.
--
--   For an admissible policy tree $t$ (every job started exactly once on every branch, deliberate idling allowed, real start times), the expected total completion time equals the recursive cost $\mathrm{rc}(t)=s+q_jp_j+(1-q_j)\mathrm{rc}(t_0)+q_j\mathrm{rc}(t_1)$, and the infimum over randomized admissible policies is at least the infimum over deterministic admissible trees. With $V(r,U)$ the non-idling Bellman value from release vector $r$:
--
--   1. $V$ is monotone under domination of release vectors up to relabeling of machines.
--   2. (Lemma 2.1) every admissible tree from a state with release vector $r$ and remaining jobs $U$ satisfies $V(r,U)\le\mathrm{rc}(t)$.
--   3. (Lemma 2.2) for $r\ge0$ and $W\subseteq U$: $V(r,W)+\sum_{j\in U\setminus W}q_jp_j\le V(r,U)$.
--   4. If sizes are increased by at most a factor $c\ge1$, then $V'(c\,r,U)\le c\,V(r,U)$ (the rounding loss of Section 4.5).
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_74.hex_f8.Def_BQP_A
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

namespace B

theorem pr_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ pr I j := by
  simp only [pr]; exact_mod_cast (I.probability_pos j).le

theorem pr_le_one (I : Instance N m) (j : Fin N) : pr I j ≤ 1 := by
  simp only [pr]; exact_mod_cast I.probability_le_one j

theorem sz_pos (I : Instance N m) (j : Fin N) : 0 < sz I j := by
  simp only [sz]; exact_mod_cast I.size_pos j

theorem mu_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ mu I j :=
  mul_nonneg (pr_nonneg I j) (sz_pos I j).le

theorem rarg_le [NeZero m] (r : Fin m → ℝ) (k : Fin m) : r (rarg r) ≤ r k := rmin_le r k

noncomputable def facR (I : Instance N m) (j : Fin N) (b : Bool) : ℝ :=
  if b then pr I j else 1 - pr I j

noncomputable def wR (I : Instance N m) (ω : Outcome N) : ℝ := ∏ i, facR I i (ω i)

theorem wR_nonneg (I : Instance N m) (ω : Outcome N) : 0 ≤ wR I ω := by
  apply Finset.prod_nonneg; intro i _
  unfold facR; split_ifs
  · exact pr_nonneg I i
  · exact sub_nonneg.2 (pr_le_one I i)

theorem coe_outcomeWeight (I : Instance N m) (ω : Outcome N) :
    ((outcomeWeight I ω : ℝ≥0) : ℝ) = wR I ω := by
  unfold outcomeWeight wR
  rw [NNReal.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  unfold facR
  have hc : ((chance I i : ℝ≥0) : ℝ) = pr I i := rfl
  have hle : chance I i ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; exact pr_le_one I i
  split_ifs
  · exact hc
  · rw [NNReal.coe_sub hle, hc, NNReal.coe_one]

theorem sum_wR (I : Instance N m) : ∑ ω : Outcome N, wR I ω = 1 := by
  unfold wR
  rw [← Fintype.prod_sum (fun i b => facR I i b)]
  apply Finset.prod_eq_one
  intro i _
  simp [facR]

theorem sum_split (I : Instance N m) (j : Fin N) (h : Outcome N → ℝ)
    (hh : ∀ ω b, h (Function.update ω j b) = h ω) (b : Bool) :
    ∑ ω : Outcome N, wR I ω * (if ω j = b then h ω else 0) =
      facR I j b * ∑ ω : Outcome N, wR I ω * h ω := by
  classical
  set W' : Outcome N → ℝ := fun ω => ∏ i ∈ Finset.univ.erase j, facR I i (ω i) with hW'
  have hw : ∀ ω, wR I ω = facR I j (ω j) * W' ω := by
    intro ω; unfold wR; rw [hW']; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  set fl : Outcome N → Outcome N := fun ω => Function.update ω j (!ω j) with hfl
  have hinv : Function.Involutive fl := by
    intro ω; simp only [hfl, Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self]
  have hW'fl : ∀ ω, W' (fl ω) = W' ω := by
    intro ω; rw [hW']; apply Finset.prod_congr rfl; intro i hi
    have : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hfl, Function.update_of_ne this]
  have hhfl : ∀ ω, h (fl ω) = h ω := fun ω => hh ω _
  set S : Bool → ℝ := fun b => ∑ ω : Outcome N, if ω j = b then W' ω * h ω else 0 with hS
  have hST : S true = S false := by
    rw [hS]; dsimp only
    rw [← Equiv.sum_comp (hinv.toPerm fl)]
    apply Finset.sum_congr rfl; intro ω _
    simp only [Function.Involutive.coe_toPerm]
    rw [hW'fl, hhfl]
    have : fl ω j = !ω j := by simp [hfl]
    simp only [this]
    cases ω j <;> simp
  have hSb : ∀ b, S b = S true := by
    intro b; cases b
    · exact hST.symm
    · rfl
  have hL : ∑ ω : Outcome N, wR I ω * (if ω j = b then h ω else 0) = facR I j b * S b := by
    rw [hS]; dsimp only; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _
    rw [hw]; split_ifs with hb
    · rw [hb]; ring
    · ring
  have hR : ∑ ω : Outcome N, wR I ω * h ω = facR I j true * S true + facR I j false * S false := by
    rw [hS]; dsimp only; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω _
    rw [hw]; cases hωj : ω j <;> simp <;> ring
  rw [hL, hR, ← hST, hSb b]
  simp only [facR, if_true]; simp; ring

noncomputable def rcR (I : Instance N m) (t : PolicyTree N m) (ω : Outcome N) : ℝ :=
  ((trace t ω).map fun a => (a.time : ℝ) + (processing I a.job (ω a.job) : ℝ)).sum

def jobs : PolicyTree N m → Finset (Fin N)
  | .done => ∅
  | .start a z p => insert a.job (jobs z ∪ jobs p)

theorem rcR_start (I : Instance N m) (a : Action N m) (z p : PolicyTree N m) (ω : Outcome N) :
    rcR I (.start a z p) ω = (a.time : ℝ) + (processing I a.job (ω a.job) : ℝ) +
      ((if ω a.job = true then rcR I p ω else 0) + (if ω a.job = false then rcR I z ω else 0)) := by
  unfold rcR; simp only [trace, List.map_cons, List.sum_cons]
  cases ω a.job <;> simp

theorem rcR_update (I : Instance N m) (t : PolicyTree N m) (j : Fin N) (hj : j ∉ jobs t)
    (ω : Outcome N) (b : Bool) : rcR I t (Function.update ω j b) = rcR I t ω := by
  induction t with
  | done => simp [rcR, trace]
  | start a z p ihz ihp =>
    simp only [jobs, Finset.mem_insert, Finset.mem_union, not_or] at hj
    rw [rcR_start, rcR_start, ihz hj.2.1, ihp hj.2.2,
      Function.update_of_ne (Ne.symm hj.1)]

theorem realizedCost_eq (I : Instance N m) (t : PolicyTree N m) (ω : Outcome N) :
    realizedCost I t ω = ENNReal.ofReal (rcR I t ω) := by
  unfold realizedCost rcR
  induction trace t ω with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ENNReal.ofReal_add (by positivity)
      (List.sum_nonneg (fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; positivity)),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]

theorem processing_coe (I : Instance N m) (j : Fin N) (b : Bool) :
    (processing I j b : ℝ) = if b = true then sz I j else 0 := by
  unfold processing; cases b <;> simp [sz] <;> rfl

theorem sum_rcR (I : Instance N m) (s : State N m) (t : PolicyTree N m)
    (h : Admissible I s t) :
    jobs t ⊆ s.remaining ∧ ∑ ω : Outcome N, wR I ω * rcR I t ω = rc I t := by
  induction t generalizing s with
  | done => simp [jobs, rcR, trace, rc]
  | start a z p ihz ihp =>
    simp only [Admissible] at h
    obtain ⟨⟨hj, -, -⟩, hz, hp⟩ := h
    obtain ⟨hz1, hz2⟩ := ihz _ hz
    obtain ⟨hp1, hp2⟩ := ihp _ hp
    change jobs z ⊆ s.remaining.erase a.job at hz1
    change jobs p ⊆ s.remaining.erase a.job at hp1
    have hjz : a.job ∉ jobs z := fun h' => by simpa using hz1 h'
    have hjp : a.job ∉ jobs p := fun h' => by simpa using hp1 h'
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [jobs, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact hj
      · exact Finset.mem_of_mem_erase (hz1 hx)
      · exact Finset.mem_of_mem_erase (hp1 hx)
    · have e1 : ∀ ω : Outcome N, wR I ω * rcR I (.start a z p) ω =
          wR I ω * (a.time : ℝ) + wR I ω * (if ω a.job = true then sz I a.job else 0) +
          wR I ω * (if ω a.job = true then rcR I p ω else 0) +
          wR I ω * (if ω a.job = false then rcR I z ω else 0) := by
        intro ω; rw [rcR_start, processing_coe]; ring
      simp only [e1, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_wR,
        sum_split I a.job (fun _ => sz I a.job) (fun _ _ => rfl) true,
        sum_split I a.job (rcR I p) (fun ω b => rcR_update I p a.job hjp ω b) true,
        sum_split I a.job (rcR I z) (fun ω b => rcR_update I z a.job hjz ω b) false,
        hp2, hz2, ← Finset.sum_mul, sum_wR]
      simp only [facR, rc, mu, if_true]
      simp; ring

end B

theorem rc_nonneg (I : Instance N m) (t : PolicyTree N m) : 0 ≤ rc I t := by
  induction t with
  | done => simp [rc]
  | start a z p hz hp =>
    simp only [rc]
    have h1 : (0 : ℝ) ≤ (a.time : ℝ) := a.time.2
    have h2 := B.mu_nonneg I a.job
    have h3 := mul_nonneg (sub_nonneg.2 (B.pr_le_one I a.job)) hz
    have h4 := mul_nonneg (B.pr_nonneg I a.job) hp
    linarith

theorem treeCost_eq_ofReal (I : Instance N m) (s : State N m) (t : PolicyTree N m)
    (h : Admissible I s t) : treeCost I t = ENNReal.ofReal (rc I t) := by
  rw [← (B.sum_rcR I s t h).2]
  unfold treeCost
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun ω => B.wR I ω * B.rcR I t ω)
    (fun ω _ => mul_nonneg (B.wR_nonneg I ω)
    (List.sum_nonneg (fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; positivity)))]
  apply Finset.sum_congr rfl
  intro ω _
  rw [B.realizedCost_eq, ENNReal.ofReal_mul (B.wR_nonneg I ω), ← B.coe_outcomeWeight,
    ENNReal.ofReal_coe_nnreal]

theorem le_optimum (I : Instance N m) (s : State N m) (c : ℝ≥0∞)
    (h : ∀ t, Admissible I s t → c ≤ treeCost I t) : c ≤ optimum I s := by
  unfold optimum
  apply le_iInf
  intro π
  have := π.val.probability
  unfold randomCost
  have hae : ∀ᵐ t ∂π.val.law, Admissible I s t := π.property
  calc c = ∫⁻ _, c ∂π.val.law := by
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    _ ≤ ∫⁻ t, treeCost I t ∂π.val.law :=
        MeasureTheory.lintegral_mono_ae (hae.mono fun t ht => h t ht)

theorem V_empty [NeZero m] (I : Instance N m) (r : Fin m → ℝ) : V I r ∅ = 0 := by
  rw [V_eq]; simp

namespace B

theorem V_le_F [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) (j : Fin N)
    (hj : j ∈ U) : V I r U ≤ rmin r + mu I j + (1 - pr I j) * V I r (U.erase j) +
      pr I j * V I (rsucc r (sz I j)) (U.erase j) := by
  rw [V_eq I r U, dif_pos ⟨j, hj⟩]
  exact Finset.inf'_le _ hj

theorem V_eq_F [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N))
    (hU : U.Nonempty) : ∃ j ∈ U, V I r U = rmin r + mu I j + (1 - pr I j) * V I r (U.erase j) +
      pr I j * V I (rsucc r (sz I j)) (U.erase j) := by
  rw [V_eq I r U, dif_pos hU]
  exact Finset.exists_mem_eq_inf' hU _

theorem rsucc_perm [NeZero m] {r' r : Fin m → ℝ} (h : PermLE r' r) {x' x : ℝ} (hx : x' ≤ x) :
    PermLE (rsucc r' x') (rsucc r x) :=
  PermLE.update_min h (rarg_le r') (rarg_le r) (by
    have := h.rmin_le; linarith)

theorem le_rsucc [NeZero m] (r : Fin m → ℝ) {x : ℝ} (hx : 0 ≤ x) (k : Fin m) :
    r k ≤ rsucc r x k := by
  unfold rsucc
  by_cases hk : k = rarg r
  · subst hk; rw [Function.update_self]; unfold rmin; linarith
  · rw [Function.update_of_ne hk]

theorem rsucc_nonneg [NeZero m] (r : Fin m → ℝ) (hr : ∀ k, 0 ≤ r k) {x : ℝ} (hx : 0 ≤ x)
    (k : Fin m) : 0 ≤ rsucc r x k := le_trans (hr k) (le_rsucc r hx k)

theorem V_mono_aux [NeZero m] (I : Instance N m) :
    ∀ n (U : Finset (Fin N)), U.card = n → ∀ r' r : Fin m → ℝ, PermLE r' r →
      V I r' U ≤ V I r U := by
  intro n
  induction n with
  | zero =>
    intro U hU r' r _
    rw [Finset.card_eq_zero] at hU; subst hU; rw [V_empty, V_empty]
  | succ n ih =>
    intro U hU r' r h
    have hne : U.Nonempty := by rw [← Finset.card_pos]; omega
    rw [V_eq I r U, dif_pos hne]
    apply Finset.le_inf'
    intro j hj
    refine le_trans (V_le_F I r' U j hj) ?_
    have hc : (U.erase j).card = n := by rw [Finset.card_erase_of_mem hj]; omega
    have h1 := ih _ hc r' r h
    have h2 := ih _ hc _ _ (rsucc_perm (x' := sz I j) (x := sz I j) h le_rfl)
    have h3 := h.rmin_le
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (pr_le_one I j))
    have h5 := mul_le_mul_of_nonneg_left h2 (pr_nonneg I j)
    linarith

end B

theorem V_mono [NeZero m] (I : Instance N m) {r' r : Fin m → ℝ} (h : PermLE r' r)
    (U : Finset (Fin N)) : V I r' U ≤ V I r U := B.V_mono_aux I _ U rfl r' r h

theorem V_le_rc [NeZero m] (I : Instance N m) (s : State N m) (t : PolicyTree N m)
    (h : Admissible I s t) : V I (relv s) s.remaining ≤ rc I t := by
  induction t generalizing s with
  | done =>
    simp only [Admissible] at h
    rw [h, V_empty]; simp [rc]
  | start a z p ihz ihp =>
    simp only [Admissible] at h
    obtain ⟨⟨hj, hnow, hfree⟩, hz, hp⟩ := h
    have hz' := ihz _ hz
    have hp' := ihp _ hp
    change V I _ (s.remaining.erase a.job) ≤ rc I z at hz'
    change V I _ (s.remaining.erase a.job) ≤ rc I p at hp'
    have hnowR : (s.now : ℝ) ≤ a.time := by exact_mod_cast hnow
    have hfreeR : (s.free a.machine : ℝ) ≤ a.time := by exact_mod_cast hfree
    set τ : ℝ := (a.time : ℝ) with hτ

    have hmin : rmin (relv s) ≤ τ := le_trans (rmin_le _ a.machine)
      (by simp only [relv]; exact max_le hfreeR hnowR)

    have hZ : PermLE (relv s) (relv (advance I s a false)) := by
      apply PermLE.of_le; intro k
      simp only [relv, advance]
      by_cases hk : k = a.machine
      · simp only [hk, if_true]
        apply le_trans (max_le hfreeR hnowR)
        exact le_max_right _ _
      · simp only [hk, if_false, NNReal.coe_max]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hnowR (le_max_right _ _))

    have hP : PermLE (rsucc (relv s) (sz I a.job)) (relv (advance I s a true)) := by
      set r2 : Fin m → ℝ := fun k => max (relv s k) τ with hr2
      have h1 : PermLE (rsucc (relv s) (sz I a.job))
          (Function.update r2 a.machine (τ + sz I a.job)) := by
        apply PermLE.update_min (PermLE.of_le (fun k => le_max_left _ _)) (B.rarg_le _)
        · intro k; simp only [hr2, relv]
          rw [max_eq_right (max_le hfreeR hnowR)]; exact le_max_right _ _
        · linarith
      refine PermLE.trans h1 (PermLE.of_le ?_)
      intro k
      by_cases hk : k = a.machine
      · subst hk
        simp only [Function.update_self, relv, advance, if_true, NNReal.coe_add,
          B.processing_coe, if_true]
        exact le_max_left _ _
      · rw [Function.update_of_ne hk]
        simp only [hr2, relv, advance, hk, if_false, NNReal.coe_max]
        exact max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hnowR (le_max_right _ _))) (le_max_right _ _)
    have hV := B.V_le_F I (relv s) s.remaining a.job hj
    have e1 := V_mono I hZ (s.remaining.erase a.job)
    have e2 := V_mono I hP (s.remaining.erase a.job)
    have f1 := mul_le_mul_of_nonneg_left (le_trans e1 hz') (sub_nonneg.2 (B.pr_le_one I a.job))
    have f2 := mul_le_mul_of_nonneg_left (le_trans e2 hp') (B.pr_nonneg I a.job)
    simp only [rc]
    linarith

namespace B

theorem V_remove [NeZero m] (I : Instance N m) :
    ∀ n (U : Finset (Fin N)), U.card = n → ∀ r : Fin m → ℝ, (∀ k, 0 ≤ r k) → ∀ j ∈ U,
      V I r (U.erase j) + mu I j ≤ V I r U := by
  intro n
  induction n with
  | zero => intro U hU r _ j hj; rw [Finset.card_eq_zero] at hU; subst hU; simp at hj
  | succ n ih =>
    intro U hU r hr j hj
    obtain ⟨i, hi, hVi⟩ := V_eq_F I r U ⟨j, hj⟩
    rw [hVi]
    have hq0 := pr_nonneg I i
    have hq1 := pr_le_one I i
    have hrmin : 0 ≤ rmin r := hr _
    by_cases hij : i = j
    · subst hij
      have hm := V_mono I (PermLE.of_le (le_rsucc r (sz_pos I i).le)) (U.erase i)
      nlinarith
    · have hjU : j ∈ U.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
      have hc : (U.erase i).card = n := by rw [Finset.card_erase_of_mem hi]; omega
      have h1 := ih _ hc r hr j hjU
      have h2 := ih _ hc _ (rsucc_nonneg r hr (sz_pos I i).le) j hjU
      have hiU : i ∈ U.erase j := Finset.mem_erase.2 ⟨hij, hi⟩
      have h3 := V_le_F I r (U.erase j) i hiU
      rw [Finset.erase_right_comm] at h3
      have f1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq1)
      have f2 := mul_le_mul_of_nonneg_left h2 hq0
      nlinarith

end B

theorem V_add_le [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (hr : ∀ k, 0 ≤ r k)
    {W U : Finset (Fin N)} (hWU : W ⊆ U) : V I r W + Pm I (U \ W) ≤ V I r U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hWe : W = U
    · subst hWe; simp [Pm]
    · obtain ⟨j, hjU, hjW⟩ : ∃ j ∈ U, j ∉ W := by
        by_contra hc; push Not at hc; exact hWe (Finset.Subset.antisymm hWU hc)
      have hsub : W ⊆ U.erase j := fun x hx => Finset.mem_erase.2
        ⟨fun h => hjW (h ▸ hx), hWU hx⟩
      have h1 := ih (U.erase j) (Finset.erase_ssubset hjU) hsub
      have h2 := B.V_remove I _ U rfl r hr j hjU
      have hsplit : Pm I (U \ W) = mu I j + Pm I (U.erase j \ W) := by
        unfold Pm
        have : U \ W = insert j (U.erase j \ W) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hxW⟩; by_cases hxj : x = j
            · left; exact hxj
            · right; exact ⟨⟨hxj, hx⟩, hxW⟩
          · rintro (rfl | ⟨⟨_, hx⟩, hxW⟩)
            · exact ⟨hjU, hjW⟩
            · exact ⟨hx, hxW⟩
        rw [this, Finset.sum_insert (by simp)]
      linarith

theorem V_stretch [NeZero m] (I I' : Instance N m) (c : ℝ) (hc : 1 ≤ c) (U : Finset (Fin N))
    (hq : ∀ j ∈ U, I'.probability j = I.probability j)
    (hs : ∀ j ∈ U, (I'.size j : ℝ) ≤ c * I.size j) (r : Fin m → ℝ) :
    V I' (fun i => c * r i) U ≤ c * V I r U := by
  induction U using Finset.strongInduction generalizing r with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with hU | hU
    · subst hU; rw [V_empty, V_empty]; simp
    obtain ⟨j, hj, hVj⟩ := B.V_eq_F I r U hU
    rw [hVj]
    refine le_trans (B.V_le_F I' _ U j hj) ?_
    have hpr : pr I' j = pr I j := by simp only [pr]; rw [hq j hj]
    have hsz : sz I' j ≤ c * sz I j := by simp only [sz]; exact hs j hj
    have hsub := Finset.erase_ssubset hj
    have hq' : ∀ i ∈ U.erase j, I'.probability i = I.probability i :=
      fun i hi => hq i (Finset.mem_of_mem_erase hi)
    have hs' : ∀ i ∈ U.erase j, (I'.size i : ℝ) ≤ c * I.size i :=
      fun i hi => hs i (Finset.mem_of_mem_erase hi)
    have h1 := ih _ hsub hq' hs' r
    have h2 := ih _ hsub hq' hs' (rsucc r (sz I j))
    have hc0 : 0 ≤ c := by linarith

    have hd : PermLE (rsucc (fun i => c * r i) (sz I' j)) (fun i => c * rsucc r (sz I j) i) := by
      have heq : (fun i => c * rsucc r (sz I j) i) =
          Function.update (fun i => c * r i) (rarg r) (c * (rmin r + sz I j)) := by
        funext i; unfold rsucc
        by_cases hi : i = rarg r
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [heq]
      apply PermLE.update_min (PermLE.refl _) (B.rarg_le _)
      · intro k; exact mul_le_mul_of_nonneg_left (B.rarg_le r k) hc0
      · have : rmin (fun i => c * r i) ≤ c * rmin r := rmin_le _ (rarg r)
        nlinarith
    have h3 := V_mono I' hd (U.erase j)
    have hrm : rmin (fun i => c * r i) ≤ c * rmin r := rmin_le _ (rarg r)
    have hmu : mu I' j ≤ c * mu I j := by
      simp only [mu, hpr]
      have := B.pr_nonneg I j
      nlinarith
    rw [hpr]
    have hq0 := B.pr_nonneg I j
    have hq1 := B.pr_le_one I j
    have f1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq1)
    have f2 := mul_le_mul_of_nonneg_left (le_trans h3 h2) hq0
    nlinarith

end QP
end BernoulliQPTAS.Scheduling

end


