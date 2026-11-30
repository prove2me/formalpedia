-- Prove2me | Definitions.hex_2a.hex_2c.Def_BQP_F
-- name    : BQP_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:07:30.110599+00:00
-- url     : https://prove2.me/theorems/2a2c1894-5304-594c-a467-ee1187f7003f
-- title:
--   Policy read from the table: Theorem 3.1 tree and SEPT
-- statement:
--   The policy $\Pi_A$ of Theorem 3.1 as read from the computed table, and SEPT on one machine.
--
--   1. For $m\ge2$: the controller reading the table (large-job tests at time $0$; list scheduling after a positive large job; small jobs list-scheduled; wait until $D$; then the dynamic-program part) defines an admissible policy tree whose expected total completion time is at most
--   $$P(L)+N\,P\sum_{\ell\in L}q_\ell+\max\bigl(V_{dp}+(|Q|+|M|)D+P(Q),\;P(Q)+P(M)\bigr),$$
--   given that the medium-job subtree costs at most $|M|D+V_{dp}$. The key estimate is that list scheduling on $m\ge2$ machines starts every job no later than the total load minus the maximum load.
--   2. For $m=1$: the policy reading the SEPT table is admissible and its cost is at most the optimal non-idling value $V(0,J)$.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_18.hex_36.Def_BQP_H
import Definitions.hex_15.hex_73.Def_BQP_B
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace F

variable {N m : ℕ}

theorem lp_none (out : Compiled N) (fuel : ℕ) (a : Addr) (F : Fin m → ℚ)
    (h : out.table a = none) : LookupPolicy out fuel a F .done := by
  cases fuel with
  | zero => simp [LookupPolicy]
  | succ f => simp [LookupPolicy, h]

theorem lp_idle (out : Compiled N) (f : ℕ) (a : Addr) (F : Fin m → ℚ) (u : ℚ) (next : Addr)
    (h : out.table a = some (.idleUntil u next)) (t : PolicyTree N m)
    (ht : LookupPolicy out f next (fun i => max (F i) u) t) : LookupPolicy out (f + 1) a F t := by
  simp only [LookupPolicy, h]; exact ht

theorem lp_actual (out : Compiled N) (f : ℕ) (a : Addr) (F : Fin m → ℚ) (j : Fin N) (p : ℚ)
    (z q : Addr) (h : out.table a = some (.actual j p z q)) (i : Fin m)
    (hi : firstMachine (⟨F, ∅⟩ : PhysicalDPState N m) = some i) (tz tp : PolicyTree N m)
    (hz : LookupPolicy out f z F tz)
    (hp : LookupPolicy out f q (Function.update F i (F i + p)) tp) :
    LookupPolicy out (f + 1) a F (.start ⟨j, i, Real.toNNReal (F i : ℝ)⟩ tz tp) := by
  simp only [LookupPolicy, h]
  exact ⟨i, tz, tp, hi, rfl, hz, hp⟩

theorem processing_cast (I : Instance N m) (j : Fin N) (b : Bool) :
    ((processing I j b : ℝ≥0) : ℝ) = if b then (I.size j : ℝ) else 0 := by
  cases b <;> simp [processing]; rfl

theorem adm_start (I : Instance N m) (s : State N m) (j : Fin N) (i : Fin m) (x : ℝ)
    (hx : 0 ≤ x) (hj : j ∈ s.remaining) (hfree : (s.free i : ℝ) ≤ x) (hnow : (s.now : ℝ) ≤ x)
    (tz tp : PolicyTree N m)
    (hz : Admissible I (advance I s ⟨j, i, Real.toNNReal x⟩ false) tz)
    (hp : Admissible I (advance I s ⟨j, i, Real.toNNReal x⟩ true) tp) :
    Admissible I s (.start ⟨j, i, Real.toNNReal x⟩ tz tp) := by
  simp only [Admissible]
  refine ⟨⟨hj, ?_, ?_⟩, hz, hp⟩
  · exact (Real.le_toNNReal_iff_coe_le hx).mpr hnow
  · exact (Real.le_toNNReal_iff_coe_le hx).mpr hfree

theorem adv_remaining (I : Instance N m) (s : State N m) (a : Action N m) (b : Bool) :
    (advance I s a b).remaining = s.remaining.erase a.job := rfl

theorem adv_bound (I : Instance N m) (s : State N m) (j : Fin N) (i : Fin m) (F G : Fin m → ℚ)
    (b : Bool) (hF : ∀ k, 0 ≤ F k) (hmin : ∀ k, F i ≤ F k) (hfree : ∀ k, (s.free k : ℝ) ≤ F k)
    (hG : ∀ k, k ≠ i → F k ≤ G k) (hGi : F i + (if b then I.size j else 0) ≤ G i) :
    (∀ k, ((advance I s ⟨j, i, Real.toNNReal (F i : ℝ)⟩ b).free k : ℝ) ≤ G k) ∧
    (∀ k, ((advance I s ⟨j, i, Real.toNNReal (F i : ℝ)⟩ b).now : ℝ) ≤ G k) := by
  have hFi : (0 : ℝ) ≤ (F i : ℝ) := by exact_mod_cast hF i
  have hpos : (0 : ℚ) ≤ (if b then I.size j else 0) := by
    split_ifs
    · exact (I.size_pos j).le
    · exact le_refl _
  have hGi' : F i ≤ G i := by linarith
  constructor
  · intro k
    simp only [advance]
    by_cases hk : k = i
    · subst hk
      simp only [if_true, NNReal.coe_add, Real.coe_toNNReal _ hFi, processing_cast]
      have : ((F k : ℝ) + (if b then (I.size j : ℝ) else 0)) =
          (((F k + (if b then I.size j else 0)) : ℚ) : ℝ) := by
        split_ifs <;> push_cast <;> ring
      rw [this]; exact_mod_cast hGi
    · simp only [hk, if_false, NNReal.coe_max, Real.coe_toNNReal _ hFi]
      apply max_le
      · exact le_trans (hfree k) (by exact_mod_cast hG k hk)
      · exact le_trans (b := (F k : ℝ)) (by exact_mod_cast hmin k) (by exact_mod_cast hG k hk)
  · intro k
    simp only [advance, Real.coe_toNNReal _ hFi]
    by_cases hk : k = i
    · subst hk; exact_mod_cast hGi'
    · exact le_trans (b := (F k : ℝ)) (by exact_mod_cast hmin k) (by exact_mod_cast hG k hk)

theorem rc_start (I : Instance N m) (j : Fin N) (i : Fin m) (x : ℝ) (hx : 0 ≤ x)
    (tz tp : PolicyTree N m) :
    rc I (.start ⟨j, i, Real.toNNReal x⟩ tz tp) =
      x + mu I j + (1 - pr I j) * rc I tz + pr I j * rc I tp := by
  simp only [rc, Real.coe_toNNReal _ hx]

theorem pr_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ pr I j := by
  simp only [pr]; exact_mod_cast (I.probability_pos j).le
theorem pr_le_one (I : Instance N m) (j : Fin N) : pr I j ≤ 1 := by
  simp only [pr]; exact_mod_cast I.probability_le_one j
theorem sz_pos (I : Instance N m) (j : Fin N) : 0 < sz I j := by
  simp only [sz]; exact_mod_cast I.size_pos j
theorem mu_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ mu I j :=
  mul_nonneg (pr_nonneg I j) (sz_pos I j).le

theorem toFinset_erase_head (j : Fin N) (l : List (Fin N)) (h : (j :: l).Nodup) :
    (j :: l).toFinset.erase j = l.toFinset := by
  rw [List.toFinset_cons, Finset.erase_insert]
  rw [List.mem_toFinset]; exact (List.nodup_cons.mp h).1

noncomputable def μL (I : Instance N m) (l : List (Fin N)) : ℝ := (l.map (mu I)).sum

theorem μL_cons (I : Instance N m) (j : Fin N) (l : List (Fin N)) :
    μL I (j :: l) = mu I j + μL I l := by simp [μL]

theorem μL_append (I : Instance N m) (l₁ l₂ : List (Fin N)) :
    μL I (l₁ ++ l₂) = μL I l₁ + μL I l₂ := by simp [μL]

theorem μL_nonneg (I : Instance N m) (l : List (Fin N)) : 0 ≤ μL I l :=
  List.sum_nonneg (fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact mu_nonneg I j)

theorem μL_eq_Pm (I : Instance N m) (l : List (Fin N)) (h : l.Nodup) :
    μL I l = Pm I l.toFinset := by
  simp only [μL, Pm]; rw [List.sum_toFinset _ h]

theorem μL_le (I : Instance N m) (l : List (Fin N)) (h : l.Nodup) :
    μL I l ≤ Pm I Finset.univ := by
  rw [μL_eq_Pm I l h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => mu_nonneg I j)

theorem sum_update_add (F : Fin m → ℚ) (i : Fin m) (p : ℚ) :
    ∑ q, Function.update F i (F i + p) q = ∑ q, F q + p := by
  have : ∀ q, Function.update F i (F i + p) q = F q + if q = i then p else 0 := by
    intro q; by_cases h : q = i
    · subst h; simp
    · simp [h]
  simp [this, Finset.sum_add_distrib]

theorem update_ge (F : Fin m → ℚ) (i : Fin m) (p : ℚ) (hp : 0 ≤ p) (q : Fin m) :
    F q ≤ Function.update F i (F i + p) q := by
  by_cases h : q = i
  · subst h; simp; exact hp
  · simp [h]

theorem min_le_rest [NeZero m] (hm : 2 ≤ m) (F : Fin m → ℚ) (hF : ∀ q, 0 ≤ F q) (i k₀ : Fin m)
    (hmin : ∀ q, F i ≤ F q) : F i ≤ ∑ q, F q - F k₀ := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin m, k₁ ≠ k₀ := by
    by_cases h : k₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ k₀)]
  calc F i ≤ F k₁ := hmin k₁
    _ ≤ ∑ q ∈ Finset.univ.erase k₀, F q :=
      Finset.single_le_sum (fun q _ => hF q) (Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ _⟩)

theorem listL_nodup (I : Instance N m) (k : ℕ) : (listL I k).Nodup :=
  (listL_perm I k).nodup_iff.mpr (List.nodup_finRange N)

section Red
variable [NeZero m] (I : Instance N m) (k : ℕ) (out : Compiled N)

theorem list_part (hm : 2 ≤ m) (hT : RedTable I k out.table) :
    ∀ n i, i + n = (listL I k).length → ∀ fuel, n ≤ fuel → ∀ (F : Fin m → ℚ),
      (∀ q, 0 ≤ F q) → ∀ k₀ : Fin m,
      ∃ t, LookupPolicy out fuel (.list i) F t ∧
        (∀ s : State N m, s.remaining = ((listL I k).drop i).toFinset →
          (∀ q, (s.free q : ℝ) ≤ F q) → (∀ q, (s.now : ℝ) ≤ F q) → Admissible I s t) ∧
        rc I t ≤ n * (((∑ q, F q - F k₀ : ℚ) : ℝ) + μL I ((listL I k).drop i)) +
          μL I ((listL I k).drop i) := by
  intro n
  induction n with
  | zero =>
    intro i hi fuel _ F _ k₀
    have hi' : i = (listL I k).length := by omega
    refine ⟨.done, ?_, ?_, ?_⟩
    · rw [hi']; exact lp_none out fuel _ F hT.listEnd
    · intro s hs _ _
      simp only [Admissible, hs, hi', List.drop_length, List.toFinset_nil]
    · simp [rc, hi', μL]
  | succ n ih =>
    intro i hi fuel hfuel F hF k₀
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hil : i < (listL I k).length := by omega
    set j := (listL I k)[i] with hj
    have hdrop : (listL I k).drop i = j :: (listL I k).drop (i + 1) :=
      List.drop_eq_getElem_cons hil
    obtain ⟨i0, hi0, hmin⟩ := firstMachine_spec F (∅ : Finset (Fin N))
    set F' := Function.update F i0 (F i0 + I.size j) with hF'
    have hF'0 : ∀ q, 0 ≤ F' q := fun q =>
      le_trans (hF q) (update_ge F i0 _ (I.size_pos j).le q)
    obtain ⟨tz, hz1, hz2, hz3⟩ := ih (i + 1) (by omega) f (by omega) F hF k₀
    obtain ⟨tp, hp1, hp2, hp3⟩ := ih (i + 1) (by omega) f (by omega) F' hF'0 k₀
    have hx : (0 : ℝ) ≤ (F i0 : ℝ) := by exact_mod_cast hF i0
    refine ⟨.start ⟨j, i0, Real.toNNReal (F i0 : ℝ)⟩ tz tp, ?_, ?_, ?_⟩
    · exact lp_actual out f (.list i) F j (I.size j) _ _ (hT.list i hil) i0 hi0 tz tp hz1 hp1
    · intro s hs hfree hnow
      have hnd : (j :: (listL I k).drop (i + 1)).Nodup := by
        rw [← hdrop]; exact (listL_nodup I k).sublist (List.drop_sublist _ _)
      have hjs : j ∈ s.remaining := by rw [hs, hdrop]; simp
      apply adm_start I s j i0 _ hx hjs (hfree i0) (hnow i0)
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 F F false hF hmin hfree (fun q _ => le_refl _)
          (by simp)
        apply hz2 _ _ b1 b2
        rw [adv_remaining, hs, hdrop]; exact toFinset_erase_head j _ hnd
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 F F' true hF hmin hfree
          (fun q hq => by simp [hF', hq]) (by simp [hF'])
        apply hp2 _ _ b1 b2
        rw [adv_remaining, hs, hdrop]; exact toFinset_erase_head j _ hnd
    · rw [rc_start I j i0 _ hx, hdrop, μL_cons]
      set B : ℝ := ((∑ q, F q - F k₀ : ℚ) : ℝ)
      set μ' := μL I ((listL I k).drop (i + 1))
      have hB' : ((∑ q, F' q - F' k₀ : ℚ) : ℝ) ≤ B + sz I j := by
        have h1 : ∑ q, F' q - F' k₀ ≤ ∑ q, F q - F k₀ + I.size j := by
          rw [hF', sum_update_add]
          have := update_ge F i0 (I.size j) (I.size_pos j).le k₀
          linarith
        simp only [B, sz]; exact_mod_cast h1
      have hFi : (F i0 : ℝ) ≤ B := by
        simp only [B]; exact_mod_cast min_le_rest hm F hF i0 k₀ hmin
      have hq0 := pr_nonneg I j
      have hq1 := pr_le_one I j
      have hμ' : 0 ≤ μ' := μL_nonneg I _
      have hμ : 0 ≤ mu I j := mu_nonneg I j
      have hX : rc I tp ≤ n * (B + μ') + μ' + n * sz I j := by
        have : (n : ℝ) * (((∑ q, F' q - F' k₀ : ℚ) : ℝ) + μ') ≤ n * (B + sz I j + μ') := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        linarith
      have e1 : (1 - pr I j) * rc I tz ≤ (1 - pr I j) * (n * (B + μ') + μ') :=
        mul_le_mul_of_nonneg_left hz3 (by linarith)
      have e2 : pr I j * rc I tp ≤ pr I j * (n * (B + μ') + μ' + n * sz I j) :=
        mul_le_mul_of_nonneg_left hX hq0
      have e3 : pr I j * (n * sz I j) = n * mu I j := by simp only [mu]; ring
      push_cast
      nlinarith

omit [NeZero m] in
theorem small_nodup : ((smallL I k) ++ (mediumL I k)).Nodup := by
  have h := listL_nodup I k
  simp only [listL, List.append_assoc] at h
  exact (List.nodup_append.mp h).2.1

theorem small_part (hT : RedTable I k out.table) (Vdp : ℝ)
    (hdp : ∀ fuel, (mediumL I k).length ≤ fuel → ∃ t,
      LookupPolicy out fuel (dpRoot I k) (fun _ => DQ I k) t ∧
      (∀ s : State N m, s.remaining = (mediumL I k).toFinset → (∀ i, (s.free i : ℝ) ≤ DQ I k) →
        (s.now : ℝ) ≤ DQ I k → Admissible I s t) ∧
      rc I t ≤ (mediumL I k).length * (DQ I k : ℝ) + Vdp) :
    ∀ n i, i + n = (smallL I k).length → ∀ fuel, n + 1 + (mediumL I k).length ≤ fuel →
      ∀ (F : Fin m → ℚ), (∀ q, 0 ≤ F q) →
      (∀ q, F q + (((smallL I k).drop i).map I.size).sum ≤ DQ I k) →
      ∃ t, LookupPolicy out fuel (if i = (smallL I k).length then .wait else .small i) F t ∧
        (∀ s : State N m, s.remaining = (((smallL I k).drop i) ++ mediumL I k).toFinset →
          (∀ q, (s.free q : ℝ) ≤ F q) → (∀ q, (s.now : ℝ) ≤ F q) → Admissible I s t) ∧
        rc I t ≤ n * (DQ I k : ℝ) + μL I ((smallL I k).drop i) +
          (mediumL I k).length * (DQ I k : ℝ) + Vdp := by
  intro n
  induction n with
  | zero =>
    intro i hi fuel hfuel F hF hD
    have hi' : i = (smallL I k).length := by omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨t, h1, h2, h3⟩ := hdp f (by omega)
    have hFD : ∀ q, F q ≤ DQ I k := fun q => by
      have := hD q; rw [hi', List.drop_length] at this; simpa using this
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [if_pos hi']
      apply lp_idle out f .wait F (DQ I k) (dpRoot I k) hT.wait t
      have : (fun q => max (F q) (DQ I k)) = fun _ => DQ I k :=
        funext fun q => max_eq_right (hFD q)
      rw [this]; exact h1
    · intro s hs hfree hnow
      apply h2 s (by rw [hs, hi', List.drop_length, List.nil_append])
      · intro q; exact le_trans (hfree q) (by exact_mod_cast hFD q)
      · exact le_trans (hnow 0) (by exact_mod_cast hFD 0)
    · rw [hi', List.drop_length]; simp only [μL, List.map_nil, List.sum_nil]; push_cast; linarith
  | succ n ih =>
    intro i hi fuel hfuel F hF hD
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hil : i < (smallL I k).length := by omega
    set j := (smallL I k)[i] with hj
    have hdrop : (smallL I k).drop i = j :: (smallL I k).drop (i + 1) :=
      List.drop_eq_getElem_cons hil
    obtain ⟨i0, hi0, hmin⟩ := firstMachine_spec F (∅ : Finset (Fin N))
    set F' := Function.update F i0 (F i0 + I.size j) with hF'
    have hF'0 : ∀ q, 0 ≤ F' q := fun q =>
      le_trans (hF q) (update_ge F i0 _ (I.size_pos j).le q)
    have hsum : (((smallL I k).drop i).map I.size).sum =
        I.size j + (((smallL I k).drop (i + 1)).map I.size).sum := by rw [hdrop]; simp
    have hrest0 : 0 ≤ (((smallL I k).drop (i + 1)).map I.size).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hx; exact (I.size_pos j').le)
    have hDz : ∀ q, F q + (((smallL I k).drop (i + 1)).map I.size).sum ≤ DQ I k := fun q => by
      have := hD q; have := (I.size_pos j).le; linarith
    have hDp : ∀ q, F' q + (((smallL I k).drop (i + 1)).map I.size).sum ≤ DQ I k := fun q => by
      by_cases hq : q = i0
      · subst hq; simp only [hF', Function.update_self]; have := hD q; linarith
      · simp only [hF', Function.update_of_ne hq]; exact hDz q
    obtain ⟨tz, hz1, hz2, hz3⟩ := ih (i + 1) (by omega) f (by omega) F hF hDz
    obtain ⟨tp, hp1, hp2, hp3⟩ := ih (i + 1) (by omega) f (by omega) F' hF'0 hDp
    have hx : (0 : ℝ) ≤ (F i0 : ℝ) := by exact_mod_cast hF i0
    have hFD : (F i0 : ℝ) ≤ DQ I k := by
      have := hDz i0; exact_mod_cast (by linarith : F i0 ≤ DQ I k)
    refine ⟨.start ⟨j, i0, Real.toNNReal (F i0 : ℝ)⟩ tz tp, ?_, ?_, ?_⟩
    · rw [if_neg (by omega)]
      exact lp_actual out f (.small i) F j (I.size j) _ _ (hT.small i hil) i0 hi0 tz tp hz1 hp1
    · intro s hs hfree hnow
      have hnd : (j :: ((smallL I k).drop (i + 1) ++ mediumL I k)).Nodup := by
        rw [← List.cons_append, ← hdrop]
        exact (small_nodup I k).sublist ((List.drop_sublist _ _).append (List.Sublist.refl _))
      have hjs : j ∈ s.remaining := by rw [hs, hdrop]; simp
      apply adm_start I s j i0 _ hx hjs (hfree i0) (hnow i0)
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 F F false hF hmin hfree (fun q _ => le_refl _)
          (by simp)
        apply hz2 _ _ b1 b2
        rw [adv_remaining, hs, hdrop, List.cons_append]; exact toFinset_erase_head j _ hnd
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 F F' true hF hmin hfree
          (fun q hq => by simp [hF', hq]) (by simp [hF'])
        apply hp2 _ _ b1 b2
        rw [adv_remaining, hs, hdrop, List.cons_append]; exact toFinset_erase_head j _ hnd
    · rw [rc_start I j i0 _ hx, hdrop, μL_cons]
      have hq0 := pr_nonneg I j
      have hq1 := pr_le_one I j
      have e1 := mul_le_mul_of_nonneg_left hz3 (by linarith : 0 ≤ 1 - pr I j)
      have e2 := mul_le_mul_of_nonneg_left hp3 hq0
      push_cast
      nlinarith

omit [NeZero m] in
theorem listL_drop_large (i : ℕ) (hi : i ≤ (largeL I k).length) :
    (listL I k).drop i = (largeL I k).drop i ++ (smallL I k ++ mediumL I k) := by
  simp only [listL, List.append_assoc]
  exact List.drop_append_of_le_length hi

theorem test_part (hm : 2 ≤ m) (hN : 1 ≤ N) (hk : 1 ≤ k) (hT : RedTable I k out.table)
    (Vdp : ℝ)
    (hdp : ∀ fuel, (mediumL I k).length ≤ fuel → ∃ t,
      LookupPolicy out fuel (dpRoot I k) (fun _ => DQ I k) t ∧
      (∀ s : State N m, s.remaining = (mediumL I k).toFinset → (∀ i, (s.free i : ℝ) ≤ DQ I k) →
        (s.now : ℝ) ≤ DQ I k → Admissible I s t) ∧
      rc I t ≤ (mediumL I k).length * (DQ I k : ℝ) + Vdp) :
    ∀ n i, i + n = (largeL I k).length → ∀ fuel, N + 1 - i ≤ fuel →
      ∃ t, LookupPolicy out fuel
          (if i = (largeL I k).length then afterLarge I k else .test i) (fun _ : Fin m => (0 : ℚ)) t ∧
        (∀ s : State N m, s.remaining = ((listL I k).drop i).toFinset →
          (∀ q, (s.free q : ℝ) ≤ 0) → (∀ _q : Fin m, (s.now : ℝ) ≤ 0) → Admissible I s t) ∧
        rc I t ≤ μL I ((largeL I k).drop i) +
          N * Pm I Finset.univ * (((largeL I k).drop i).map (pr I)).sum +
          max (Vdp + (((smallL I k).length + (mediumL I k).length : ℕ) : ℝ) * (DQ I k : ℝ) +
                μL I (smallL I k))
              (μL I (smallL I k) + μL I (mediumL I k)) := by
  have hlen := listL_length I k
  simp only [listL, List.length_append] at hlen
  set Mx := max (Vdp + (((smallL I k).length + (mediumL I k).length : ℕ) : ℝ) * (DQ I k : ℝ) +
                μL I (smallL I k)) (μL I (smallL I k) + μL I (mediumL I k)) with hMx
  have hPnn : 0 ≤ Pm I Finset.univ := Finset.sum_nonneg (fun j _ => mu_nonneg I j)
  intro n
  induction n with
  | zero =>
    intro i hi fuel hfuel
    have hi' : i = (largeL I k).length := by omega

    have hsig := sigmaQ_pos I k hN hk
    have hsmall : ((smallL I k).map I.size).sum ≤ DQ I k := by
      rw [DQ_eq I k hN]
      calc ((smallL I k).map I.size).sum ≤ ((smallL I k).map fun _ => sigmaQ I k).sum := by
            apply List.sum_le_sum; intro j hj
            exact ((mem_smallL I k j).mp hj).2.le
        _ = (smallL I k).length * sigmaQ I k := by simp
        _ ≤ N * sigmaQ I k := by
            apply mul_le_mul_of_nonneg_right _ hsig.le; exact_mod_cast (by omega)
    obtain ⟨t, h1, h2, h3⟩ := small_part I k out hT Vdp hdp (smallL I k).length 0 (by omega)
      fuel (by omega) (fun _ => 0) (fun _ => le_refl _) (fun q => by simpa using hsmall)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [if_pos hi']
      have : afterLarge I k = if 0 = (smallL I k).length then .wait else .small 0 := by
        simp only [afterLarge]
        by_cases h0 : (smallL I k) = []
        · simp [h0]
        · have : 0 ≠ (smallL I k).length := by
            intro h; exact h0 (List.length_eq_zero_iff.mp h.symm)
          simp [h0, this]
      rw [this]; exact h1
    · intro s hs hfree hnow
      apply h2 s _ (fun q => by simpa using hfree q) (fun q => by simpa using hnow q)
      rw [hs, hi', listL_drop_large I k _ (le_refl _), List.drop_length, List.nil_append,
        List.drop_zero]
    · rw [hi', List.drop_length]
      have hMx2 : Vdp + (((smallL I k).length + (mediumL I k).length : ℕ) : ℝ) *
          (DQ I k : ℝ) + μL I (smallL I k) ≤ Mx := le_max_left _ _
      simp only [μL, List.map_nil, List.sum_nil, List.drop_zero] at h3 hMx2 ⊢
      push_cast at hMx2 h3 ⊢
      linarith
  | succ n ih =>
    intro i hi fuel hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hil : i < (largeL I k).length := by omega
    set j := (largeL I k)[i] with hj
    have hdrop : (largeL I k).drop i = j :: (largeL I k).drop (i + 1) :=
      List.drop_eq_getElem_cons hil
    obtain ⟨i0, hi0, hmin⟩ := firstMachine_spec (fun _ : Fin m => (0 : ℚ)) (∅ : Finset (Fin N))
    set F' := Function.update (fun _ : Fin m => (0 : ℚ)) i0
      ((fun _ : Fin m => (0 : ℚ)) i0 + I.size j) with hF'
    have hF'0 : ∀ q, 0 ≤ F' q := fun q =>
      le_trans (le_refl 0) (update_ge (fun _ : Fin m => (0 : ℚ)) i0 _ (I.size_pos j).le q)
    obtain ⟨tz, hz1, hz2, hz3⟩ := ih (i + 1) (by omega) f (by omega)
    have hlist := listL_length I k
    obtain ⟨tp, hp1, hp2, hp3⟩ := list_part I k out hm hT ((listL I k).length - (i + 1)) (i + 1)
      (by omega) f (by omega) F' hF'0 i0
    have hx : (0 : ℝ) ≤ (((fun _ : Fin m => (0 : ℚ)) i0 : ℚ) : ℝ) := by simp
    refine ⟨.start ⟨j, i0, Real.toNNReal (((fun _ : Fin m => (0 : ℚ)) i0 : ℚ) : ℝ)⟩ tz tp,
      ?_, ?_, ?_⟩
    · rw [if_neg (by omega)]
      exact lp_actual out f (.test i) _ j (I.size j) _ _ (hT.test i hil) i0 hi0 tz tp hz1 hp1
    · intro s hs hfree hnow
      have hdropL : (listL I k).drop i = j :: (listL I k).drop (i + 1) := by
        rw [listL_drop_large I k i hil.le, listL_drop_large I k (i + 1) hil, hdrop,
          List.cons_append]
      have hnd : (j :: (listL I k).drop (i + 1)).Nodup := by
        rw [← hdropL]; exact (listL_nodup I k).sublist (List.drop_sublist _ _)
      have hjs : j ∈ s.remaining := by rw [hs, hdropL]; simp
      apply adm_start I s j i0 _ hx hjs (by simpa using hfree i0) (by simpa using hnow i0)
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 (fun _ => 0) (fun _ => 0) false
          (fun _ => le_refl _) (fun _ => le_refl _) (fun q => by simpa using hfree q)
          (fun q _ => le_refl _) (by simp)
        apply hz2 _ _ (fun q => by simpa using b1 q) (fun q => by simpa using b2 q)
        rw [adv_remaining, hs, hdropL]; exact toFinset_erase_head j _ hnd
      · obtain ⟨b1, b2⟩ := adv_bound I s j i0 (fun _ => 0) F' true
          (fun _ => le_refl _) (fun _ => le_refl _) (fun q => by simpa using hfree q)
          (fun q hq => by simp [hF', hq]) (by simp [hF'])
        apply hp2 _ _ b1 b2
        rw [adv_remaining, hs, hdropL]; exact toFinset_erase_head j _ hnd
    · rw [rc_start I j i0 _ hx, hdrop, μL_cons]
      have hB : ((∑ q, F' q - F' i0 : ℚ) : ℝ) = 0 := by
        rw [hF', sum_update_add]; simp
      rw [hB, zero_add] at hp3
      set l := (listL I k).drop (i + 1)
      have hlnd : l.Nodup := (listL_nodup I k).sublist (List.drop_sublist _ _)
      have hμl : μL I l ≤ Pm I Finset.univ := μL_le I l hlnd
      have hll : ((listL I k).length - (i + 1) : ℕ) ≤ N := by omega
      have hμsplit : μL I l = μL I ((largeL I k).drop (i + 1)) + μL I (smallL I k) +
          μL I (mediumL I k) := by
        simp only [l]; rw [listL_drop_large I k (i + 1) hil, μL_append, μL_append]; ring
      have hNP : (((listL I k).length - (i + 1) : ℕ) : ℝ) * μL I l ≤ N * Pm I Finset.univ := by
        apply mul_le_mul (by exact_mod_cast hll) hμl (μL_nonneg I l) (by positivity)
      have hMx2 : μL I (smallL I k) + μL I (mediumL I k) ≤ Mx := le_max_right _ _
      have hS0 : 0 ≤ (((largeL I k).drop (i + 1)).map (pr I)).sum :=
        List.sum_nonneg (fun x hx => by
          obtain ⟨j', _, rfl⟩ := List.mem_map.mp hx; exact pr_nonneg I j')
      have hq0 := pr_nonneg I j
      have hq1 := pr_le_one I j
      have e1 := mul_le_mul_of_nonneg_left hz3 (by linarith : 0 ≤ 1 - pr I j)
      have e2 := mul_le_mul_of_nonneg_left hp3 hq0
      have hNPS : 0 ≤ (N : ℝ) * Pm I Finset.univ * (((largeL I k).drop (i + 1)).map (pr I)).sum :=
        by positivity
      simp only [List.map_cons, List.sum_cons]
      simp only [Rat.cast_zero, zero_add]
      nlinarith

end Red

end F

variable {N m : ℕ}

theorem reduction_tree [NeZero m] (hm : 2 ≤ m) (I : Instance N m) (k : ℕ) (hN : 1 ≤ N)
    (hk : 1 ≤ k) (out : Compiled N) (hroot : out.root = rootR I k) (hT : RedTable I k out.table)
    (Vdp : ℝ)
    (hdp : ∀ fuel, (mediumL I k).length ≤ fuel → ∃ t,
      LookupPolicy out fuel (dpRoot I k) (fun _ => DQ I k) t ∧
      (∀ s : State N m, s.remaining = (mediumL I k).toFinset → (∀ i, (s.free i : ℝ) ≤ DQ I k) →
        (s.now : ℝ) ≤ DQ I k → Admissible I s t) ∧
      rc I t ≤ (mediumL I k).length * (DQ I k : ℝ) + Vdp) :
    ∃ t, LookupPolicy out (N + 1) out.root (fun _ => 0) t ∧
      Admissible I (initialState Finset.univ) t ∧
      rc I t ≤ Pm I (largeL I k).toFinset +
        N * Pm I Finset.univ * ∑ j ∈ (largeL I k).toFinset, pr I j +
        max (Vdp + (((smallL I k).length + (mediumL I k).length : ℕ) : ℝ) * (DQ I k : ℝ) +
              Pm I (smallL I k).toFinset)
            (Pm I (smallL I k).toFinset + Pm I (mediumL I k).toFinset) := by
  obtain ⟨t, h1, h2, h3⟩ := F.test_part I k out hm hN hk hT Vdp hdp (largeL I k).length 0
    (by omega) (N + 1) (by omega)
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [hroot]
    have : rootR I k = if 0 = (largeL I k).length then afterLarge I k else .test 0 := by
      simp only [rootR]
      by_cases h0 : (largeL I k) = []
      · simp [h0]
      · have : 0 ≠ (largeL I k).length := by
          intro h; exact h0 (List.length_eq_zero_iff.mp h.symm)
        simp [h0, this]
    rw [this]; exact h1
  · apply h2 _ _ (fun q => by simp [initialState]) (fun q => by simp [initialState])
    simp only [initialState, List.drop_zero]
    ext j; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
    exact (listL_perm I k).mem_iff.mpr (List.mem_finRange j)
  · have hnd := F.listL_nodup I k
    simp only [listL, List.append_assoc] at hnd
    have hL : (largeL I k).Nodup := (List.nodup_append.mp hnd).1
    have hQM := (List.nodup_append.mp hnd).2.1
    have hQ : (smallL I k).Nodup := (List.nodup_append.mp hQM).1
    have hM : (mediumL I k).Nodup := (List.nodup_append.mp hQM).2.1
    rw [List.drop_zero] at h3
    rw [← F.μL_eq_Pm I _ hL, ← F.μL_eq_Pm I _ hQ, ← F.μL_eq_Pm I _ hM,
      List.sum_toFinset _ hL]
    exact h3

namespace F

section Sept
variable (I : Instance N 1)

noncomputable def septTree : List (Fin N) → ℚ → PolicyTree N 1
  | [], _ => .done
  | j :: l, f => .start ⟨j, 0, Real.toNNReal (f : ℝ)⟩ (septTree l f) (septTree l (f + I.size j))

theorem fin1_eq (i : Fin 1) : i = 0 := Subsingleton.elim _ _

theorem rmin_const1 (a : ℝ) : rmin (fun _ : Fin 1 => a) = a := rfl

theorem rsucc_const1 (a x : ℝ) : rsucc (fun _ : Fin 1 => a) x = fun _ => a + x := by
  funext i
  simp only [rsucc, rmin_const1]
  rw [fin1_eq i, fin1_eq (rarg _)]; simp

theorem sept_lp (out : Compiled N) (order : List (Fin N))
    (hlist : ∀ i (h : i < order.length), out.table (.list i) =
      some (.actual order[i] (I.size order[i]) (.list (i + 1)) (.list (i + 1))))
    (hend : out.table (.list order.length) = none) :
    ∀ n i, i + n = order.length → ∀ fuel, n ≤ fuel → ∀ F : Fin 1 → ℚ,
      LookupPolicy out fuel (.list i) F (septTree I (order.drop i) (F 0)) := by
  intro n
  induction n with
  | zero =>
    intro i hi fuel _ F
    have hi' : i = order.length := by omega
    rw [hi', List.drop_length]; exact lp_none out fuel _ F hend
  | succ n ih =>
    intro i hi fuel hfuel F
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hil : i < order.length := by omega
    rw [List.drop_eq_getElem_cons hil]
    obtain ⟨i0, hi0, _⟩ := firstMachine_spec F (∅ : Finset (Fin N))
    have h0 : i0 = 0 := fin1_eq i0
    subst h0
    have := lp_actual out f (.list i) F order[i] (I.size order[i]) _ _ (hlist i hil) 0 hi0
      _ _ (ih (i + 1) (by omega) f (by omega) F)
      (ih (i + 1) (by omega) f (by omega) (Function.update F 0 (F 0 + I.size order[i])))
    simpa [septTree] using this

theorem sept_adm : ∀ (l : List (Fin N)) (f : ℚ), 0 ≤ f → l.Nodup → ∀ s : State N 1,
    s.remaining = l.toFinset → (s.free 0 : ℝ) ≤ f → (s.now : ℝ) ≤ f →
    Admissible I s (septTree I l f) := by
  intro l
  induction l with
  | nil => intro f _ _ s hs _ _; simp [septTree, Admissible, hs]
  | cons j l ih =>
    intro f hf hnd s hs hfree hnow
    have hx : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have hfree' : ∀ q : Fin 1, (s.free q : ℝ) ≤ ((fun _ : Fin 1 => f) q : ℚ) := by
      intro q; rw [fin1_eq q]; exact hfree
    apply adm_start I s j 0 _ hx (by rw [hs]; simp) hfree hnow
    · obtain ⟨b1, b2⟩ := adv_bound I s j 0 (fun _ => f) (fun _ => f) false (fun _ => hf)
        (fun _ => le_refl _) hfree' (fun q _ => le_refl _) (by simp)
      apply ih f hf (List.nodup_cons.mp hnd).2 _ _ (b1 0) (b2 0)
      rw [adv_remaining, hs]; exact toFinset_erase_head j l hnd
    · have hfp : 0 ≤ f + I.size j := by linarith [I.size_pos j]
      obtain ⟨b1, b2⟩ := adv_bound I s j 0 (fun _ => f) (fun _ => f + I.size j) true
        (fun _ => hf) (fun _ => le_refl _) hfree' (fun q hq => absurd (fin1_eq q) hq) (by simp)
      apply ih (f + I.size j) hfp (List.nodup_cons.mp hnd).2 _ _ (b1 0) (b2 0)
      rw [adv_remaining, hs]; exact toFinset_erase_head j l hnd

theorem sept_rc_cons (j : Fin N) (l : List (Fin N)) (f : ℚ) (hf : 0 ≤ f) :
    rc I (septTree I (j :: l) f) = f + mu I j + (1 - pr I j) * rc I (septTree I l f) +
      pr I j * rc I (septTree I l (f + I.size j)) := by
  simp only [septTree]; rw [rc_start I j 0 _ (by exact_mod_cast hf)]

theorem sept_rc_shift : ∀ (l : List (Fin N)) (f x : ℚ), 0 ≤ f → 0 ≤ x →
    rc I (septTree I l (f + x)) = rc I (septTree I l f) + l.length * x := by
  intro l
  induction l with
  | nil => intro f x _ _; simp [septTree, rc]
  | cons j l ih =>
    intro f x hf hx
    have hfp : 0 ≤ f + I.size j := by linarith [I.size_pos j]
    rw [sept_rc_cons I j l (f + x) (by linarith), sept_rc_cons I j l f hf, ih f x hf hx,
      show f + x + I.size j = (f + I.size j) + x by ring, ih (f + I.size j) x hfp hx]
    simp only [List.length_cons]; push_cast; ring

theorem sept_rc_step (j : Fin N) (l : List (Fin N)) (f : ℚ) (hf : 0 ≤ f) :
    rc I (septTree I (j :: l) f) = f + (l.length + 1) * mu I j + rc I (septTree I l f) := by
  rw [sept_rc_cons I j l f hf, sept_rc_shift I l f (I.size j) hf (I.size_pos j).le]
  simp only [mu, sz]; ring

theorem V_le_sept (l : List (Fin N)) (f : ℚ) (hf : 0 ≤ f) (hnd : l.Nodup) :
    V I (fun _ => (f : ℝ)) l.toFinset ≤ rc I (septTree I l f) := by
  have hx : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have := V_le_rc I ⟨l.toFinset, Real.toNNReal f, fun _ => Real.toNNReal f⟩ (septTree I l f)
    (sept_adm I l f hf hnd _ rfl (by simp [hx]) (by simp [hx]))
  have hr : relv (⟨l.toFinset, Real.toNNReal f, fun _ => Real.toNNReal f⟩ : State N 1) =
      fun _ => (f : ℝ) := by funext i; simp [relv, hx]
  rwa [hr] at this

theorem V_shift : ∀ (n : ℕ) (U : Finset (Fin N)), U.card = n → ∀ (a x : ℝ),
    V I (fun _ => a) U + U.card * x ≤ V I (fun _ => a + x) U := by
  intro n
  induction n with
  | zero =>
    intro U hU a x
    rw [Finset.card_eq_zero.mp hU]; simp [V_empty]
  | succ n ih =>
    intro U hU a x
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    rw [V_eq I (fun _ => a + x) U, dif_pos hne]
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne (fun j =>
      rmin (fun _ : Fin 1 => a + x) + mu I j +
        (1 - pr I j) * V I (fun _ => a + x) (U.erase j) +
        pr I j * V I (rsucc (fun _ : Fin 1 => a + x) (sz I j)) (U.erase j))
    rw [hjeq]
    have hcard : (U.erase j).card = n := by rw [Finset.card_erase_of_mem hj]; omega
    have h1 := ih (U.erase j) hcard a x
    have h2 := ih (U.erase j) hcard (a + sz I j) x
    rw [rsucc_const1, rmin_const1, show a + x + sz I j = a + sz I j + x by ring]
    have hle : V I (fun _ => a) U ≤ rmin (fun _ : Fin 1 => a) + mu I j +
        (1 - pr I j) * V I (fun _ => a) (U.erase j) +
        pr I j * V I (rsucc (fun _ : Fin 1 => a) (sz I j)) (U.erase j) := by
      rw [V_eq I (fun _ => a) U, dif_pos hne]
      exact Finset.inf'_le _ hj
    rw [rsucc_const1, rmin_const1] at hle
    rw [hcard] at h1 h2
    have hq0 := pr_nonneg I j
    have hq1 := pr_le_one I j
    have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - pr I j)
    have e2 := mul_le_mul_of_nonneg_left h2 hq0
    rw [hU]; push_cast
    nlinarith

theorem sept_opt : ∀ (n : ℕ) (l : List (Fin N)), l.length = n → ∀ f : ℚ, 0 ≤ f → l.Nodup →
    l.Pairwise (fun i j => mu I i ≤ mu I j) →
    rc I (septTree I l f) ≤ V I (fun _ => (f : ℝ)) l.toFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl f hf hnd hsort
  cases l with
  | nil => simp [septTree, rc, V_empty]
  | cons j l' =>
    have hx : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have hnd' : l'.Nodup := (List.nodup_cons.mp hnd).2
    have hjl : j ∉ l' := (List.nodup_cons.mp hnd).1
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hne : (j :: l').toFinset.Nonempty := ⟨j, by simp⟩
    rw [V_eq I _ _, dif_pos hne]
    apply Finset.le_inf'
    intro i hi
    rw [rmin_const1, rsucc_const1, sept_rc_step I j l' f hf]

    have hcardU : ((j :: l').toFinset.erase i).card = l'.length := by
      rw [Finset.card_erase_of_mem hi, List.toFinset_card_of_nodup hnd]; simp
    have hsh := V_shift I _ ((j :: l').toFinset.erase i) rfl (f : ℝ) (sz I i)
    rw [hcardU] at hsh
    have hq0 := pr_nonneg I i
    have hq1 := pr_le_one I i
    have hbr : (f : ℝ) + mu I i + (1 - pr I i) * V I (fun _ => (f : ℝ)) ((j :: l').toFinset.erase i) +
        pr I i * V I (fun _ => (f : ℝ) + sz I i) ((j :: l').toFinset.erase i) ≥
        (f : ℝ) + (l'.length + 1) * mu I i + V I (fun _ => (f : ℝ)) ((j :: l').toFinset.erase i) := by
      have e2 := mul_le_mul_of_nonneg_left hsh hq0
      have e3 : pr I i * (l'.length * sz I i) = l'.length * mu I i := by simp only [mu]; ring
      nlinarith
    refine le_trans ?_ hbr
    by_cases hij : i = j
    · subst hij
      rw [toFinset_erase_head i l' hnd]
      have := ih l'.length (by rw [← hl]; simp) l' rfl f hf hnd' hsort'
      linarith
    · have hil' : i ∈ l' := by
        have := List.mem_toFinset.mp hi; simp only [List.mem_cons] at this
        exact this.resolve_left hij
      have hμ : mu I j ≤ mu I i := (List.pairwise_cons.mp hsort).1 i hil'

      have hE : (j :: l').toFinset.erase i = (j :: l'.erase i).toFinset := by
        ext x
        simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hxi, hx | hx⟩
          · exact Or.inl hx
          · exact Or.inr ((List.mem_erase_of_ne hxi).mpr hx)
        · rintro (hx | hx)
          · subst hx; exact ⟨fun h => hij h.symm, Or.inl rfl⟩
          · exact ⟨fun h => by subst h; exact (hnd'.mem_erase_iff.mp hx).1 rfl,
              Or.inr (List.mem_of_mem_erase hx)⟩
      have hnde : (l'.erase i).Nodup := hnd'.erase i
      have hnd2 : (j :: l'.erase i).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hjl (List.mem_of_mem_erase h), hnde⟩
      have hsort2 : (j :: l'.erase i).Pairwise (fun i j => mu I i ≤ mu I j) :=
        hsort.sublist (List.Sublist.cons_cons _ (List.erase_sublist))
      have hlen : (l'.erase i).length = l'.length - 1 := List.length_erase_of_mem hil'
      have hl'pos : 1 ≤ l'.length := List.length_pos_of_mem hil'
      have hIH := ih (j :: l'.erase i).length (by rw [← hl]; simp; omega) (j :: l'.erase i) rfl
        f hf hnd2 hsort2
      rw [← hE, sept_rc_step I j _ f hf] at hIH

      have hIH' := ih l'.length (by rw [← hl]; simp) l' rfl f hf hnd' hsort'
      have hne' : l'.toFinset.Nonempty := ⟨i, List.mem_toFinset.mpr hil'⟩
      have hVl' : V I (fun _ => (f : ℝ)) l'.toFinset ≤ (f : ℝ) + mu I i +
          (1 - pr I i) * V I (fun _ => (f : ℝ)) (l'.toFinset.erase i) +
          pr I i * V I (fun _ => (f : ℝ) + sz I i) (l'.toFinset.erase i) := by
        rw [V_eq I _ _, dif_pos hne']
        have := Finset.inf'_le (fun j =>
          rmin (fun _ : Fin 1 => (f : ℝ)) + mu I j +
            (1 - pr I j) * V I (fun _ => (f : ℝ)) (l'.toFinset.erase j) +
            pr I j * V I (rsucc (fun _ : Fin 1 => (f : ℝ)) (sz I j)) (l'.toFinset.erase j))
          (List.mem_toFinset.mpr hil')
        simpa only [rmin_const1, rsucc_const1] using this
      have hE' : l'.toFinset.erase i = (l'.erase i).toFinset := by
        ext x; simp [hnd'.mem_erase_iff]
      rw [hE'] at hVl'
      have hfi : 0 ≤ f + I.size i := by linarith [I.size_pos i]
      have hv1 := V_le_sept I (l'.erase i) f hf hnde
      have hv2 := V_le_sept I (l'.erase i) (f + I.size i) hfi hnde
      have hcast : ((f + I.size i : ℚ) : ℝ) = (f : ℝ) + sz I i := by simp [sz]
      rw [hcast] at hv2
      rw [sept_rc_shift I _ f (I.size i) hf (I.size_pos i).le] at hv2
      have e1 := mul_le_mul_of_nonneg_left hv1 (by linarith : 0 ≤ 1 - pr I i)
      have e2 := mul_le_mul_of_nonneg_left hv2 hq0
      have e3 : pr I i * (((l'.erase i).length : ℝ) * (I.size i : ℝ)) =
          ((l'.erase i).length : ℝ) * mu I i := by simp only [mu, sz]; ring
      rw [hlen] at e3
      have hcastn : (((l'.length - 1 : ℕ)) : ℝ) = (l'.length : ℝ) - 1 := by
        rw [Nat.cast_sub hl'pos]; simp
      rw [hcastn] at e3
      rw [hlen, hcastn] at hIH e2
      nlinarith

end Sept

end F

theorem sept_tree (I : Instance N 1) (out : Compiled N) (hroot : out.root = .list 0)
    (hlist : ∀ i (h : i < (septOrder I).length), out.table (.list i) =
      some (.actual (septOrder I)[i] (I.size (septOrder I)[i]) (.list (i + 1)) (.list (i + 1))))
    (hend : out.table (.list (septOrder I).length) = none) :
    ∃ t, LookupPolicy out (N + 1) out.root (fun _ => 0) t ∧
      Admissible I (initialState Finset.univ) t ∧ rc I t ≤ V I (fun _ => 0) Finset.univ := by
  have hperm := septOrder_perm I
  have hlen : (septOrder I).length = N := by rw [hperm.length_eq]; simp
  have hnd : (septOrder I).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange N)
  have huniv : (septOrder I).toFinset = Finset.univ := by
    ext j; simp only [Finset.mem_univ, List.mem_toFinset, iff_true]
    exact hperm.mem_iff.mpr (List.mem_finRange j)
  refine ⟨F.septTree I (septOrder I) 0, ?_, ?_, ?_⟩
  · rw [hroot]
    have := F.sept_lp I out (septOrder I) hlist hend (septOrder I).length 0 (by omega) (N + 1)
      (by omega) (fun _ => 0)
    simpa using this
  · apply F.sept_adm I _ 0 (le_refl _) hnd _ (by simp [initialState, huniv])
      (by simp [initialState]) (by simp [initialState])
  · have := F.sept_opt I _ (septOrder I) rfl 0 (le_refl _) hnd (septOrder_sorted I)
    rw [huniv] at this; simpa using this

namespace F

end F
end QP
end BernoulliQPTAS.Scheduling

end


