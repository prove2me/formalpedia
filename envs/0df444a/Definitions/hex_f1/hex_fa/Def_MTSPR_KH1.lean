-- Prove2me | Definitions.hex_f1.hex_fa.Def_MTSPR_KH1
-- name    : MTSPR_KH1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:52:42.439056+00:00
-- url     : https://prove2.me/theorems/f1fa3889-3ccc-51e9-bb65-67d37a9e9897
-- title:
--   Lemma 5.1(1): candidate edges and the size of $H_1$
-- statement:
--   Lemma 5.1(1) of Azarmehr–Behnezhad, *Metric TSP in Sublinear Time: Breaking Two Approximation*: counting tools for the base samples (hitting bounds for uniform samples, rank sums). The module proves two expected-size bounds:
--
--   1. the expected total number of candidate edges $|Q_0|$ determined by the sample $S_0$;
--   2. the expected size of the filtered high-degree set $H_1$, which together with $S_0$ forms $S_{\mathrm{root}}$.
--
--   Candidate edges use the tie-broken Kruskal key order. It also contains the deterministic facts on Prim's algorithm and tours used for the base samples.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, Lemma 5.1 (restated) and Constructing S_root (pp.34-35)

import Mathlib
import Definitions.hex_ed.hex_e4.Def_MTSPR_IX1
import Theorems.hex_ee.hex_dc.Thm_MetricTSP_tour_of_connected

/-!
# MTSPR_KH1

Lemma 5.1(1) of Azarmehr-Behnezhad: counting tools for the base samples, candidate edges, and the expected size of the filtered high-degree set H1.
-/

set_option linter.all false

section MTSPR_HIT_Hit

namespace MTSPHIT

open Finset

/-- Tuples avoiding a set: exactly `(K - |A|)^s` of the `K^s` tuples. -/
theorem card_avoid (K s : ℕ) (A : Finset (Fin K)) :
    (univ.filter (fun u : Fin s → Fin K => ∀ i, u i ∉ A)).card = (K - A.card) ^ s := by
  have : (univ.filter (fun u : Fin s → Fin K => ∀ i, u i ∉ A)) = Fintype.piFinset (fun _ => Aᶜ) := by
    ext u; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [card_compl]

/-- `(K - a)^s ≤ K^s · exp(-a s / K)`. -/
theorem avoid_le_exp (K s a : ℕ) (ha : a ≤ K) (hK : 0 < K) :
    (((K - a) ^ s : ℕ) : ℝ) ≤ (K : ℝ) ^ s * Real.exp (-(a : ℝ) * s / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (((K - a : ℕ)) : ℝ) = K * (1 - a / K) := by
    rw [Nat.cast_sub ha]; field_simp
  push_cast [Nat.cast_pow]
  rw [h1, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : 0 ≤ 1 - (a : ℝ) / K := by
    rw [sub_nonneg, div_le_one hK']; exact_mod_cast ha
  calc (1 - (a : ℝ) / K) ^ s ≤ (Real.exp (-(a / K))) ^ s := by
        apply pow_le_pow_left₀ h2
        have := Real.add_one_le_exp (-(a / K : ℝ)); linarith
    _ = Real.exp (-(a : ℝ) * s / K) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Hitting a family of large sets.** If each of the sets `A j` (`j` in a finite index type `J`) has at least `a`
elements of `Fin K`, then the number of `s`-tuples that miss some `A j` is at most
`|J| · K^s · exp(-a s / K)`. -/
theorem miss_some_le {J : Type*} [Fintype J] (K s a : ℕ) (hK : 0 < K) (A : J → Finset (Fin K))
    (hA : ∀ j, a ≤ (A j).card) :
    ((univ.filter (fun u : Fin s → Fin K => ∃ j, ∀ i, u i ∉ A j)).card : ℝ) ≤
      (Fintype.card J : ℝ) * ((K : ℝ) ^ s * Real.exp (-(a : ℝ) * s / K)) := by
  classical
  have hsub : (univ.filter (fun u : Fin s → Fin K => ∃ j, ∀ i, u i ∉ A j)) ⊆
      univ.biUnion (fun j => univ.filter (fun u : Fin s → Fin K => ∀ i, u i ∉ A j)) := by
    intro u hu; simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨j, hj⟩ := hu; exact mem_biUnion.mpr ⟨j, mem_univ _, by simp [hj]⟩
  calc ((univ.filter (fun u : Fin s → Fin K => ∃ j, ∀ i, u i ∉ A j)).card : ℝ)
      ≤ ((univ.biUnion (fun j => univ.filter (fun u : Fin s → Fin K => ∀ i, u i ∉ A j))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ j, ((univ.filter (fun u : Fin s → Fin K => ∀ i, u i ∉ A j)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j : J, ((K : ℝ) ^ s * Real.exp (-(a : ℝ) * s / K)) := by
        apply sum_le_sum; intro j _
        rw [card_avoid]
        have hle : (A j).card ≤ K := by simpa using card_le_univ (A j)
        calc (((K - (A j).card) ^ s : ℕ) : ℝ) ≤ (K : ℝ) ^ s * Real.exp (-((A j).card : ℝ) * s / K) :=
              avoid_le_exp K s _ hle hK
          _ ≤ (K : ℝ) ^ s * Real.exp (-(a : ℝ) * s / K) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : (a : ℝ) ≤ (A j).card := by exact_mod_cast hA j
              have hK' : (0 : ℝ) < K := by exact_mod_cast hK
              rw [div_le_div_iff_of_pos_right hK']
              have hs : (0 : ℝ) ≤ s := by positivity
              nlinarith
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end MTSPHIT

end MTSPR_HIT_Hit

section MTSPR_S9v2_K_Count

/-!
# S9, group K (M10): generic counting tools for the base samples

* probability on products (`K_prob_fiber`, `K_prob_fst`, `K_prob_snd`), Markov (`K_markov`);
* samples of `m`-bit numbers hitting subsets of `Fin n` (`2^m ≥ n`; codes `≥ n` are wasted):
  `K_hit` (union bound + `MTSPHIT.miss_some_le`);
* the expected size of a "ball up to the nearest sample" (`K_rank_sum`): for an injective `g` with
  minimum at `u0`, `E #{v ≠ u0 : g v ≤ g x ∀ x ∈ S} ≤ 2^m / s` for `s` samples.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9
open Finset

section KProb
variable {A B : Type*} [Fintype A] [Fintype B]

lemma K_prob_fiber [Nonempty A] (E : A × B → Prop) (p : ℝ) (h : ∀ a, prob (fun b => E (a, b)) ≤ p) :
    prob E ≤ p := by
  rw [prob_prod]; exact avg_le_of_le h

lemma K_prob_snd [Nonempty A] (E : B → Prop) : prob (fun x : A × B => E x.2) ≤ prob E :=
  K_prob_fiber _ _ (fun _ => le_rfl)

lemma K_prob_fst [Nonempty B] (E : A → Prop) : prob (fun x : A × B => E x.1) = prob E := by
  unfold prob
  have : (univ.filter (fun x : A × B => E x.1)) = (univ.filter E) ×ˢ (univ : Finset B) := by
    ext x; simp
  rw [this, card_product, Fintype.card_prod, card_univ]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hB.ne']

/-- Markov's inequality (counting form). -/
lemma K_markov (Y : A → ℝ) (hY : ∀ x, 0 ≤ Y x) (b : ℝ) (hb : 0 < b) :
    prob (fun x => b < Y x) ≤ (∑ x, Y x) / (Fintype.card A * b) := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h | h
  · simp [h]
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast h
  rw [div_le_div_iff₀ hc (by positivity)]
  have key : ((univ.filter (fun x => b < Y x)).card : ℝ) * b ≤ ∑ x, Y x := by
    calc ((univ.filter (fun x => b < Y x)).card : ℝ) * b = ∑ x ∈ univ.filter (fun x => b < Y x), b := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x => b < Y x), Y x := sum_le_sum fun x hx => (mem_filter.1 hx).2.le
      _ ≤ ∑ x, Y x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hY x)
  nlinarith

end KProb

section KHit
variable {n : ℕ}

/-- `S ⊆ Fin n` as a set of codes in `Fin K`. -/
def K_lift {K : ℕ} (h : n ≤ K) (S : Finset (Fin n)) : Finset (Fin K) := S.map (Fin.castLEEmb h)

lemma K_card_lift {K : ℕ} (h : n ≤ K) (S : Finset (Fin n)) : (K_lift h S).card = S.card := by
  simp [K_lift]

lemma K_avoid_iff {m k : ℕ} (h : n ≤ 2 ^ m) (u : Tup m k) (S : Finset (Fin n)) :
    (∀ i, u i ∉ K_lift h S) ↔ Disjoint (ptsOf u : Finset (Fin n)) S := by
  rw [Finset.disjoint_left]
  constructor
  · intro hu v hv hvS
    obtain ⟨i, hi⟩ := (mem_filter.1 hv).2
    apply hu i
    simp only [K_lift, mem_map, Fin.castLEEmb_apply]
    exact ⟨v, hvS, Fin.ext (by simp [hi])⟩
  · intro hd i hi
    simp only [K_lift, mem_map, Fin.castLEEmb_apply] at hi
    obtain ⟨v, hvS, hv⟩ := hi
    exact hd (mem_filter.2 ⟨mem_univ _, i, by rw [← hv]; simp⟩) hvS

lemma K_card_tup (m k : ℕ) : (Fintype.card (Tup m k) : ℝ) = ((2 : ℝ) ^ m) ^ k := by
  simp [Tup]

/-- **Hitting** (wasted codes allowed): if every `S j` has `≥ a` points, the probability that the
`k` samples miss some `S j` is `≤ |J| e^{-a k / 2^m}`. -/
lemma K_hit {J : Type*} [Fintype J] {m k : ℕ} (h : n ≤ 2 ^ m) (S : J → Finset (Fin n)) (a : ℕ)
    (hS : ∀ j, a ≤ (S j).card) :
    prob (fun u : Tup m k => ∃ j, Disjoint (ptsOf u : Finset (Fin n)) (S j)) ≤
      Fintype.card J * Real.exp (-(a : ℝ) * k / 2 ^ m) := by
  have hmain := MTSPHIT.miss_some_le (2 ^ m) k a (by positivity) (fun j => K_lift h (S j))
    (fun j => by rw [K_card_lift]; exact hS j)
  have hev : ((univ.filter (fun u : Tup m k => ∃ j, Disjoint (ptsOf u : Finset (Fin n)) (S j))).card : ℝ) ≤
      (univ.filter (fun u : Fin k → Fin (2 ^ m) => ∃ j, ∀ i, u i ∉ K_lift h (S j))).card := by
    exact_mod_cast card_le_card (fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      obtain ⟨j, hj⟩ := hu
      exact ⟨j, (K_avoid_iff h u (S j)).2 hj⟩)
  unfold prob
  rw [K_card_tup]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ k := by positivity
  rw [div_le_iff₀ hpos]
  refine le_trans (le_of_eq_of_le (by congr 2; ext u; simp) hev) ?_
  push_cast at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring

/-- Sum over tuples of a function of one coordinate. -/
lemma K_sum_coord {K k : ℕ} (f : Fin K → ℝ) (i : Fin k) :
    ∑ u : Fin k → Fin K, f (u i) = (K : ℝ) ^ (k - 1) * ∑ x, f x := by
  have := Fintype.sum_piFinset_apply (ι := Fin k) f (univ : Finset (Fin K)) i
  rw [Fintype.piFinset_univ] at this
  rw [this, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `Σ_{j=1}^{N} e^{-jx} ≤ 1/x`. -/
lemma K_geom (x : ℝ) (hx : 0 < x) (N : ℕ) : ∑ j ∈ Icc 1 N, Real.exp (-(j : ℝ) * x) ≤ 1 / x := by
  set q := Real.exp (-x) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : ∀ j : ℕ, Real.exp (-(j : ℝ) * x) = q ^ j := by
    intro j; rw [hq, ← Real.exp_nat_mul]; ring_nf
  simp_rw [h1]
  have hI : Icc 1 N = Ico 1 (N + 1) := rfl
  rw [hI]
  refine (geom_sum_Ico_le_of_lt_one hq0 hq1).trans ?_
  rw [pow_one, div_le_div_iff₀ (by linarith) hx]
  have hqe : q * Real.exp x = 1 := by rw [hq, ← Real.exp_add]; simp
  have := Real.add_one_le_exp x
  nlinarith

/-- **Expected ball size up to the nearest sample.** `g` injective with strict minimum at `u0`:
summed over all `s`-tuples, `#{v ≠ u0 : ∀ x ∈ S, g v ≤ g x}` is at most `K^s · K/s` (`K = 2^m`). -/
lemma K_rank_sum {m s : ℕ} (hs : 0 < s) (hnK : n ≤ 2 ^ m) (g : Fin n → ℝ) (hg : Function.Injective g)
    (u0 : Fin n) (hmin : ∀ v, v ≠ u0 → g u0 < g v) :
    ∑ t : Tup m s, ((univ.filter (fun v => v ≠ u0 ∧ ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)).card : ℝ)
      ≤ ((2 : ℝ) ^ m) ^ s * ((2 : ℝ) ^ m / s) := by
  set K : ℕ := 2 ^ m with hK
  have hKr : ((K : ℕ) : ℝ) = (2 : ℝ) ^ m := by simp [hK]
  have hKpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let Lt : Fin n → Finset (Fin n) := fun v => univ.filter (fun w => g w < g v)
  let r : Fin n → ℕ := fun v => (Lt v).card
  -- per `v`: the tuples for which `v` is in the ball
  have hper : ∀ v, (univ.filter (fun t : Tup m s => ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)) =
      univ.filter (fun t : Fin s → Fin K => ∀ i, t i ∉ K_lift hnK (Lt v)) := by
    intro v; ext t
    simp only [mem_filter, mem_univ, true_and]
    rw [K_avoid_iff hnK t (Lt v), Finset.disjoint_left]
    constructor
    · intro h x hx hxL
      have := h x hx
      simp only [Lt, mem_filter, mem_univ, true_and] at hxL
      linarith
    · intro h x hx
      by_contra hc
      exact h hx (by simp only [Lt, mem_filter, mem_univ, true_and]; linarith)
  have hcount : ∀ v, ((univ.filter (fun t : Tup m s => ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)).card : ℝ)
      ≤ ((2 : ℝ) ^ m) ^ s * Real.exp (-(r v : ℝ) * s / 2 ^ m) := by
    intro v
    rw [hper v, MTSPHIT.card_avoid, K_card_lift]
    have hle : (Lt v).card ≤ K := (card_le_univ _).trans (by simpa using hnK)
    have := MTSPHIT.avoid_le_exp K s (Lt v).card hle (by positivity)
    rw [hKr] at this
    exact this
  -- swap the sums
  have hswap : ∑ t : Tup m s, ((univ.filter (fun v => v ≠ u0 ∧ ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)).card : ℝ)
      = ∑ v ∈ univ.erase u0,
          ((univ.filter (fun t : Tup m s => ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => v ≠ u0)]
    have h2 : ∑ v ∈ univ.filter (fun v => ¬ v ≠ u0), ∑ t : Tup m s,
        (if v ≠ u0 ∧ ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x then (1 : ℝ) else 0) = 0 := by
      apply sum_eq_zero; intro v hv
      apply sum_eq_zero; intro t _
      rw [if_neg]; exact fun h => (mem_filter.1 hv).2 h.1
    rw [h2, add_zero]
    have h3 : univ.filter (fun v : Fin n => v ≠ u0) = univ.erase u0 := by ext; simp
    rw [h3]
    apply sum_congr rfl; intro v hv
    apply sum_congr rfl; intro t _
    have hv' : v ≠ u0 := (mem_erase.1 hv).1
    simp [hv']
  -- ranks are injective, in `[1, n]`
  have hr_lt : ∀ v v', g v < g v' → r v < r v' := by
    intro v v' h
    apply card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Lt, mem_filter, mem_univ, true_and] at hw ⊢; linarith
    · have : v ∈ Lt v' := by simp [Lt, h]
      have := hsub this
      simp [Lt] at this
  have hr_inj : Set.InjOn r (univ.erase u0 : Finset (Fin n)) := by
    intro v _ v' _ he
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hg h)) with h | h
    · exact absurd he (hr_lt v v' h).ne
    · exact absurd he (hr_lt v' v h).ne'
  have hr_mem : ∀ v ∈ univ.erase u0, r v ∈ Icc 1 n := by
    intro v hv
    have hv' : v ≠ u0 := (mem_erase.1 hv).1
    refine mem_Icc.2 ⟨?_, ?_⟩
    · apply card_pos.2; exact ⟨u0, by simp [Lt, hmin v hv']⟩
    · exact (card_le_univ _).trans (by simp)
  set x : ℝ := (s : ℝ) / 2 ^ m with hx
  have hxpos : 0 < x := by positivity
  rw [hswap]
  calc ∑ v ∈ univ.erase u0,
          ((univ.filter (fun t : Tup m s => ∀ x ∈ (ptsOf t : Finset (Fin n)), g v ≤ g x)).card : ℝ)
      ≤ ∑ v ∈ univ.erase u0, ((2 : ℝ) ^ m) ^ s * Real.exp (-(r v : ℝ) * x) := by
        apply sum_le_sum; intro v _
        refine (hcount v).trans (le_of_eq ?_)
        rw [hx]; ring_nf
    _ = ∑ j ∈ (univ.erase u0).image r, ((2 : ℝ) ^ m) ^ s * Real.exp (-(j : ℝ) * x) := by
        rw [sum_image (fun v hv v' hv' h => hr_inj hv hv' h)]
    _ ≤ ∑ j ∈ Icc 1 n, ((2 : ℝ) ^ m) ^ s * Real.exp (-(j : ℝ) * x) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
          exact hr_mem v hv
        · intro j _ _; positivity
    _ = ((2 : ℝ) ^ m) ^ s * ∑ j ∈ Icc 1 n, Real.exp (-(j : ℝ) * x) := by rw [mul_sum]
    _ ≤ ((2 : ℝ) ^ m) ^ s * (1 / x) := by
        apply mul_le_mul_of_nonneg_left (K_geom x hxpos n) (by positivity)
    _ = ((2 : ℝ) ^ m) ^ s * ((2 : ℝ) ^ m / s) := by
        rw [hx, one_div_div]

end KHit

end MTSPS9

end MTSPR_S9v2_K_Count

section MTSPR_S9v2_K_Prim

/-!
# S9, group K (M10): deterministic facts used for the base samples

* Prim from `v` (`RootedKruskal.primPairs`): before it reaches `R` it is the unconstrained Prim
  (`R`-independent), and it adds one new vertex per round (`K_prim_long`): a long Prim path means the first
  `m+1` vertices of the unconstrained Prim order avoid `R`.
* windows of a tour (`K_window_card`), the sampling distance bound (`K_sample_distance_sum`, a copy of the
  local proof of the published `sample_distance_sum`), a tour of cost `≤ 2M` (`K_tour_le`, via the
  published `MetricTSP.tour_of_connected`).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9
open Finset MetricTSPSublinear

section KPrim
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

local notation "pp" => RootedKruskal.primPairs

lemma K_primStep_new {X : Finset (Fin n)} {p : Fin n × Fin n} (h : RootedKruskal.primStep d X = some p) :
    p.2 ∉ X := by
  unfold RootedKruskal.primStep at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  have hs := (Classical.choose_spec
    (Finset.exists_min_image (X ×ˢ Xᶜ) (fun p => RootedKruskal.key d s(p.1, p.2)) hne)).1
  rw [Finset.mem_product, Finset.mem_compl] at hs
  exact hs.2

lemma K_primStep_some {X : Finset (Fin n)} (h : (X ×ˢ Xᶜ).Nonempty) :
    ∃ p, RootedKruskal.primStep d X = some p := by
  unfold RootedKruskal.primStep; simp [h]

lemma K_vset_append (v : Fin n) (L : List (Fin n × Fin n)) (p : Fin n × Fin n) :
    RootedKruskal.vset v (L ++ [p]) = insert p.2 (RootedKruskal.vset v L) := by
  ext x; simp [RootedKruskal.vset]; tauto

lemma K_vset_mono (R : Finset (Fin n)) (v : Fin n) (k : ℕ) :
    RootedKruskal.vset v (pp d R v k) ⊆ RootedKruskal.vset v (pp d R v (k + 1)) := by
  rw [RootedKruskal.primPairs]
  split_ifs
  · rcases RootedKruskal.primStep d (RootedKruskal.vset v (pp d R v k)) with _ | p
    · exact subset_rfl
    · simp only; rw [K_vset_append]; exact subset_insert _ _
  · exact subset_rfl

lemma K_pp_len (R : Finset (Fin n)) (v : Fin n) : ∀ k, (pp d R v k).length ≤ k
  | 0 => by simp [RootedKruskal.primPairs]
  | k + 1 => by
    have ih := K_pp_len R v k
    rw [RootedKruskal.primPairs]
    split_ifs
    · rcases RootedKruskal.primStep d (RootedKruskal.vset v (pp d R v k)) with _ | p
      · simp only; omega
      · simp only [List.length_append, List.length_singleton]; omega
    · omega

lemma K_pp_stop (R : Finset (Fin n)) (v : Fin n) (k : ℕ)
    (h : ¬ Disjoint (RootedKruskal.vset v (pp d R v k)) R) : ∀ j, pp d R v (k + j) = pp d R v k
  | 0 => rfl
  | j + 1 => by
    have ih := K_pp_stop R v k h j
    rw [← add_assoc, RootedKruskal.primPairs, ih, if_neg h]

lemma K_pp_eq_empty (R : Finset (Fin n)) (v : Fin n) : ∀ k,
    Disjoint (RootedKruskal.vset v (pp d R v k)) R → pp d R v k = pp d ∅ v k
  | 0 => fun _ => by simp [RootedKruskal.primPairs]
  | k + 1 => fun h => by
    have hk : Disjoint (RootedKruskal.vset v (pp d R v k)) R :=
      Finset.disjoint_of_subset_left (K_vset_mono R v k) h
    have ih := K_pp_eq_empty R v k hk
    rw [RootedKruskal.primPairs, RootedKruskal.primPairs, if_pos hk, ih,
      if_pos (Finset.disjoint_empty_right _)]

lemma K_pp_card (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) : ∀ k,
    Disjoint (RootedKruskal.vset v (pp d R v k)) R → (RootedKruskal.vset v (pp d R v k)).card = k + 1
  | 0 => fun _ => by simp [RootedKruskal.primPairs, RootedKruskal.vset]
  | k + 1 => fun h => by
    have hk : Disjoint (RootedKruskal.vset v (pp d R v k)) R :=
      Finset.disjoint_of_subset_left (K_vset_mono R v k) h
    have ih := K_pp_card R hR v k hk
    set X := RootedKruskal.vset v (pp d R v k) with hX
    have hvX : v ∈ X := by simp [hX, RootedKruskal.vset]
    obtain ⟨r, hr⟩ := hR
    have hrX : r ∉ X := fun hx => Finset.disjoint_left.1 hk hx hr
    obtain ⟨p, hp⟩ := K_primStep_some (d := d) (X := X) ⟨(v, r), by simp [hvX, hrX]⟩
    have hp2 := K_primStep_new hp
    have heq : pp d R v (k + 1) = pp d R v k ++ [p] := by
      rw [RootedKruskal.primPairs, if_pos hk, ← hX, hp]
    rw [heq, K_vset_append, ← hX, card_insert_of_notMem hp2, ih]

/-- **Long Prim paths.** If Prim from `v` (stopping at `R`) runs for more than `m` rounds, then the first
`m + 1` vertices of the unconstrained Prim order (`R = ∅`) avoid `R`. -/
lemma K_prim_long (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) (m : ℕ)
    (h : m < (RootedKruskal.primPath d R v).length) :
    Disjoint (RootedKruskal.vset v (pp d ∅ v m)) R ∧ (RootedKruskal.vset v (pp d ∅ v m)).card = m + 1 := by
  have hlen : (RootedKruskal.primPath d R v).length = (pp d R v n).length := by
    simp [RootedKruskal.primPath]
  rw [hlen] at h
  have hmn : m < n := lt_of_lt_of_le h (K_pp_len R v n)
  by_cases hd : Disjoint (RootedKruskal.vset v (pp d R v m)) R
  · have he := K_pp_eq_empty R v m hd
    rw [← he]
    exact ⟨hd, K_pp_card R hR v m hd⟩
  · exfalso
    have := K_pp_stop R v m hd (n - m)
    rw [Nat.add_sub_cancel' hmn.le] at this
    rw [this] at h
    exact absurd (K_pp_len (d := d) R v m) (by omega)

end KPrim

section KTour
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma K_finRotate_iter {k : ℕ} (i : Fin (k + 1)) (j : ℕ) :
    ((finRotate (k + 1))^[j] i).val = (i.val + j) % (k + 1) := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ j ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one']
    rw [← Nat.add_mod, add_assoc]

/-- A window of `m` consecutive tour positions has `≥ min m n` points. -/
lemma K_window_card (π : Equiv.Perm (Fin n)) (m : ℕ) (i : Fin n) :
    min m n ≤ ((range m).image (fun j => π ((finRotate n)^[j] i))).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.2; omega⟩
  have hinj : Set.InjOn (fun j => π ((finRotate (k + 1))^[j] i)) (range (min m (k + 1)) : Finset ℕ) := by
    intro j hj j' hj' he
    simp only [coe_range, Set.mem_Iio, lt_min_iff] at hj hj'
    have he' := congrArg Fin.val (π.injective he)
    rw [K_finRotate_iter, K_finRotate_iter] at he'
    have h2 : j % (k + 1) = j' % (k + 1) := Nat.ModEq.add_left_cancel' i.val he'
    rwa [Nat.mod_eq_of_lt hj.2, Nat.mod_eq_of_lt hj'.2] at h2
  calc min m (k + 1) = ((range (min m (k + 1))).image (fun j => π ((finRotate (k + 1))^[j] i))).card := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ _ := card_le_card (image_subset_image (range_subset_range.2 (min_le_left _ _)))

/-- Copy of the local proof of the published `sample_distance_sum`. -/
theorem K_sample_distance_sum (hd : DoublingMST.IsMetric d)
    (π : Equiv.Perm (Fin n)) (S0 : Finset (Fin n)) (hS0 : S0.Nonempty) (k : ℕ)
    (hwin : ∀ i : Fin n, ∃ j < k, π ((finRotate n)^[j] i) ∈ S0) :
    ∑ v, S0.inf' hS0 (fun s => d v s) ≤ k * MetricTSP.tourCost d π := by
  set rot := finRotate n
  set c : Fin n → ℝ := fun i => d (π i) (π (rot i)) with hc
  have hnn : ∀ x y, 0 ≤ d x y := G_d_nonneg hd
  have chain : ∀ i : Fin n, ∀ j : ℕ, d (π i) (π (rot^[j] i)) ≤ ∑ t ∈ Finset.range j, c (rot^[t] i) := by
    intro i j
    induction j with
    | zero => simp [(hd.1 _ _).mpr rfl]
    | succ j ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      calc d (π i) (π (rot (rot^[j] i))) ≤ d (π i) (π (rot^[j] i)) + d (π (rot^[j] i)) (π (rot (rot^[j] i))) :=
            hd.2.2 _ _ _
        _ ≤ _ := by simp only [hc]; linarith
  have per : ∀ i : Fin n, S0.inf' hS0 (fun s => d (π i) s) ≤ ∑ t ∈ Finset.range k, c (rot^[t] i) := by
    intro i
    obtain ⟨j, hjk, hj⟩ := hwin i
    calc S0.inf' hS0 (fun s => d (π i) s) ≤ d (π i) (π (rot^[j] i)) := Finset.inf'_le _ hj
      _ ≤ ∑ t ∈ Finset.range j, c (rot^[t] i) := chain i j
      _ ≤ ∑ t ∈ Finset.range k, c (rot^[t] i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hjk.le)
          intro t _ _; exact hnn _ _
  calc ∑ v, S0.inf' hS0 (fun s => d v s) = ∑ i, S0.inf' hS0 (fun s => d (π i) s) :=
        (Equiv.sum_comp π (fun v => S0.inf' hS0 (fun s => d v s))).symm
    _ ≤ ∑ i, ∑ t ∈ Finset.range k, c (rot^[t] i) := Finset.sum_le_sum fun i _ => per i
    _ = ∑ t ∈ Finset.range k, ∑ i, c (rot^[t] i) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range k, ∑ i, c i := by
        apply Finset.sum_congr rfl; intro t _
        rw [← Equiv.Perm.coe_pow]
        exact Equiv.sum_comp (rot ^ t) c
    _ = k * MetricTSP.tourCost d π := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl

/-- A tour of cost at most `2M` (tree doubling, published `tour_of_connected`). -/
theorem K_tour_le (hd : DoublingMST.IsMetric d) (hn : 1 ≤ n) :
    ∃ π : Equiv.Perm (Fin n), MetricTSP.tourCost d π ≤ 2 * DoublingMST.mstWeight d := by
  set S : Set ℝ := {w | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
    DoublingMST.treeWeight d T = w}
  have hne : S.Nonempty := by
    obtain ⟨T, hT⟩ := G_exists_spanningTree (n := n)
    exact ⟨_, T, hT, rfl⟩
  have hfin : S.Finite := (Set.finite_range (fun T : Finset (Sym2 (Fin n)) => DoublingMST.treeWeight d T)).subset
    (by rintro w ⟨T, -, rfl⟩; exact ⟨T, rfl⟩)
  obtain ⟨T, hT, hTw⟩ := hne.csInf_mem hfin
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (MTSPPK.gr T).Connected :=
    SimpleGraph.Connected.mk (fun u v => MTSPPK.reachIn_iff.mp (hT.1 u v))
  have hc : MetricTSP.IsMetricCost d :=
    ⟨hd.2.1, fun v => (hd.1 v v).2 rfl, fun u v w => hd.2.2 u v w⟩
  obtain ⟨π, hπ⟩ := MetricTSP.tour_of_connected n hn d hc _ hconn
  refine ⟨π, hπ.trans ?_⟩
  have hgc : MetricTSP.graphCost d (MTSPPK.gr T) ≤ DoublingMST.treeWeight d T := by
    unfold MetricTSP.graphCost DoublingMST.treeWeight
    have key : ∀ E : Finset (Sym2 (Fin n)), E ⊆ T →
        ∑ e ∈ E, MetricTSP.pairCost d e ≤ ∑ e ∈ T, DoublingMST.edgeCost d e := by
      intro E hE
      calc ∑ e ∈ E, MetricTSP.pairCost d e = ∑ e ∈ E, DoublingMST.edgeCost d e := by
            apply sum_congr rfl; intro e _
            induction e using Sym2.ind with
            | h x y =>
              simp only [MetricTSP.pairCost, DoublingMST.edgeCost, Sym2.lift_mk]
              rw [hd.2.1 y x, min_self]; ring
        _ ≤ ∑ e ∈ T, DoublingMST.edgeCost d e :=
            sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => G_edgeCost_nonneg hd e)
    apply key
    intro e he
    simp only [Set.mem_toFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at he
    exact he.1
  have : DoublingMST.treeWeight d T = DoublingMST.mstWeight d := hTw
  linarith

end KTour

end MTSPS9

end MTSPR_S9v2_K_Prim

section MTSPR_S9v2_K_H1

/-!
# S9v2, group K (M10): the expected size of `H1` (tie-broken candidates)

V2 port of `Solutions/S9/K_H1.lean`.  With the V2 `IsCand` (ties broken by `RootedKruskal.key`) the
`RowDistinct` hypothesis is no longer needed: the ball `Kball` is defined by the key order, and
`K_rank_sum` is applied to the (real-valued, injective) rank of `v ↦ key(u v)` (`K_keyRank`).

`K_H1_sum`: for every metric, summed over all sample tuples `(u0, u1)` (`S0 = ptsOf u0`, `S1 = ptsOf u1`,
`k0`, `k1` samples of `m` bits), `Σ |H1 d S0 S1| ≤ (2 n k1 / k0) · #tuples`, i.e. `E|H1| ≤ 2 n k1 / k0`.

Proof: `|H1| ≤ Σ_{i} #cand(u1 i)`; `Σ_s #cand(s) ≤ 2 Σ_u |B(u)|` with
`B(u) = {v ≠ u : key(uv) ≤ key(ux) ∀ x ∈ S0}` (candidate edges are charged to the endpoint whose ball contains
the other); `E|B(u)| ≤ 2^m/k0` (`K_rank_sum` on the key ranks).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9
open Finset MetricTSPSublinear

/-! ### Ranks in a finite linear order -/

section Rank
variable {n : ℕ} {α : Type*} [LinearOrder α] (k : Fin n → α)

/-- The rank of `v` w.r.t. `k`: the number of points with a smaller value. -/
noncomputable def K_rank (v : Fin n) : ℝ := ((univ.filter (fun w => k w < k v)).card : ℝ)

lemma K_rank_mono {v x : Fin n} (h : k v ≤ k x) : K_rank k v ≤ K_rank k x := by
  unfold K_rank
  exact_mod_cast card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact lt_of_lt_of_le hw h

lemma K_rank_strict {v x : Fin n} (h : k x < k v) : K_rank k x < K_rank k v := by
  unfold K_rank
  have hsub : insert x (univ.filter (fun w => k w < k x)) ⊆ univ.filter (fun w => k w < k v) := by
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · simpa using h
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.trans h
  have hx : x ∉ univ.filter (fun w => k w < k x) := by simp
  have := card_le_card hsub
  rw [card_insert_of_notMem hx] at this
  exact_mod_cast Nat.lt_of_succ_le this

lemma K_rank_le_iff {v x : Fin n} : K_rank k v ≤ K_rank k x ↔ k v ≤ k x := by
  refine ⟨fun h => ?_, K_rank_mono k⟩
  by_contra hc
  exact absurd h (not_le.2 (K_rank_strict k (lt_of_not_ge hc)))

lemma K_rank_inj (hk : Function.Injective k) : Function.Injective (K_rank k) := by
  intro v w h
  apply hk
  exact le_antisymm ((K_rank_le_iff k).1 h.le) ((K_rank_le_iff k).1 h.ge)

end Rank

section KH1
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

/-- The ball of `u` up to its nearest sample (in the key order). -/
noncomputable def Kball (d : Fin n → Fin n → ℝ) (S0 : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => v ≠ u ∧ ∀ x ∈ S0, RootedKruskal.key d s(u, v) ≤ RootedKruskal.key d s(u, x))

lemma K_cand_le (hd : DoublingMST.IsMetric d) (S0 : Finset (Fin n)) (s : Fin n) :
    ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ) ≤
      (Kball d S0 s).card + (univ.filter (fun u => s ∈ Kball d S0 u)).card := by
  have hsub : univ.filter (fun u => IsCand d S0 s u) ⊆
      Kball d S0 s ∪ univ.filter (fun u => s ∈ Kball d S0 u) := by
    intro u hu
    obtain ⟨hne, h | h⟩ := (mem_filter.1 hu).2
    · refine mem_union_left _ ?_
      simp only [Kball, mem_filter, mem_univ, true_and]
      exact ⟨fun e => hne e.symm, h⟩
    · refine mem_union_right _ ?_
      simp only [Kball, mem_filter, mem_univ, true_and]
      refine ⟨hne, fun x hx => ?_⟩
      rw [Sym2.eq_swap]
      exact h x hx
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

lemma K_sum_cand_le (hd : DoublingMST.IsMetric d) (S0 : Finset (Fin n)) :
    ∑ s, ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ) ≤ 2 * ∑ u, ((Kball d S0 u).card : ℝ) := by
  have hdc : ∑ s, ((univ.filter (fun u => s ∈ Kball d S0 u)).card : ℝ) = ∑ u, ((Kball d S0 u).card : ℝ) := by
    have h1 : ∀ s, ((univ.filter (fun u => s ∈ Kball d S0 u)).card : ℝ) =
        ∑ u, (if s ∈ Kball d S0 u then (1 : ℝ) else 0) := by
      intro s; rw [card_filter]; push_cast; rfl
    have h2 : ∀ u, ((Kball d S0 u).card : ℝ) = ∑ s, (if s ∈ Kball d S0 u then (1 : ℝ) else 0) := by
      intro u
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
    simp_rw [h1, h2]
    exact sum_comm
  calc ∑ s, ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ)
      ≤ ∑ s, (((Kball d S0 s).card : ℝ) + (univ.filter (fun u => s ∈ Kball d S0 u)).card) :=
        sum_le_sum fun s _ => K_cand_le hd S0 s
    _ = 2 * ∑ u, ((Kball d S0 u).card : ℝ) := by rw [sum_add_distrib, hdc]; ring

lemma K_key_inj (u : Fin n) : Function.Injective (fun v => RootedKruskal.key d s(u, v)) := by
  intro v w h
  simp only [RootedKruskal.key] at h
  have h2 := congrArg (fun p => (ofLex p).2) h
  simp only [ofLex_toLex, RootedKruskal.code] at h2
  have h3 := (Fintype.equivFin (Sym2 (Fin n))).injective (Fin.ext h2)
  exact Sym2.congr_right.1 h3

lemma K_key_self_lt (hd : DoublingMST.IsMetric d) {u v : Fin n} (hv : v ≠ u) :
    RootedKruskal.key d s(u, u) < RootedKruskal.key d s(u, v) := by
  simp only [RootedKruskal.key]
  rw [Prod.Lex.toLex_lt_toLex]
  left
  simp only [DoublingMST.edgeCost, Sym2.lift_mk, min_self]
  rw [(hd.1 u u).2 rfl, hd.2.1 v u, min_self]
  rcases (G_d_nonneg hd u v).lt_or_eq with h | h
  · exact h
  · exact absurd ((hd.1 u v).1 h.symm).symm hv

lemma K_ball_sum (hd : DoublingMST.IsMetric d) {m s : ℕ} (hs : 0 < s)
    (hnK : n ≤ 2 ^ m) (u : Fin n) :
    ∑ t : Tup m s, ((Kball d (ptsOf t) u).card : ℝ) ≤ ((2 : ℝ) ^ m) ^ s * ((2 : ℝ) ^ m / s) := by
  set k : Fin n → ℝ ×ₗ ℕ := fun v => RootedKruskal.key d s(u, v) with hk
  have hinj : Function.Injective (K_rank k) := K_rank_inj k (K_key_inj u)
  have hmin : ∀ v, v ≠ u → K_rank k u < K_rank k v := fun v hv => K_rank_strict k (K_key_self_lt hd hv)
  have heq : ∀ t : Tup m s, Kball d (ptsOf t) u =
      univ.filter (fun v => v ≠ u ∧ ∀ x ∈ (ptsOf t : Finset (Fin n)), K_rank k v ≤ K_rank k x) := by
    intro t
    unfold Kball
    refine filter_congr fun v _ => ?_
    simp only [K_rank_le_iff, hk]
  simp_rw [heq]
  exact K_rank_sum hs hnK (K_rank k) hinj u hmin

/-- `|H1| ≤ Σ_i #cand(u1 i)` in coded form. -/
lemma K_H1_le_coord {m k : ℕ} (hnK : n ≤ 2 ^ m) (S0 : Finset (Fin n)) (u1 : Tup m k) :
    ((H1 d S0 (ptsOf u1)).card : ℝ) ≤ ∑ i, ∑ s : Fin n,
      (if Fin.castLE hnK s = u1 i then ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ) else 0) := by
  set f : Fin n → ℝ := fun s => ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ) with hf
  have h1 : H1 d S0 (ptsOf u1) ⊆ (ptsOf u1 : Finset (Fin n)).biUnion (fun s => univ.filter (fun u => IsCand d S0 s u)) := by
    intro u hu
    simp only [H1, mem_filter, mem_univ, true_and] at hu
    obtain ⟨s, hs, hc⟩ := hu
    exact mem_biUnion.2 ⟨s, hs, by simp [hc]⟩
  have h2 : ((H1 d S0 (ptsOf u1)).card : ℝ) ≤ ∑ s ∈ (ptsOf u1 : Finset (Fin n)), f s := by
    have := (card_le_card h1).trans card_biUnion_le
    simp only [f]; exact_mod_cast this
  refine h2.trans ?_
  rw [sum_comm]
  rw [← sum_filter_add_sum_filter_not univ (fun s => s ∈ (ptsOf u1 : Finset (Fin n)))]
  have hfilt : univ.filter (fun s => s ∈ (ptsOf u1 : Finset (Fin n))) = (ptsOf u1 : Finset (Fin n)) := by
    ext; simp
  rw [hfilt]
  have hnn : 0 ≤ ∑ s ∈ univ.filter (fun s => s ∉ (ptsOf u1 : Finset (Fin n))), ∑ i,
      (if Fin.castLE hnK s = u1 i then f s else 0) := by
    apply sum_nonneg; intro s _; apply sum_nonneg; intro i _; split_ifs <;> positivity
  have hmain : ∑ s ∈ (ptsOf u1 : Finset (Fin n)), f s ≤
      ∑ s ∈ (ptsOf u1 : Finset (Fin n)), ∑ i, (if Fin.castLE hnK s = u1 i then f s else 0) := by
    apply sum_le_sum; intro s hs
    obtain ⟨i0, hi0⟩ := (mem_filter.1 hs).2
    have he : Fin.castLE hnK s = u1 i0 := Fin.ext (by simp [hi0])
    calc f s = (if Fin.castLE hnK s = u1 i0 then f s else 0) := by rw [if_pos he]
      _ ≤ ∑ i, (if Fin.castLE hnK s = u1 i then f s else 0) :=
          single_le_sum (f := fun i => if Fin.castLE hnK s = u1 i then f s else 0)
            (fun i _ => by split_ifs <;> positivity) (mem_univ i0)
  linarith

/-- **Expected size of `H1`.** -/
theorem K_H1_sum (hd : DoublingMST.IsMetric d) {m k0 k1 : ℕ} (hk0 : 0 < k0)
    (hnK : n ≤ 2 ^ m) :
    ∑ x : Tup m k0 × Tup m k1, ((H1 d (ptsOf x.1) (ptsOf x.2)).card : ℝ) ≤
      2 * n * k1 / k0 * (((2 : ℝ) ^ m) ^ k0 * ((2 : ℝ) ^ m) ^ k1) := by
  set K : ℝ := (2 : ℝ) ^ m with hK
  have hKpos : 0 < K := by positivity
  rw [Fintype.sum_prod_type]
  -- inner sum over `u1`, for fixed `u0`
  have hin : ∀ u0 : Tup m k0, ∑ u1 : Tup m k1, ((H1 d (ptsOf u0) (ptsOf u1)).card : ℝ) ≤
      k1 * K ^ (k1 - 1) * (2 * ∑ u, ((Kball d (ptsOf u0) u).card : ℝ)) := by
    intro u0
    set S0 : Finset (Fin n) := ptsOf u0
    set f : Fin n → ℝ := fun s => ((univ.filter (fun u => IsCand d S0 s u)).card : ℝ)
    set c' : Fin (2 ^ m) → ℝ := fun x => ∑ s : Fin n, if Fin.castLE hnK s = x then f s else 0
    calc ∑ u1 : Tup m k1, ((H1 d S0 (ptsOf u1)).card : ℝ) ≤ ∑ u1 : Tup m k1, ∑ i, c' (u1 i) :=
          sum_le_sum fun u1 _ => K_H1_le_coord hnK S0 u1
      _ = ∑ i : Fin k1, ∑ u1 : Tup m k1, c' (u1 i) := sum_comm
      _ = ∑ _i : Fin k1, K ^ (k1 - 1) * ∑ x, c' x := by
          apply sum_congr rfl; intro i _
          rw [K_sum_coord c' i]; simp [hK]
      _ = k1 * K ^ (k1 - 1) * ∑ s, f s := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ∑ x, c' x = ∑ s, f s := by
            simp only [c']
            rw [sum_comm]
            apply sum_congr rfl; intro s _
            rw [sum_ite_eq]; simp
          rw [this]; ring
      _ ≤ k1 * K ^ (k1 - 1) * (2 * ∑ u, ((Kball d S0 u).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (K_sum_cand_le hd S0) (by positivity)
  calc ∑ u0 : Tup m k0, ∑ u1 : Tup m k1, ((H1 d (ptsOf u0) (ptsOf u1)).card : ℝ)
      ≤ ∑ u0 : Tup m k0, k1 * K ^ (k1 - 1) * (2 * ∑ u, ((Kball d (ptsOf u0) u).card : ℝ)) :=
        sum_le_sum fun u0 _ => hin u0
    _ = 2 * k1 * K ^ (k1 - 1) * ∑ u, ∑ u0 : Tup m k0, ((Kball d (ptsOf u0) u).card : ℝ) := by
        rw [sum_comm (s := (univ : Finset (Fin n))), mul_sum]
        apply sum_congr rfl; intro u0 _
        rw [mul_sum, mul_sum, mul_sum]; apply sum_congr rfl; intro u _; ring
    _ ≤ 2 * k1 * K ^ (k1 - 1) * ∑ _u : Fin n, K ^ k0 * (K / k0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun u _ => K_ball_sum hd hk0 hnK u
    _ = 2 * n * k1 / k0 * (K ^ k0 * K ^ k1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos k1 with h | h
        · subst h; simp
        · have : K ^ k1 = K ^ (k1 - 1) * K := by rw [← pow_succ, Nat.sub_add_cancel h]
          rw [this]; field_simp

end KH1

end MTSPS9

end MTSPR_S9v2_K_H1


