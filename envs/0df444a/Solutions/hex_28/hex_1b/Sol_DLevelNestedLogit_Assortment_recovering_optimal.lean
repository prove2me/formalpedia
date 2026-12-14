-- Prove2me | solution 1 for DLevelNestedLogit.Assortment.recovering_optimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:25:58.472684+00:00
-- url     : https://prove2.me/submissions/7c4e92f5-8d65-4ba1-bd09-0b9ea5f3318d

import Mathlib
import Definitions.hex_86.hex_2a.Def_DLevelNestedLogit_Assortment_Tree
import Definitions.hex_72.hex_ec.Def_DLevelNestedLogit_Assortment_Choice
set_option autoImplicit false
namespace DLevelNestedLogit.Assortment

open ProductTree

inductive Desc {n : ℕ} (T : ProductTree n) (k : T.Node) : T.Node → Prop
  | refl : Desc T k k
  | step (x : T.Node) : x ≠ T.root → Desc T k (T.parent x) → Desc T k x

namespace ProductTree
variable {n : ℕ} (T : ProductTree n)

theorem mem_children_iff {j k : T.Node} : k ∈ T.children j ↔ k ≠ T.root ∧ T.parent k = j := by
  simp [children]

theorem leaf_leafIndex {j : T.Node} (h : T.IsLeaf j) : T.leaf (T.leafIndex j h) = j :=
  Classical.choose_spec h

theorem N_leaf {j : T.Node} (h : T.IsLeaf j) : T.N j = {T.leafIndex j h} := by
  rw [N]; simp [h]

theorem N_nonleaf {j : T.Node} (h : ¬ T.IsLeaf j) :
    T.N j = (T.children j).attach.biUnion (fun k => T.N k.1) := by
  rw [N]; simp [h]

theorem N_sub {p k : T.Node} (hp : ¬ T.IsLeaf p) (hk : k ∈ T.children p) : T.N k ⊆ T.N p := by
  rw [N_nonleaf T hp]
  intro i hi
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]
  exact ⟨⟨k, hk⟩, hi⟩

theorem desc_depth {k x : T.Node} (h : Desc T k x) : T.depth k ≤ T.depth x := by
  induction h with
  | refl => exact le_rfl
  | step x hx _ ih => have := T.depth_parent_lt hx; omega

theorem desc_trans_child {k' x k : T.Node} (h : Desc T k' x) (hk' : k' ≠ T.root)
    (hp : T.parent k' = k) : Desc T k x := by
  induction h with
  | refl => exact Desc.step _ hk' (by rw [hp]; exact Desc.refl)
  | step x hx _ ih => exact Desc.step _ hx ih

theorem desc_unique {k k' x : T.Node} (h : Desc T k x) (h2 : Desc T k' x)
    (hd : T.depth k = T.depth k') : k = k' := by
  induction h generalizing k' with
  | refl =>
    cases h2 with
    | refl => rfl
    | step _ hx h3 =>
      have := desc_depth T h3; have := T.depth_parent_lt hx; omega
  | step x hx h ih =>
    cases h2 with
    | refl =>
      have := desc_depth T h; have := T.depth_parent_lt hx; omega
    | step _ _ h3 => exact ih h3 hd

theorem desc_of_mem_N : ∀ (m : ℕ) (k : T.Node), T.d - T.depth k = m →
    ∀ i, i ∈ T.N k → Desc T k (T.leaf i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hm i hi
    by_cases h : T.IsLeaf k
    · rw [N_leaf T h, Finset.mem_singleton] at hi
      rw [hi, T.leaf_leafIndex h]; exact Desc.refl
    · rw [N_nonleaf T h] at hi
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and] at hi
      obtain ⟨⟨c, hc⟩, hci⟩ := hi
      have hc' := (mem_children_iff T).1 hc
      have := ih (T.d - T.depth c) (by rw [← hm]; exact T.depth_lt_of_mem_children hc) c rfl i hci
      exact desc_trans_child T this hc'.1 hc'.2

theorem nonleaf_parent {j : T.Node} (hj : j ≠ T.root) : ¬ T.IsLeaf (T.parent j) := by
  rintro ⟨i, hi⟩
  exact T.leaf_no_child i j hj hi.symm

theorem mem_N_self (i : Fin (n + 1)) : i ∈ T.N (T.leaf i) := by
  have h : T.IsLeaf (T.leaf i) := ⟨i, rfl⟩
  rw [N_leaf T h, Finset.mem_singleton]
  exact (T.leaf_injective (T.leaf_leafIndex h)).symm

theorem child_unique {p k k' : T.Node} (hk : k ∈ T.children p) (hk' : k' ∈ T.children p)
    {i : Fin (n + 1)} (h1 : i ∈ T.N k) (h2 : i ∈ T.N k') : k = k' := by
  have a := (mem_children_iff T).1 hk
  have b := (mem_children_iff T).1 hk'
  have d1 := T.depth_parent k a.1
  have d2 := T.depth_parent k' b.1
  rw [a.2] at d1; rw [b.2] at d2
  exact desc_unique T (desc_of_mem_N T _ k rfl i h1) (desc_of_mem_N T _ k' rfl i h2) (by omega)

variable (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ)

theorem V_nonleaf (S : Finset (Fin (n + 1))) {p : T.Node} (h : ¬ T.IsLeaf p) :
    T.V η v S p = (∑ k ∈ T.children p, T.V η v S k) ^ η p := by
  conv_lhs => rw [V]
  simp only [h, dite_false]
  rw [Finset.sum_attach (T.children p) (fun k => T.V η v S k)]

theorem R_nonleaf (S : Finset (Fin (n + 1))) {p : T.Node} (h : ¬ T.IsLeaf p) :
    T.R η v r S p = (∑ k ∈ T.children p, T.V η v S k * T.R η v r S k) /
      (∑ k ∈ T.children p, T.V η v S k) := by
  conv_lhs => rw [R]
  simp only [h, dite_false]
  rw [Finset.sum_attach (T.children p) (fun k => T.V η v S k * T.R η v r S k),
    Finset.sum_attach (T.children p) (fun k => T.V η v S k)]

theorem local_VR : ∀ (m : ℕ) (k : T.Node), T.d - T.depth k = m →
    ∀ S S' : Finset (Fin (n + 1)), S ∩ T.N k = S' ∩ T.N k →
    T.V η v S k = T.V η v S' k ∧ T.R η v r S k = T.R η v r S' k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hm S S' hSS
    by_cases h : T.IsLeaf k
    · have hmem : T.leafIndex k h ∈ S ↔ T.leafIndex k h ∈ S' := by
        have := Finset.ext_iff.1 hSS (T.leafIndex k h)
        simp [N_leaf T h] at this
        exact this
      constructor
      · rw [V, V]; simp only [h, dite_true, hmem]
      · rw [R, R]; simp only [h, dite_true, hmem]
    · have key : ∀ c ∈ T.children k, S ∩ T.N c = S' ∩ T.N c := by
        intro c hc
        ext i
        simp only [Finset.mem_inter]
        have h1 := Finset.ext_iff.1 hSS i
        simp only [Finset.mem_inter] at h1
        have h2 : i ∈ T.N c → i ∈ T.N k := fun hh => N_sub T h hc hh
        constructor
        · rintro ⟨a, b⟩; exact ⟨(h1.1 ⟨a, h2 b⟩).1, b⟩
        · rintro ⟨a, b⟩; exact ⟨(h1.2 ⟨a, h2 b⟩).1, b⟩
      have ihc : ∀ c ∈ T.children k, T.V η v S c = T.V η v S' c ∧ T.R η v r S c = T.R η v r S' c :=
        fun c hc => ih (T.d - T.depth c) (by rw [← hm]; exact T.depth_lt_of_mem_children hc)
          c rfl S S' (key c hc)
      have e1 : ∑ c ∈ T.children k, T.V η v S c = ∑ c ∈ T.children k, T.V η v S' c :=
        Finset.sum_congr rfl (fun c hc => (ihc c hc).1)
      have e2 : ∑ c ∈ T.children k, T.V η v S c * T.R η v r S c
          = ∑ c ∈ T.children k, T.V η v S' c * T.R η v r S' c :=
        Finset.sum_congr rfl (fun c hc => by rw [(ihc c hc).1, (ihc c hc).2])
      constructor
      · rw [V_nonleaf T η v S h, V_nonleaf T η v S' h, e1]
      · rw [R_nonleaf T η v r S h, R_nonleaf T η v r S' h, e1, e2]

theorem V_nonneg (hv : ∀ i, 0 < v i) (S : Finset (Fin (n + 1))) :
    ∀ (m : ℕ) (k : T.Node), T.d - T.depth k = m → 0 ≤ T.V η v S k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hm
    by_cases h : T.IsLeaf k
    · rw [V]; simp only [h, dite_true]
      split_ifs
      · exact (hv 0).le
      · exact (hv _).le
      · exact le_rfl
    · rw [V_nonleaf T η v S h]
      apply Real.rpow_nonneg
      apply Finset.sum_nonneg
      intro c hc
      exact ih (T.d - T.depth c) (by rw [← hm]; exact T.depth_lt_of_mem_children hc) c rfl

theorem R_empty : ∀ (m : ℕ) (k : T.Node), T.d - T.depth k = m → T.R η v r ∅ k = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hm
    by_cases h : T.IsLeaf k
    · rw [R]; simp [h]
    · rw [R_nonleaf T η v r ∅ h]
      have : ∀ c ∈ T.children k, T.V η v ∅ c * T.R η v r ∅ c = 0 := by
        intro c hc
        rw [ih (T.d - T.depth c) (by rw [← hm]; exact T.depth_lt_of_mem_children hc) c rfl]
        simp
      rw [Finset.sum_eq_zero this]; simp

theorem V_empty (hη : T.StandingEta η) : ∀ (m : ℕ) (k : T.Node), T.d - T.depth k = m →
    k ≠ T.root → k ≠ T.leaf 0 → T.V η v ∅ k = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hm hkr hk0
    by_cases h : T.IsLeaf k
    · rw [V]; simp only [h, dite_true]
      have : T.leafIndex k h ≠ 0 := by
        intro h0
        apply hk0
        rw [← T.leaf_leafIndex h, h0]
      simp [this]
    · rw [V_nonleaf T η v ∅ h]
      have hpos := (hη.2 k hkr h).1
      have : ∀ c ∈ T.children k, T.V η v ∅ c = 0 := by
        intro c hc
        have hc' := (mem_children_iff T).1 hc
        refine ih (T.d - T.depth c) (by rw [← hm]; exact T.depth_lt_of_mem_children hc) c rfl
          hc'.1 ?_
        intro hc0
        apply hkr
        rw [← hc'.2, hc0]; exact T.parent_leaf_zero
      rw [Finset.sum_eq_zero this]
      exact Real.zero_rpow hpos.ne'

theorem tstar_eq (Sstar : Finset (Fin (n + 1))) (j : T.Node) :
    T.tstar η v r Sstar j = max (T.tparent η v r Sstar j)
      (η j * T.tparent η v r Sstar j + (1 - η j) * T.R η v r Sstar j) := by
  by_cases hj : j = T.root
  · rw [tstar]; simp [tparent, hj]
  · rw [tstar]; simp [tparent, hj]

theorem tparent_nonneg (Sstar : Finset (Fin (n + 1))) :
    ∀ (m : ℕ) (j : T.Node), T.depth j = m → 0 ≤ T.tparent η v r Sstar j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hm
    by_cases hj : j = T.root
    · simp [tparent, hj]
    · have h1 : T.tparent η v r Sstar j = T.tstar η v r Sstar (T.parent j) := by simp [tparent, hj]
      rw [h1, tstar_eq]
      exact le_trans (ih _ (by rw [← hm]; exact T.depth_parent_lt hj) _ rfl) (le_max_left _ _)

end ProductTree

theorem core {η u s n s0 n0 : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (hs0 : 0 ≤ s0) (hz : s = 0 → n = 0) (hz0 : s0 = 0 → n0 = 0)
    (h : s ^ η * (n / s - u) ≤ s0 ^ η * (n0 / s0 - u))
    (h0 : 0 ≤ s0 ^ η * (n0 / s0 - u)) :
    n - n0 ≤ max u (η * u + (1 - η) * (n0 / s0)) * (s - s0) := by
  by_cases hR : n0 / s0 ≤ u
  · have ht : max u (η * u + (1 - η) * (n0 / s0)) = u := by
      apply max_eq_left; nlinarith
    rw [ht]
    suffices hh : n - u * s ≤ n0 - u * s0 by nlinarith
    rcases hs0.lt_or_eq with hs0p | hs0z
    · have hn0 : n0 = n0 / s0 * s0 := by field_simp
      have hpos : 0 < s0 ^ η := Real.rpow_pos_of_pos hs0p η
      have hRu : n0 / s0 = u := by
        have : 0 ≤ n0 / s0 - u := by
          by_contra hcon
          push_neg at hcon
          have := mul_neg_of_pos_of_neg hpos hcon
          linarith
        linarith
      have hn0' : n0 = u * s0 := by
        calc n0 = n0 / s0 * s0 := hn0
          _ = u * s0 := by rw [hRu]
      have hle : n - u * s ≤ 0 := by
        rcases hs.lt_or_eq with hsp | hsz
        · have hps : 0 < s ^ η := Real.rpow_pos_of_pos hsp η
          have h1 : s ^ η * (n / s - u) ≤ 0 := by rw [hRu] at h; simpa using h
          have h2 : n / s - u ≤ 0 := by
            by_contra hc
            push_neg at hc
            have := mul_pos hps hc
            linarith
          have : n = n / s * s := by field_simp
          nlinarith
        · have := hz hsz.symm
          rw [← hsz, this]; simp
      nlinarith
    · have hn0 : n0 = 0 := hz0 hs0z.symm
      rw [← hs0z, hn0]
      have hle : n - u * s ≤ 0 := by
        rcases hs.lt_or_eq with hsp | hsz
        · have hps : 0 < s ^ η := Real.rpow_pos_of_pos hsp η
          have hr : s0 ^ η * (n0 / s0 - u) ≤ 0 := by
            rw [← hs0z, hn0]; simp
            exact mul_nonneg (Real.rpow_nonneg le_rfl _) hu
          have h1 : s ^ η * (n / s - u) ≤ 0 := le_trans h hr
          have h2 : n / s - u ≤ 0 := by
            by_contra hc
            push_neg at hc
            have := mul_pos hps hc
            linarith
          have : n = n / s * s := by field_simp
          nlinarith
        · have := hz hsz.symm
          rw [← hsz, this]; simp
      linarith
  · push_neg at hR
    have hs0p : 0 < s0 := by
      rcases hs0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have := hz0 h1.symm
        rw [← h1, this] at hR
        simp at hR
        linarith
    have hRe : max u (η * u + (1 - η) * (n0 / s0)) = η * u + (1 - η) * (n0 / s0) :=
      max_eq_right (by nlinarith)
    rw [hRe]
    have hn0 : n0 = n0 / s0 * s0 := by field_simp
    generalize n0 / s0 = R at *
    have hw : 0 < R - u := by linarith
    rcases hs.lt_or_eq with hsp | hsz
    · have hY : s ^ (1 - η) * s0 ^ η ≤ (1 - η) * s + η * s0 :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) hη0 hs hs0 (by ring)
      have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs (1 - η))
      have e : s ^ η * s ^ (1 - η) = s := by
        rw [← Real.rpow_add hsp]; simp
      have e2 : s ^ η * (n / s - u) * s ^ (1 - η) = n - u * s := by
        have : n / s * s = n := by field_simp
        calc s ^ η * (n / s - u) * s ^ (1 - η) = (s ^ η * s ^ (1 - η)) * (n / s - u) := by ring
          _ = n - u * s := by rw [e]; nlinarith
      rw [e2] at h1
      have h3 : s0 ^ η * (R - u) * s ^ (1 - η) = (R - u) * (s ^ (1 - η) * s0 ^ η) := by ring
      rw [h3] at h1
      have h4 := mul_le_mul_of_nonneg_left hY hw.le
      nlinarith
    · have := hz hsz.symm
      rw [← hsz, this]
      nlinarith [mul_nonneg (mul_nonneg hη0 hw.le) hs0]

namespace ProductTree
variable {n : ℕ} (T : ProductTree n)
variable (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ)

theorem step (hη : T.StandingEta η) (hv : ∀ i, 0 < v i) (Sstar : Finset (Fin (n + 1)))
    (hA : IsAssortment Sstar) (j p : T.Node) (hj : j ≠ T.root) (hpj : T.parent j = p)
    (hP : T.IsLocalOptimal η v r p (T.tparent η v r Sstar p) (Sstar ∩ T.N p)) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) := by
  have hpl : ¬ T.IsLeaf p := by rw [← hpj]; exact nonleaf_parent T hj
  have hjc : j ∈ T.children p := (mem_children_iff T).2 ⟨hj, hpj⟩
  have htj : T.tparent η v r Sstar j = T.tstar η v r Sstar p := by simp [tparent, hj, hpj]
  have hu0 : 0 ≤ T.tparent η v r Sstar p := tparent_nonneg T η v r Sstar _ p rfl
  have htp := tstar_eq T η v r Sstar p
  have hηb : 0 ≤ η p ∧ η p ≤ 1 := by
    by_cases hpr : p = T.root
    · rw [hpr, hη.1]; norm_num
    · have := hη.2 p hpr hpl; exact ⟨this.1.le, this.2⟩
  refine ⟨Finset.inter_subset_right, fun h0 => hA (Finset.mem_inter.1 h0).1, ?_⟩
  intro S hSsub hSA
  rw [htj, htp]
  generalize hu : T.tparent η v r Sstar p = u at *
  -- modified assortment
  obtain ⟨S'', hdef⟩ : ∃ S'', S'' = ((Sstar ∩ T.N p) \ T.N j) ∪ S := ⟨_, rfl⟩
  have hNjp : T.N j ⊆ T.N p := N_sub T hpl hjc
  have hS''sub : S'' ⊆ T.N p := by
    intro i hi
    rw [hdef, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi
    rcases hi with ⟨⟨_, b⟩, _⟩ | d
    · exact b
    · exact hNjp (hSsub d)
  have hS''A : IsAssortment S'' := by
    intro h0
    rw [hdef, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at h0
    rcases h0 with ⟨⟨a, _⟩, _⟩ | d
    · exact hA a
    · exact hSA d
  have hdisj : ∀ k ∈ T.children p, k ≠ j → ∀ i, i ∈ T.N k → i ∈ T.N j → False := by
    intro k hk hkj i h1 h2
    exact hkj (child_unique T hk hjc h1 h2)
  have hS''k : ∀ k ∈ T.children p, k ≠ j → S'' ∩ T.N k = Sstar ∩ T.N k := by
    intro k hk hkj
    ext i
    simp only [hdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨(⟨⟨a, b⟩, c⟩ | d), e⟩
      · exact ⟨a, e⟩
      · exact (hdisj k hk hkj i e (hSsub d)).elim
    · rintro ⟨a, e⟩
      exact ⟨Or.inl ⟨⟨a, N_sub T hpl hk e⟩, fun hj' => hdisj k hk hkj i e hj'⟩, e⟩
  have hS''j : S'' ∩ T.N j = S ∩ T.N j := by
    ext i
    simp only [hdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨(⟨⟨a, b⟩, c⟩ | d), e⟩
      · exact (c e).elim
      · exact ⟨d, e⟩
    · rintro ⟨d, e⟩
      exact ⟨Or.inr d, e⟩
  have hVk : ∀ k ∈ T.children p, k ≠ j →
      T.V η v S'' k = T.V η v Sstar k ∧ T.R η v r S'' k = T.R η v r Sstar k :=
    fun k hk hkj => local_VR T η v r _ k rfl _ _ (hS''k k hk hkj)
  have hVj := local_VR T η v r _ j rfl S'' S hS''j
  have hsum : ∀ (F F' : T.Node → ℝ), (∀ k ∈ T.children p, k ≠ j → F' k = F k) →
      ∑ k ∈ T.children p, F' k = ∑ k ∈ T.children p, F k + (F' j - F j) := by
    intro F F' hFF
    have : ∀ k ∈ T.children p, F' k = F k + (if k = j then F' j - F j else 0) := by
      intro k hk
      by_cases hkj : k = j
      · rw [hkj]; simp
      · simp [hkj, hFF k hk hkj]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [hjc]
  set s0 := ∑ k ∈ T.children p, T.V η v Sstar k with hs0
  set n0 := ∑ k ∈ T.children p, T.V η v Sstar k * T.R η v r Sstar k with hn0
  have hs_eq : ∑ k ∈ T.children p, T.V η v S'' k = s0 + (T.V η v S j - T.V η v Sstar j) := by
    rw [hsum (fun k => T.V η v Sstar k) (fun k => T.V η v S'' k)
      (fun k hk hkj => (hVk k hk hkj).1)]
    rw [hVj.1]
  have hn_eq : ∑ k ∈ T.children p, T.V η v S'' k * T.R η v r S'' k =
      n0 + (T.V η v S j * T.R η v r S j - T.V η v Sstar j * T.R η v r Sstar j) := by
    rw [hsum (fun k => T.V η v Sstar k * T.R η v r Sstar k)
      (fun k => T.V η v S'' k * T.R η v r S'' k)
      (fun k hk hkj => by rw [(hVk k hk hkj).1, (hVk k hk hkj).2])]
    rw [hVj.1, hVj.2]
  have hnn : ∀ (S0 : Finset (Fin (n + 1))) (k : T.Node), 0 ≤ T.V η v S0 k :=
    fun S0 k => V_nonneg T η v hv S0 _ k rfl
  have hz : ∀ S0 : Finset (Fin (n + 1)), ∑ k ∈ T.children p, T.V η v S0 k = 0 →
      ∑ k ∈ T.children p, T.V η v S0 k * T.R η v r S0 k = 0 := by
    intro S0 h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn S0 k)).1 h0
    exact Finset.sum_eq_zero (fun k hk => by rw [this k hk]; simp)
  -- the hypothesis from P(p)
  have hloc := hP.2.2 S'' hS''sub hS''A
  have hloc0 := hP.2.2 ∅ (Finset.empty_subset _) (by intro h; simp at h)
  have hVp : T.V η v (Sstar ∩ T.N p) p = T.V η v Sstar p :=
    (local_VR T η v r _ p rfl _ _ (by rw [Finset.inter_assoc, Finset.inter_self])).1
  have hRp : T.R η v r (Sstar ∩ T.N p) p = T.R η v r Sstar p :=
    (local_VR T η v r _ p rfl _ _ (by rw [Finset.inter_assoc, Finset.inter_self])).2
  unfold localObj at hloc hloc0
  rw [hVp, hRp, V_nonleaf T η v Sstar hpl, R_nonleaf T η v r Sstar hpl] at hloc hloc0
  rw [V_nonleaf T η v S'' hpl, R_nonleaf T η v r S'' hpl] at hloc
  have hemp : T.V η v ∅ p * (T.R η v r ∅ p - u) = 0 := by
    rw [R_empty T η v r _ p rfl]
    by_cases hpr : p = T.root
    · have : u = 0 := by rw [← hu]; simp [tparent, hpr]
      rw [this]; simp
    · rw [V_empty T η v hη _ p rfl hpr (fun h0 => hpl ⟨0, h0.symm⟩), zero_mul]
  rw [hemp] at hloc0
  have hRS : T.R η v r Sstar p = n0 / s0 := R_nonleaf T η v r Sstar hpl
  have hs_nn : 0 ≤ ∑ k ∈ T.children p, T.V η v S'' k := Finset.sum_nonneg (fun k _ => hnn S'' k)
  have hs0_nn : 0 ≤ s0 := Finset.sum_nonneg (fun k _ => hnn Sstar k)
  have hcore := core hηb.1 hηb.2 hu0 hs_nn hs0_nn (hz S'') (hz Sstar) hloc hloc0
  rw [hs_eq, hn_eq, ← hRS] at hcore
  unfold localObj
  have hVj2 := local_VR T η v r _ j rfl (Sstar ∩ T.N j) Sstar
    (by rw [Finset.inter_assoc, Finset.inter_self])
  rw [hVj2.1, hVj2.2]
  generalize max u (η p * u + (1 - η p) * T.R η v r Sstar p) = t at hcore ⊢
  nlinarith [hcore]

theorem main (n : ℕ) (T : ProductTree n) (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ)
    (hη : T.StandingEta η) (hv : ∀ i, 0 < v i)
    (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar) (j : T.Node) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) := by
  have hA := hopt.1
  suffices H : ∀ m, ∀ j : T.Node, T.depth j = m →
      T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) from H _ j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hjm
    by_cases hj : j = T.root
    · rw [hj]
      have hpl : ¬ T.IsLeaf T.root := by
        rintro ⟨i, hi⟩; exact T.leaf_ne_root i hi
      have ht : T.tparent η v r Sstar T.root = 0 := by simp [tparent]
      have hV : ∀ S, T.V η v S T.root = 1 := by
        intro S; rw [V_nonleaf T η v S hpl, hη.1]; simp
      refine ⟨Finset.inter_subset_right, fun h0 => hA (Finset.mem_inter.1 h0).1, ?_⟩
      intro S _ hSA
      unfold localObj
      rw [ht, hV, hV]
      have hl := local_VR T η v r _ T.root rfl (Sstar ∩ T.N T.root) Sstar
        (by rw [Finset.inter_assoc, Finset.inter_self])
      rw [hl.2]
      have := hopt.2 S hSA
      linarith
    · exact step T η v r hη hv Sstar hA j (T.parent j) hj rfl
        (ih _ (by rw [← hjm]; exact T.depth_parent_lt hj) _ rfl)

end ProductTree

end DLevelNestedLogit.Assortment

open DLevelNestedLogit.Assortment DLevelNestedLogit.Assortment.ProductTree in
theorem solution (n : ℕ) (T : ProductTree n) (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ)
    (hη : T.StandingEta η) (hv : ∀ i, 0 < v i)
    (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar) (j : T.Node) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) :=
  ProductTree.main n T η v r hη hv Sstar hopt j
