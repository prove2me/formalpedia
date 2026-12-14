-- Prove2me | solution 1 for DLevelNestedLogit.Assortment.synthesis_child_nodes
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:56:23.273217+00:00
-- url     : https://prove2.me/submissions/bae8fe4a-e46f-47cf-9c22-9894ef41598c

import Mathlib
import Definitions.hex_86.hex_2a.Def_DLevelNestedLogit_Assortment_Tree
import Definitions.hex_72.hex_ec.Def_DLevelNestedLogit_Assortment_Choice
set_option autoImplicit false
namespace DLevelNestedLogit.Assortment

theorem amgm_aux {η a a0 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (ha : 0 ≤ a) (ha0 : 0 ≤ a0) :
    a ^ (1 - η) * a0 ^ η ≤ (1 - η) * a + η * a0 :=
  Real.geom_mean_le_arith_mean2_weighted (by linarith) hη0.le ha ha0 (by ring)

theorem stepDown {η u a0 N0 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hu : 0 ≤ u) (ha0 : 0 ≤ a0)
    (hN0 : a0 = 0 → N0 = 0) (hM : 0 ≤ a0 ^ η * (N0 / a0 - u))
    {a N : ℝ} (ha : 0 ≤ a) (hN : a = 0 → N = 0)
    (hH : a ^ η * (N / a - u) ≤ a0 ^ η * (N0 / a0 - u)) :
    N - max u (η * u + (1 - η) * (N0 / a0)) * a ≤
      N0 - max u (η * u + (1 - η) * (N0 / a0)) * a0 := by
  rcases ha0.eq_or_lt with h0 | h0
  · subst h0
    have hN0' := hN0 rfl
    subst hN0'
    have hmax : max u (η * u + (1 - η) * (0 / 0)) = u := by
      simp only [div_zero, mul_zero, add_zero]
      exact max_eq_left (by nlinarith)
    rw [hmax]
    rw [Real.zero_rpow hη0.ne'] at hH
    simp only [zero_mul, mul_zero, sub_zero] at hH ⊢
    rcases ha.eq_or_lt with h1 | h1
    · subst h1; simp [hN rfl]
    · have hp : 0 < a ^ η := Real.rpow_pos_of_pos h1 _
      have : N / a - u ≤ 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have h2 : N / a ≤ u := by linarith
      rw [div_le_iff₀ h1] at h2
      linarith
  · set R0 := N0 / a0 with hR0
    have hN0e : N0 = a0 * R0 := by rw [hR0]; field_simp
    have hp0 : 0 < a0 ^ η := Real.rpow_pos_of_pos h0 _
    have hρ : 0 ≤ R0 - u := by
      by_contra hc; push_neg at hc; nlinarith
    have hmax : max u (η * u + (1 - η) * R0) = η * u + (1 - η) * R0 :=
      max_eq_right (by nlinarith)
    rw [hmax, hN0e]
    rcases ha.eq_or_lt with h1 | h1
    · subst h1; rw [hN rfl]
      have := mul_nonneg (mul_nonneg h0.le hη0.le) hρ
      nlinarith
    · set q := N / a with hq
      have hNe : N = a * q := by rw [hq]; field_simp
      have hp : 0 < a ^ η := Real.rpow_pos_of_pos h1 _
      have hp1 : 0 < a ^ (1 - η) := Real.rpow_pos_of_pos h1 _
      have hprod : a ^ η * a ^ (1 - η) = a := by
        rw [← Real.rpow_add h1]; simp
      have hG := amgm_aux hη0 hη1 ha h0.le
      have h3 : a ^ η * (q - u) * a ^ (1 - η) ≤ a0 ^ η * (R0 - u) * a ^ (1 - η) :=
        mul_le_mul_of_nonneg_right hH hp1.le
      have h4 : a * (q - u) ≤ (R0 - u) * (a ^ (1 - η) * a0 ^ η) := by
        have : a ^ η * (q - u) * a ^ (1 - η) = a * (q - u) := by
          rw [mul_right_comm, hprod]
        nlinarith
      have h5 : (R0 - u) * (a ^ (1 - η) * a0 ^ η) ≤ (R0 - u) * ((1 - η) * a + η * a0) :=
        mul_le_mul_of_nonneg_left hG hρ
      rw [hNe]
      nlinarith

theorem stepUp {η u a0 N0 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hu : 0 ≤ u) (ha0 : 0 ≤ a0)
    (hN0 : a0 = 0 → N0 = 0) (hM : 0 ≤ a0 ^ η * (N0 / a0 - u))
    {a N : ℝ} (ha : 0 ≤ a) (hN : a = 0 → N = 0)
    (hE : N - max u (η * u + (1 - η) * (N0 / a0)) * a =
      N0 - max u (η * u + (1 - η) * (N0 / a0)) * a0) :
    a0 ^ η * (N0 / a0 - u) ≤ a ^ η * (N / a - u) := by
  rcases ha0.eq_or_lt with h0 | h0
  · subst h0
    have hN0' := hN0 rfl
    subst hN0'
    have hmax : max u (η * u + (1 - η) * (0 / 0)) = u := by
      simp only [div_zero, mul_zero, add_zero]
      exact max_eq_left (by nlinarith)
    rw [hmax] at hE
    simp only [Real.zero_rpow hη0.ne', zero_mul, mul_zero, sub_zero, zero_div] at hE ⊢
    rcases ha.eq_or_lt with h1 | h1
    · subst h1; simp [Real.zero_rpow hη0.ne']
    · have h2 : N / a - u = 0 := by
        have : N = u * a := by linarith
        rw [this]; field_simp; ring
      rw [h2]; simp
  · set R0 := N0 / a0 with hR0
    have hN0e : N0 = a0 * R0 := by rw [hR0]; field_simp
    have hp0 : 0 < a0 ^ η := Real.rpow_pos_of_pos h0 _
    have hρ : 0 ≤ R0 - u := by
      by_contra hc; push_neg at hc; nlinarith
    have hmax : max u (η * u + (1 - η) * R0) = η * u + (1 - η) * R0 :=
      max_eq_right (by nlinarith)
    rw [hmax, hN0e] at hE
    rcases ha.eq_or_lt with h1 | h1
    · subst h1
      rw [hN rfl] at hE
      have : R0 - u = 0 := by
        have : a0 * η * (R0 - u) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (by positivity)
        · exact h
      simp [Real.zero_rpow hη0.ne', this]
    · set q := N / a with hq
      have hNe : N = a * q := by rw [hq]; field_simp
      have hp : 0 < a ^ η := Real.rpow_pos_of_pos h1 _
      have hp1 : 0 < a ^ (1 - η) := Real.rpow_pos_of_pos h1 _
      have hprod : a ^ η * a ^ (1 - η) = a := by
        rw [← Real.rpow_add h1]; simp
      have hG := amgm_aux hη0 hη1 ha h0.le
      have h5 : (R0 - u) * (a ^ (1 - η) * a0 ^ η) ≤ (R0 - u) * ((1 - η) * a + η * a0) :=
        mul_le_mul_of_nonneg_left hG hρ
      rw [hNe] at hE
      have h6 : (R0 - u) * ((1 - η) * a + η * a0) = a * (q - u) := by nlinarith
      have h7 : a0 ^ η * (R0 - u) * a ^ (1 - η) ≤ a ^ η * (q - u) * a ^ (1 - η) := by
        have : a ^ η * (q - u) * a ^ (1 - η) = a * (q - u) := by
          rw [mul_right_comm, hprod]
        rw [this]; nlinarith
      exact le_of_mul_le_mul_right h7 hp1

open ProductTree

namespace ProductTree
variable {n : ℕ} (T : ProductTree n)

theorem mem_children {j k : T.Node} : k ∈ T.children j ↔ k ≠ T.root ∧ T.parent k = j := by
  simp [children]

theorem node_induction (P : T.Node → Prop)
    (h : ∀ j, (∀ k ∈ T.children j, P k) → P j) : ∀ j, P j := by
  have key : ∀ m, ∀ j, T.d - T.depth j = m → P j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      apply h j
      intro k hk
      have := T.depth_lt_of_mem_children hk
      exact ih _ (by omega) k rfl
  exact fun j => key _ j rfl

theorem leafIndex_leaf (i : Fin (n + 1)) (h : T.IsLeaf (T.leaf i)) :
    T.leafIndex (T.leaf i) h = i :=
  T.leaf_injective (Classical.choose_spec h)

theorem isLeaf_leaf (i : Fin (n + 1)) : T.IsLeaf (T.leaf i) := ⟨i, rfl⟩

theorem root_not_leaf : ¬ T.IsLeaf T.root := fun ⟨i, hi⟩ => T.leaf_ne_root i hi

theorem child_not_leaf {j k : T.Node} (hk : k ∈ T.children j) : ¬ T.IsLeaf j := by
  rintro ⟨i, rfl⟩
  rw [mem_children] at hk
  exact T.leaf_no_child i k hk.1 hk.2

theorem V_leaf (η : T.Node → ℝ) (v : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    T.V η v S (T.leaf i) = if i = 0 then v 0 else if i ∈ S then v i else 0 := by
  rw [V, dif_pos (T.isLeaf_leaf i), leafIndex_leaf]

theorem V_nonleaf (η : T.Node → ℝ) (v : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1))) {j : T.Node}
    (h : ¬ T.IsLeaf j) :
    T.V η v S j = (∑ k ∈ T.children j, T.V η v S k) ^ η j := by
  rw [V, dif_neg h, Finset.sum_attach (T.children j) (fun k => T.V η v S k)]

theorem R_leaf (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) :
    T.R η v r S (T.leaf i) = if i ≠ 0 ∧ i ∈ S then r i else 0 := by
  rw [R, dif_pos (T.isLeaf_leaf i), leafIndex_leaf]

theorem R_nonleaf (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1))) {j : T.Node}
    (h : ¬ T.IsLeaf j) :
    T.R η v r S j = (∑ k ∈ T.children j, T.V η v S k * T.R η v r S k) /
      (∑ k ∈ T.children j, T.V η v S k) := by
  rw [R, dif_neg h, Finset.sum_attach (T.children j) (fun k => T.V η v S k * T.R η v r S k),
    Finset.sum_attach (T.children j) (fun k => T.V η v S k)]

theorem N_leaf (i : Fin (n + 1)) : T.N (T.leaf i) = {i} := by
  rw [N, dif_pos (T.isLeaf_leaf i), leafIndex_leaf]

theorem mem_N_nonleaf {j : T.Node} (h : ¬ T.IsLeaf j) (i : Fin (n + 1)) :
    i ∈ T.N j ↔ ∃ k ∈ T.children j, i ∈ T.N k := by
  rw [N, dif_neg h]
  simp

theorem N_sub {j k : T.Node} (hk : k ∈ T.children j) : T.N k ⊆ T.N j := by
  intro i hi
  rw [mem_N_nonleaf T (T.child_not_leaf hk)]
  exact ⟨k, hk, hi⟩

theorem V_nonneg (η : T.Node → ℝ) (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin (n + 1))) : ∀ j, 0 ≤ T.V η v S j := by
  apply T.node_induction
  intro j ih
  by_cases hl : T.IsLeaf j
  · obtain ⟨i, rfl⟩ := hl
    rw [V_leaf]
    split_ifs
    · exact (hv _).le
    · exact (hv _).le
    · exact le_rfl
  · rw [V_nonleaf T η v S hl]
    exact Real.rpow_nonneg (Finset.sum_nonneg ih) _

theorem V_empty (η : T.Node → ℝ) (v : Fin (n + 1) → ℝ)
    (hη : ∀ j, j ≠ T.root → ¬ T.IsLeaf j → 0 < η j) :
    ∀ j, j ≠ T.root → j ≠ T.leaf 0 → T.V η v ∅ j = 0 := by
  apply T.node_induction
  intro j ih hr h0
  by_cases hl : T.IsLeaf j
  · obtain ⟨i, rfl⟩ := hl
    have : i ≠ 0 := fun h => h0 (by rw [h])
    rw [V_leaf]
    simp [this]
  · rw [V_nonleaf T η v ∅ hl]
    have : ∑ k ∈ T.children j, T.V η v ∅ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [mem_children] at hk
      apply ih k ((mem_children T).2 hk) hk.1
      intro hk0
      have := T.parent_leaf_zero
      rw [← hk0, hk.2] at this
      exact hr this
    rw [this]
    exact Real.zero_rpow (hη j hr hl).ne'

theorem loc (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (S S' : Finset (Fin (n + 1))) :
    ∀ j, (∀ i ∈ T.N j, (i ∈ S ↔ i ∈ S')) →
      T.V η v S j = T.V η v S' j ∧ T.R η v r S j = T.R η v r S' j := by
  apply T.node_induction
  intro j ih h
  by_cases hl : T.IsLeaf j
  · obtain ⟨i, rfl⟩ := hl
    have hi : i ∈ S ↔ i ∈ S' := h i (by simp [N_leaf])
    rw [V_leaf, V_leaf, R_leaf, R_leaf]
    simp [hi]
  · have hc : ∀ k ∈ T.children j, T.V η v S k = T.V η v S' k ∧ T.R η v r S k = T.R η v r S' k := by
      intro k hk
      exact ih k hk (fun i hi => h i (T.N_sub hk hi))
    rw [V_nonleaf T η v S hl, V_nonleaf T η v S' hl, R_nonleaf T η v r S hl,
      R_nonleaf T η v r S' hl]
    have e1 : ∑ k ∈ T.children j, T.V η v S k = ∑ k ∈ T.children j, T.V η v S' k :=
      Finset.sum_congr rfl (fun k hk => (hc k hk).1)
    have e2 : ∑ k ∈ T.children j, T.V η v S k * T.R η v r S k =
        ∑ k ∈ T.children j, T.V η v S' k * T.R η v r S' k :=
      Finset.sum_congr rfl (fun k hk => by rw [(hc k hk).1, (hc k hk).2])
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

theorem anc (i : Fin (n + 1)) : ∀ x, i ∈ T.N x →
    T.depth x ≤ T.depth (T.leaf i) ∧
      T.parent^[T.depth (T.leaf i) - T.depth x] (T.leaf i) = x := by
  apply T.node_induction
  intro x ih hx
  by_cases hl : T.IsLeaf x
  · obtain ⟨i0, rfl⟩ := hl
    rw [N_leaf] at hx
    have : i = i0 := by simpa using hx
    subst this
    simp
  · rw [mem_N_nonleaf T hl] at hx
    obtain ⟨c, hc, hic⟩ := hx
    obtain ⟨h1, h2⟩ := ih c hc hic
    rw [mem_children] at hc
    have hd := T.depth_parent c hc.1
    rw [hc.2] at hd
    refine ⟨by omega, ?_⟩
    have : T.depth (T.leaf i) - T.depth x = (T.depth (T.leaf i) - T.depth c) + 1 := by omega
    rw [this, Function.iterate_succ_apply', h2, hc.2]

theorem N_disjoint {p c c' : T.Node} (hc : c ∈ T.children p) (hc' : c' ∈ T.children p)
    (hne : c ≠ c') : Disjoint (T.N c) (T.N c') := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  obtain ⟨_, e1⟩ := T.anc i c h1
  obtain ⟨_, e2⟩ := T.anc i c' h2
  rw [mem_children] at hc hc'
  have d1 := T.depth_parent c hc.1
  have d2 := T.depth_parent c' hc'.1
  rw [hc.2] at d1
  rw [hc'.2] at d2
  have : T.depth c = T.depth c' := by omega
  rw [this] at e1
  exact hne (e1.symm.trans e2)

theorem R_empty (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) :
    ∀ j, T.R η v r ∅ j = 0 := by
  apply T.node_induction
  intro j ih
  by_cases hl : T.IsLeaf j
  · obtain ⟨i, rfl⟩ := hl
    simp [R_leaf]
  · rw [R_nonleaf T η v r ∅ hl]
    have : ∑ k ∈ T.children j, T.V η v ∅ k * T.R η v r ∅ k = 0 :=
      Finset.sum_eq_zero (fun k hk => by rw [ih k hk]; simp)
    rw [this, zero_div]

theorem aN_zero (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin (n + 1))) (j : T.Node) (h : ∑ k ∈ T.children j, T.V η v S k = 0) :
    ∑ k ∈ T.children j, T.V η v S k * T.R η v r S k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => T.V_nonneg η v hv S k)] at h
  exact Finset.sum_eq_zero (fun k hk => by rw [h k hk, zero_mul])

theorem localObj_congr (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (j : T.Node) (t : ℝ)
    (S S' : Finset (Fin (n + 1))) (h : ∀ i ∈ T.N j, (i ∈ S ↔ i ∈ S')) :
    T.localObj η v r j t S = T.localObj η v r j t S' := by
  have := T.loc η v r S S' j h
  unfold localObj
  rw [this.1, this.2]

theorem localObj_nonleaf (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) {j : T.Node}
    (hl : ¬ T.IsLeaf j) (t : ℝ) (S : Finset (Fin (n + 1))) :
    T.localObj η v r j t S = (∑ k ∈ T.children j, T.V η v S k) ^ η j *
      ((∑ k ∈ T.children j, T.V η v S k * T.R η v r S k) /
        (∑ k ∈ T.children j, T.V η v S k) - t) := by
  unfold localObj
  rw [V_nonleaf T η v S hl, R_nonleaf T η v r S hl]

theorem sum_localObj (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (j : T.Node) (t : ℝ)
    (S : Finset (Fin (n + 1))) :
    ∑ k ∈ T.children j, T.localObj η v r k t S =
      (∑ k ∈ T.children j, T.V η v S k * T.R η v r S k) -
        t * (∑ k ∈ T.children j, T.V η v S k) := by
  simp only [localObj, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros; ring

theorem swap_sum (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) {p c : T.Node}
    (hc : c ∈ T.children p) (t : ℝ) (Sb S : Finset (Fin (n + 1))) (hS : S ⊆ T.N c) :
    ∑ k ∈ T.children p, T.localObj η v r k t ((Sb \ T.N c) ∪ S) -
      ∑ k ∈ T.children p, T.localObj η v r k t Sb =
    T.localObj η v r c t S - T.localObj η v r c t Sb := by
  rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ (fun k => T.localObj η v r k t Sb) hc]
  have e1 : T.localObj η v r c t ((Sb \ T.N c) ∪ S) = T.localObj η v r c t S := by
    apply T.localObj_congr
    intro i hi
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact absurd hi h
      · exact h
    · intro h; exact Or.inr h
  have e2 : ∑ k ∈ (T.children p).erase c, T.localObj η v r k t ((Sb \ T.N c) ∪ S) =
      ∑ k ∈ (T.children p).erase c, T.localObj η v r k t Sb := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_erase] at hk
    have hd := T.N_disjoint hc hk.2 (Ne.symm hk.1)
    apply T.localObj_congr
    intro i hi
    have h1 : i ∉ T.N c := fun h => Finset.disjoint_left.mp hd h hi
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact absurd (hS h) h1
    · intro h; exact Or.inl ⟨h, h1⟩
  rw [e1, e2]; ring

theorem tstar_nonroot (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (Sstar : Finset (Fin (n + 1)))
    {j : T.Node} (hj : j ≠ T.root) :
    T.tstar η v r Sstar j = max (T.tstar η v r Sstar (T.parent j))
      (η j * T.tstar η v r Sstar (T.parent j) + (1 - η j) * T.R η v r Sstar j) := by
  rw [tstar, dif_neg hj]

theorem tstar_root (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (Sstar : Finset (Fin (n + 1)))
    (hη : T.StandingEta η) :
    T.tstar η v r Sstar T.root = max 0 (T.R η v r Sstar T.root) := by
  rw [tstar, dif_pos rfl, hη.1]; simp

theorem tparent_nonroot (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (Sstar : Finset (Fin (n + 1)))
    {j : T.Node} (hj : j ≠ T.root) :
    T.tparent η v r Sstar j = T.tstar η v r Sstar (T.parent j) := by
  rw [tparent, if_neg hj]

theorem tstar_nonneg (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (Sstar : Finset (Fin (n + 1)))
    (hη : T.StandingEta η) : ∀ j, 0 ≤ T.tstar η v r Sstar j := by
  have key : ∀ m, ∀ j, T.depth j = m → 0 ≤ T.tstar η v r Sstar j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      by_cases hr : j = T.root
      · subst hr; rw [tstar_root T η v r Sstar hη]; exact le_max_left _ _
      · rw [tstar_nonroot T η v r Sstar hr]
        have := T.depth_parent j hr
        refine le_trans ?_ (le_max_left _ _)
        exact ih _ (by omega) _ rfl
  exact fun j => key _ j rfl

theorem Vsum_root_pos (η : T.Node → ℝ) (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i)
    (S : Finset (Fin (n + 1))) : 0 < ∑ k ∈ T.children T.root, T.V η v S k := by
  have h0 : T.leaf 0 ∈ T.children T.root := by
    rw [mem_children]; exact ⟨T.leaf_ne_root 0, T.parent_leaf_zero⟩
  have := Finset.single_le_sum (f := fun k => T.V η v S k) (fun k _ => T.V_nonneg η v hv S k) h0
  have h1 : T.V η v S (T.leaf 0) = v 0 := by rw [V_leaf]; simp
  rw [h1] at this
  exact lt_of_lt_of_le (hv 0) this

theorem P_root (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η)
    (hv : ∀ i, 0 < v i) (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar)
    {j : T.Node} (hj : j ∈ T.children T.root) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) := by
  obtain ⟨hjr, hjp⟩ := (mem_children T).1 hj
  have hZ : 0 ≤ T.R η v r Sstar T.root := by
    have := hopt.2 ∅ (by simp [IsAssortment])
    rwa [T.R_empty η v r] at this
  have hu : T.tparent η v r Sstar j = T.R η v r Sstar T.root := by
    rw [tparent_nonroot T η v r Sstar hjr, hjp, tstar_root T η v r Sstar hη]
    exact max_eq_right hZ
  rw [hu]
  have hpos := T.Vsum_root_pos η v hv
  refine ⟨Finset.inter_subset_right, ?_, ?_⟩
  · intro h; exact hopt.1 (Finset.mem_of_mem_inter_left h)
  · intro S hS hSa
    have hSb : IsAssortment ((Sstar \ T.N j) ∪ S) := by
      unfold IsAssortment at *
      simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
      exact ⟨fun h => hopt.1 h.1, hSa⟩
    have h1 := hopt.2 _ hSb
    rw [T.R_nonleaf η v r _ T.root_not_leaf, div_le_iff₀ (hpos _)] at h1
    have h2 : T.R η v r Sstar T.root * (∑ k ∈ T.children T.root, T.V η v Sstar k) =
        ∑ k ∈ T.children T.root, T.V η v Sstar k * T.R η v r Sstar k := by
      rw [T.R_nonleaf η v r _ T.root_not_leaf]
      exact div_mul_cancel₀ _ (hpos _).ne'
    have e1 := T.sum_localObj η v r T.root (T.R η v r Sstar T.root) ((Sstar \ T.N j) ∪ S)
    have e2 := T.sum_localObj η v r T.root (T.R η v r Sstar T.root) Sstar
    have e3 := T.swap_sum η v r hj (T.R η v r Sstar T.root) Sstar S hS
    have e4 := T.localObj_congr η v r j (T.R η v r Sstar T.root) (Sstar ∩ T.N j) Sstar
      (fun i hi => by simp [hi])
    rw [e4]
    nlinarith

theorem P_child (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η)
    (hv : ∀ i, 0 < v i) (Sstar : Finset (Fin (n + 1))) (hA : IsAssortment Sstar)
    {p c : T.Node} (hp : p ≠ T.root) (hc : c ∈ T.children p)
    (hP : T.IsLocalOptimal η v r p (T.tparent η v r Sstar p) (Sstar ∩ T.N p)) :
    T.IsLocalOptimal η v r c (T.tparent η v r Sstar c) (Sstar ∩ T.N c) := by
  obtain ⟨hcr, hcp⟩ := (mem_children T).1 hc
  have hl : ¬ T.IsLeaf p := T.child_not_leaf hc
  have hηp := hη.2 p hp hl
  have hu : T.tparent η v r Sstar p = T.tstar η v r Sstar (T.parent p) :=
    tparent_nonroot T η v r Sstar hp
  have hu0 : 0 ≤ T.tparent η v r Sstar p := by
    rw [hu]; exact tstar_nonneg T η v r Sstar hη _
  have hRp : T.R η v r Sstar p = (∑ k ∈ T.children p, T.V η v (Sstar ∩ T.N p) k *
      T.R η v r (Sstar ∩ T.N p) k) / (∑ k ∈ T.children p, T.V η v (Sstar ∩ T.N p) k) := by
    rw [← R_nonleaf T η v r (Sstar ∩ T.N p) hl]
    exact (T.loc η v r Sstar (Sstar ∩ T.N p) p (fun i hi => by simp [hi])).2
  have ht : T.tparent η v r Sstar c = max (T.tparent η v r Sstar p)
      (η p * T.tparent η v r Sstar p + (1 - η p) *
        ((∑ k ∈ T.children p, T.V η v (Sstar ∩ T.N p) k * T.R η v r (Sstar ∩ T.N p) k) /
          (∑ k ∈ T.children p, T.V η v (Sstar ∩ T.N p) k))) := by
    rw [tparent_nonroot T η v r Sstar hcr, hcp, tstar_nonroot T η v r Sstar hp, hRp, hu]
  generalize T.tparent η v r Sstar p = u at *
  generalize hSb : Sstar ∩ T.N p = Sb at *
  have hne : p ≠ T.leaf 0 := fun h => hl (by rw [h]; exact T.isLeaf_leaf 0)
  have hM : 0 ≤ (∑ k ∈ T.children p, T.V η v Sb k) ^ η p *
      ((∑ k ∈ T.children p, T.V η v Sb k * T.R η v r Sb k) /
        (∑ k ∈ T.children p, T.V η v Sb k) - u) := by
    have h0 := hP.2.2 ∅ (Finset.empty_subset _) (by simp [IsAssortment])
    have hV0 : T.localObj η v r p u ∅ = 0 := by
      unfold localObj
      rw [V_empty T η v (fun j hj hlj => (hη.2 j hj hlj).1) p hp hne, zero_mul]
    rw [hV0, localObj_nonleaf T η v r hl] at h0
    exact h0
  have hSbsub : Sb ⊆ T.N p := by rw [← hSb]; exact Finset.inter_subset_right
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.inter_subset_right
  · intro h; exact hA (Finset.mem_of_mem_inter_left h)
  · intro S hS hSa
    have hS'sub : (Sb \ T.N c) ∪ S ⊆ T.N p :=
      Finset.union_subset (Finset.sdiff_subset.trans hSbsub) (hS.trans (T.N_sub hc))
    have hS'a : IsAssortment ((Sb \ T.N c) ∪ S) := by
      have h0 : (0 : Fin (n + 1)) ∉ Sb := by
        rw [← hSb]; intro h; exact hA (Finset.mem_of_mem_inter_left h)
      unfold IsAssortment at *
      simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
      exact ⟨fun h => h0 h.1, hSa⟩
    have hle := hP.2.2 _ hS'sub hS'a
    rw [localObj_nonleaf T η v r hl, localObj_nonleaf T η v r hl] at hle
    have hstep := stepDown hηp.1 hηp.2 hu0 (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv Sb k))
      (T.aN_zero η v r hv Sb p) hM
      (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv ((Sb \ T.N c) ∪ S) k))
      (T.aN_zero η v r hv _ p) hle
    rw [← ht] at hstep
    have e1 := T.sum_localObj η v r p (T.tparent η v r Sstar c) ((Sb \ T.N c) ∪ S)
    have e2 := T.sum_localObj η v r p (T.tparent η v r Sstar c) Sb
    have e3 := T.swap_sum η v r hc (T.tparent η v r Sstar c) Sb S hS
    have e4 := T.localObj_congr η v r c (T.tparent η v r Sstar c) (Sstar ∩ T.N c) Sb
      (fun i hi => by
        have := T.N_sub hc hi
        rw [← hSb]; simp [hi, this])
    rw [e4]
    linarith

theorem P_all (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η)
    (hv : ∀ i, 0 < v i) (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar) :
    ∀ j, j ≠ T.root → T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) := by
  have key : ∀ m, ∀ j, T.depth j = m → j ≠ T.root →
      T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) (Sstar ∩ T.N j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj hjr
      have hjc : j ∈ T.children (T.parent j) := (mem_children T).2 ⟨hjr, rfl⟩
      by_cases hp : T.parent j = T.root
      · rw [hp] at hjc
        exact T.P_root η v r hη hv Sstar hopt hjc
      · have := T.depth_parent j hjr
        exact T.P_child η v r hη hv Sstar hopt.1 hp hjc (ih _ (by omega) _ rfl hp)
  exact fun j hj => key _ j rfl hj

theorem tparent_root_child (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η)
    (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar)
    {j : T.Node} (hj : j ∈ T.children T.root) :
    T.tparent η v r Sstar j = T.R η v r Sstar T.root := by
  obtain ⟨hjr, hjp⟩ := (mem_children T).1 hj
  have hZ : 0 ≤ T.R η v r Sstar T.root := by
    have := hopt.2 ∅ (by simp [IsAssortment])
    rwa [T.R_empty η v r] at this
  rw [tparent_nonroot T η v r Sstar hjr, hjp, tstar_root T η v r Sstar hη]
  exact max_eq_right hZ

theorem localObj_leaf (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : i ≠ 0)
    (t : ℝ) (S : Finset (Fin (n + 1))) :
    T.localObj η v r (T.leaf i) t S = if i ∈ S then v i * (r i - t) else 0 := by
  unfold localObj
  rw [V_leaf, R_leaf]
  by_cases h : i ∈ S <;> simp [hi, h]

theorem Q_all (η : T.Node → ℝ) (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η)
    (hv : ∀ i, 0 < v i) (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar) :
    ∀ j, j ≠ T.root → T.IsLocalOptimal η v r j (T.tparent η v r Sstar j)
      ((Finset.univ.filter (fun l : Fin (n + 1) => l ≠ 0 ∧
        T.tparent η v r Sstar (T.leaf l) ≤ r l)) ∩ T.N j) := by
  set Sh := (Finset.univ.filter (fun l : Fin (n + 1) => l ≠ 0 ∧
        T.tparent η v r Sstar (T.leaf l) ≤ r l)) with hSh
  have hP := T.P_all η v r hη hv Sstar hopt
  have h0Sh : (0 : Fin (n + 1)) ∉ Sh := by simp [hSh]
  apply T.node_induction
  intro j ih hjr
  by_cases hl : T.IsLeaf j
  · obtain ⟨i, rfl⟩ := hl
    refine ⟨Finset.inter_subset_right, fun h => h0Sh (Finset.mem_of_mem_inter_left h), ?_⟩
    intro S hS hSa
    by_cases hi0 : i = 0
    · subst hi0
      have e1 : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have := hS hx
        rw [N_leaf] at this
        have hx0 : x = 0 := by simpa using this
        subst hx0
        exact hSa hx
      have e2 : Sh ∩ T.N (T.leaf 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [N_leaf] at hx
        have hx0 : x = 0 := by simpa using (Finset.mem_inter.1 hx).2
        subst hx0
        exact h0Sh (Finset.mem_inter.1 hx).1
      rw [e1, e2]
    · rw [localObj_leaf T η v r i hi0, localObj_leaf T η v r i hi0]
      have hmem : (i ∈ Sh ∩ T.N (T.leaf i)) ↔ T.tparent η v r Sstar (T.leaf i) ≤ r i := by
        simp [hSh, N_leaf, hi0]
      rw [if_congr hmem rfl rfl]
      by_cases hh : T.tparent η v r Sstar (T.leaf i) ≤ r i
      · rw [if_pos hh]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hv i).le (by linarith)
      · rw [if_neg hh]
        split_ifs
        · exact mul_nonpos_of_nonneg_of_nonpos (hv i).le (by linarith [not_le.1 hh])
        · exact le_rfl
  · have hηp := hη.2 j hjr hl
    have hu : T.tparent η v r Sstar j = T.tstar η v r Sstar (T.parent j) :=
      tparent_nonroot T η v r Sstar hjr
    have hu0 : 0 ≤ T.tparent η v r Sstar j := by
      rw [hu]; exact tstar_nonneg T η v r Sstar hη _
    have hRp : T.R η v r Sstar j = (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k *
        T.R η v r (Sstar ∩ T.N j) k) / (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) := by
      rw [← R_nonleaf T η v r (Sstar ∩ T.N j) hl]
      exact (T.loc η v r Sstar (Sstar ∩ T.N j) j (fun i hi => by simp [hi])).2
    have ht : T.tstar η v r Sstar j = max (T.tparent η v r Sstar j)
        (η j * T.tparent η v r Sstar j + (1 - η j) *
          ((∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k *
              T.R η v r (Sstar ∩ T.N j) k) /
            (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k))) := by
      rw [tstar_nonroot T η v r Sstar hjr, hRp, hu]
    have hPj := hP j hjr
    have hne : j ≠ T.leaf 0 := fun h => hl (by rw [h]; exact T.isLeaf_leaf 0)
    have hM : 0 ≤ (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) ^ η j *
        ((∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k * T.R η v r (Sstar ∩ T.N j) k) /
          (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) - T.tparent η v r Sstar j) := by
      have h0 := hPj.2.2 ∅ (Finset.empty_subset _) (by simp [IsAssortment])
      have hV0 : T.localObj η v r j (T.tparent η v r Sstar j) ∅ = 0 := by
        unfold localObj
        rw [V_empty T η v (fun j hj hlj => (hη.2 j hj hlj).1) j hjr hne, zero_mul]
      rw [hV0, localObj_nonleaf T η v r hl] at h0
      exact h0
    have hkeq : ∀ k ∈ T.children j, T.localObj η v r k (T.tstar η v r Sstar j) (Sh ∩ T.N j) =
        T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N j) := by
      intro k hk
      obtain ⟨hkr, hkp⟩ := (mem_children T).1 hk
      have htk : T.tparent η v r Sstar k = T.tstar η v r Sstar j := by
        rw [tparent_nonroot T η v r Sstar hkr, hkp]
      have hPk := hP k hkr
      have hQk := ih k hk hkr
      rw [htk] at hPk hQk
      have hsub : T.N k ⊆ T.N j := T.N_sub hk
      calc T.localObj η v r k (T.tstar η v r Sstar j) (Sh ∩ T.N j)
          = T.localObj η v r k (T.tstar η v r Sstar j) (Sh ∩ T.N k) :=
            T.localObj_congr η v r k _ _ _ (fun i hi => by simp [hi, hsub hi])
        _ = T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N k) :=
            le_antisymm (hPk.2.2 _ hQk.1 hQk.2.1) (hQk.2.2 _ hPk.1 hPk.2.1)
        _ = T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N j) :=
            T.localObj_congr η v r k _ _ _ (fun i hi => by simp [hi, hsub hi])
    have hsum := Finset.sum_congr rfl hkeq
    rw [T.sum_localObj, T.sum_localObj] at hsum
    have hstep := stepUp hηp.1 hηp.2 hu0
      (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv (Sstar ∩ T.N j) k))
      (T.aN_zero η v r hv (Sstar ∩ T.N j) j) hM
      (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv (Sh ∩ T.N j) k))
      (T.aN_zero η v r hv (Sh ∩ T.N j) j) (by rw [← ht]; linarith)
    refine ⟨Finset.inter_subset_right, fun h => h0Sh (Finset.mem_of_mem_inter_left h), ?_⟩
    intro S hS hSa
    refine le_trans (hPj.2.2 S hS hSa) ?_
    rw [localObj_nonleaf T η v r hl, localObj_nonleaf T η v r hl]
    exact hstep

theorem main (n : ℕ) (T : ProductTree n) (η : T.Node → ℝ)
    (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η) (hv : ∀ i, 0 < v i)
    (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar)
    (j : T.Node) (hj : ¬ T.IsLeaf j) (Shat : T.Node → Finset (Fin (n + 1)))
    (hShat : ∀ k ∈ T.children j, T.IsLocalOptimal η v r k (T.tparent η v r Sstar k) (Shat k)) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) ((T.children j).biUnion Shat) := by
  set U := (T.children j).biUnion Shat with hU
  have hP := T.P_all η v r hη hv Sstar hopt
  have hUsub : U ⊆ T.N j := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 hi
    exact T.N_sub hk ((hShat k hk).1 hik)
  have h0U : (0 : Fin (n + 1)) ∉ U := by
    intro h
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 h
    exact (hShat k hk).2.1 hik
  have hUk : ∀ k ∈ T.children j, ∀ i ∈ T.N k, (i ∈ U ↔ i ∈ Shat k) := by
    intro k hk i hi
    constructor
    · intro h
      obtain ⟨k', hk', hik'⟩ := Finset.mem_biUnion.1 h
      by_cases hkk : k' = k
      · subst hkk; exact hik'
      · exact absurd hi (fun h2 => Finset.disjoint_left.mp (T.N_disjoint hk' hk hkk)
          ((hShat k' hk').1 hik') h2)
    · intro h; exact Finset.mem_biUnion.2 ⟨k, hk, h⟩
  by_cases hjr : j = T.root
  · subst hjr
    refine ⟨hUsub, h0U, ?_⟩
    have hpos := T.Vsum_root_pos η v hv
    set Z := T.R η v r Sstar T.root with hZ
    have hkeq : ∀ k ∈ T.children T.root, T.localObj η v r k Z U = T.localObj η v r k Z Sstar := by
      intro k hk
      obtain ⟨hkr, hkp⟩ := (mem_children T).1 hk
      have htk := T.tparent_root_child η v r hη Sstar hopt hk
      have hPk := hP k hkr
      have hQk := hShat k hk
      rw [htk] at hPk hQk
      calc T.localObj η v r k Z U = T.localObj η v r k Z (Shat k) :=
            T.localObj_congr η v r k _ _ _ (hUk k hk)
        _ = T.localObj η v r k Z (Sstar ∩ T.N k) :=
            le_antisymm (hPk.2.2 _ hQk.1 hQk.2.1) (hQk.2.2 _ hPk.1 hPk.2.1)
        _ = T.localObj η v r k Z Sstar :=
            T.localObj_congr η v r k _ _ _ (fun i hi => by simp [hi])
    have hsum := Finset.sum_congr rfl hkeq
    rw [T.sum_localObj, T.sum_localObj] at hsum
    have h2 : Z * (∑ k ∈ T.children T.root, T.V η v Sstar k) =
        ∑ k ∈ T.children T.root, T.V η v Sstar k * T.R η v r Sstar k := by
      rw [hZ, T.R_nonleaf η v r _ T.root_not_leaf]
      exact div_mul_cancel₀ _ (hpos _).ne'
    have h3 : Z = T.R η v r U T.root := by
      rw [T.R_nonleaf η v r _ T.root_not_leaf, eq_div_iff (hpos _).ne']
      linarith
    intro S hS hSa
    have htp : T.tparent η v r Sstar T.root = 0 := by simp [tparent]
    rw [htp]
    unfold localObj
    rw [V_nonleaf T η v S T.root_not_leaf, V_nonleaf T η v U T.root_not_leaf, hη.1]
    simp only [Real.rpow_zero, one_mul, sub_zero]
    rw [← h3]
    exact hopt.2 S hSa
  · have hηp := hη.2 j hjr hj
    have hu : T.tparent η v r Sstar j = T.tstar η v r Sstar (T.parent j) :=
      tparent_nonroot T η v r Sstar hjr
    have hu0 : 0 ≤ T.tparent η v r Sstar j := by
      rw [hu]; exact tstar_nonneg T η v r Sstar hη _
    have hRp : T.R η v r Sstar j = (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k *
        T.R η v r (Sstar ∩ T.N j) k) / (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) := by
      rw [← R_nonleaf T η v r (Sstar ∩ T.N j) hj]
      exact (T.loc η v r Sstar (Sstar ∩ T.N j) j (fun i hi => by simp [hi])).2
    have ht : T.tstar η v r Sstar j = max (T.tparent η v r Sstar j)
        (η j * T.tparent η v r Sstar j + (1 - η j) *
          ((∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k *
              T.R η v r (Sstar ∩ T.N j) k) /
            (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k))) := by
      rw [tstar_nonroot T η v r Sstar hjr, hRp, hu]
    have hPj := hP j hjr
    have hne : j ≠ T.leaf 0 := fun h => hj (by rw [h]; exact T.isLeaf_leaf 0)
    have hM : 0 ≤ (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) ^ η j *
        ((∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k * T.R η v r (Sstar ∩ T.N j) k) /
          (∑ k ∈ T.children j, T.V η v (Sstar ∩ T.N j) k) - T.tparent η v r Sstar j) := by
      have h0 := hPj.2.2 ∅ (Finset.empty_subset _) (by simp [IsAssortment])
      have hV0 : T.localObj η v r j (T.tparent η v r Sstar j) ∅ = 0 := by
        unfold localObj
        rw [V_empty T η v (fun j hj hlj => (hη.2 j hj hlj).1) j hjr hne, zero_mul]
      rw [hV0, localObj_nonleaf T η v r hj] at h0
      exact h0
    have hkeq : ∀ k ∈ T.children j, T.localObj η v r k (T.tstar η v r Sstar j) U =
        T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N j) := by
      intro k hk
      obtain ⟨hkr, hkp⟩ := (mem_children T).1 hk
      have htk : T.tparent η v r Sstar k = T.tstar η v r Sstar j := by
        rw [tparent_nonroot T η v r Sstar hkr, hkp]
      have hPk := hP k hkr
      have hQk := hShat k hk
      rw [htk] at hPk hQk
      have hsub : T.N k ⊆ T.N j := T.N_sub hk
      calc T.localObj η v r k (T.tstar η v r Sstar j) U
          = T.localObj η v r k (T.tstar η v r Sstar j) (Shat k) :=
            T.localObj_congr η v r k _ _ _ (hUk k hk)
        _ = T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N k) :=
            le_antisymm (hPk.2.2 _ hQk.1 hQk.2.1) (hQk.2.2 _ hPk.1 hPk.2.1)
        _ = T.localObj η v r k (T.tstar η v r Sstar j) (Sstar ∩ T.N j) :=
            T.localObj_congr η v r k _ _ _ (fun i hi => by simp [hi, hsub hi])
    have hsum := Finset.sum_congr rfl hkeq
    rw [T.sum_localObj, T.sum_localObj] at hsum
    have hstep := stepUp hηp.1 hηp.2 hu0
      (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv (Sstar ∩ T.N j) k))
      (T.aN_zero η v r hv (Sstar ∩ T.N j) j) hM
      (Finset.sum_nonneg (fun k _ => T.V_nonneg η v hv U k))
      (T.aN_zero η v r hv U j) (by rw [← ht]; linarith)
    refine ⟨hUsub, h0U, ?_⟩
    intro S hS hSa
    refine le_trans (hPj.2.2 S hS hSa) ?_
    rw [localObj_nonleaf T η v r hj, localObj_nonleaf T η v r hj]
    exact hstep

end ProductTree

end DLevelNestedLogit.Assortment

theorem solution (n : ℕ) (T : DLevelNestedLogit.Assortment.ProductTree n) (η : T.Node → ℝ)
    (v r : Fin (n + 1) → ℝ) (hη : T.StandingEta η) (hv : ∀ i, 0 < v i)
    (Sstar : Finset (Fin (n + 1))) (hopt : T.IsOptimalAssortment η v r Sstar)
    (j : T.Node) (hj : ¬ T.IsLeaf j) (Shat : T.Node → Finset (Fin (n + 1)))
    (hShat : ∀ k ∈ T.children j, T.IsLocalOptimal η v r k (T.tparent η v r Sstar k) (Shat k)) :
    T.IsLocalOptimal η v r j (T.tparent η v r Sstar j) ((T.children j).biUnion Shat) :=
  DLevelNestedLogit.Assortment.ProductTree.main n T η v r hη hv Sstar hopt j hj Shat hShat
