-- Prove2me | Definitions.hex_c3.hex_ff.Def_IMCEPTAS_MathC1
-- name    : IMCEPTAS_MathC1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:42:42.102901+00:00
-- url     : https://prove2.me/theorems/c3ffc812-ceec-4b03-96fa-352666fe3de7
-- title:
--   EPTAS for interval Max-Cut: correctness of the reconstruction
-- statement:
--   Correctness of the reconstruction of Section 5 (based on Lemmas 5.1 and 5.2 of the source).
--
--   Given counts $y_g$ for the groups and sizes $t_C$ for the cells that are consistent with the tables at every cell (each table entry is attained by its local value plus the two children's terms), the set $S$ that takes the first $y_g$ vertices of every group satisfies
--   $$S \subseteq V_{\mathrm{root}},\quad S \text{ is allowed},\quad |S| = t_1,\quad \mathrm{cut}_H(S) = F_{\mathrm{root}}(t_1).$$
--   The proof is a downward induction over the cells using the decomposition of the value of a set into the local term and the two child blocks.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core
import Theorems.hex_89.hex_82.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_5
import Theorems.hex_e8.hex_4b.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_7
import Theorems.hex_fe.hex_46.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_9

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MC1

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ} (P : Setup n)

theorem mem_groupOf {u v : Fin n} : u ∈ groupOf P v ↔ ¬ Rejected P u ∧ key P u = key P v := by
  simp [groupOf]

theorem self_mem_groupOf {v : Fin n} (hv : ¬ Rejected P v) : v ∈ groupOf P v :=
  (mem_groupOf P).2 ⟨hv, rfl⟩

theorem groupOf_eq {u v : Fin n} (h : u ∈ groupOf P v) : groupOf P u = groupOf P v := by
  ext w; rw [mem_groupOf, mem_groupOf, ((mem_groupOf P).1 h).2]

theorem key_eq_of_mem {u v : Fin n} (h : u ∈ groupOf P v) :
    anchor P u = anchor P v ∧ scale P u = scale P v ∧ A P u = A P v ∧ B P u = B P v := by
  have := ((mem_groupOf P).1 h).2
  simp only [key, Prod.mk.injEq] at this
  exact this

theorem rej_of_mem {u v : Fin n} (h : u ∈ groupOf P v) : ¬ Rejected P u := ((mem_groupOf P).1 h).1

theorem mem_groups {g : Fin n} : g ∈ groups P ↔ IsGroupRep P g := by simp [groups]

theorem groups_rej {g : Fin n} (hg : g ∈ groups P) : ¬ Rejected P g := ((mem_groups P).1 hg).1

theorem groups_self {g : Fin n} (hg : g ∈ groups P) : g ∈ groupOf P g :=
  self_mem_groupOf P (groups_rej P hg)

theorem rep_eq_self {g : Fin n} (hg : g ∈ groups P) : rep P g = g := by
  have hne : (groupOf P g).Nonempty := ⟨g, groups_self P hg⟩
  unfold rep; rw [dif_pos hne]
  exact le_antisymm (Finset.min'_le _ _ (groups_self P hg))
    (Finset.le_min' _ _ _ (fun u hu => ((mem_groups P).1 hg).2 u hu))

theorem rep_mem {v : Fin n} (hv : ¬ Rejected P v) :
    rep P v ∈ groupOf P v ∧ rep P v ∈ groups P ∧ groupOf P (rep P v) = groupOf P v := by
  have hne : (groupOf P v).Nonempty := ⟨v, self_mem_groupOf P hv⟩
  have h1 : rep P v ∈ groupOf P v := by unfold rep; rw [dif_pos hne]; exact Finset.min'_mem _ _
  have h3 := groupOf_eq P h1
  refine ⟨h1, ?_, h3⟩
  rw [mem_groups]
  refine ⟨rej_of_mem P h1, fun u hu => ?_⟩
  rw [h3] at hu
  unfold rep; rw [dif_pos hne]; exact Finset.min'_le _ _ hu

theorem mem_group_rep {v : Fin n} (hv : ¬ Rejected P v) : v ∈ groupOf P (rep P v) := by
  rw [(rep_mem P hv).2.2]; exact self_mem_groupOf P hv

theorem min'_congr {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    s.min' hs = t.min' ht := by subst h; rfl

theorem rep_eq_min {v : Fin n} (hv : ¬ Rejected P v) :
    rep P v = (groupOf P v).min' ⟨v, self_mem_groupOf P hv⟩ := by
  unfold rep; rw [dif_pos ⟨v, self_mem_groupOf P hv⟩]

theorem rep_of_mem {g v : Fin n} (hg : g ∈ groups P) (hv : v ∈ groupOf P g) : rep P v = g := by
  have e : groupOf P v = groupOf P g := groupOf_eq P hv
  have h2 := rep_eq_self P hg
  rw [rep_eq_min P (groups_rej P hg)] at h2
  rw [rep_eq_min P (rej_of_mem P hv)]
  exact (min'_congr _ _ e).trans h2

theorem groups_disj {g g' : Fin n} (hg : g ∈ groups P) (hg' : g' ∈ groups P) (h : g ≠ g') :
    Disjoint (groupOf P g) (groupOf P g') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact h ((rep_of_mem P hg hw).symm.trans (rep_of_mem P hg' hw'))

theorem gsize_eq (g : Fin n) : gsize P g = (groupOf P g).card := rfl

theorem H_adj_iff {u v : Fin n} : (H P).Adj u v ↔
    u ≠ v ∧ ¬ Rejected P u ∧ ¬ Rejected P v ∧ max (A P u) (A P v) ≤ min (B P u) (B P v) :=
  Iff.rfl

theorem adj_group {g u v : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P)
    (hv : v ∉ groupOf P g) : (H P).Adj v u ↔ (H P).Adj v g := by
  have hk := key_eq_of_mem P hu
  have hvu : v ≠ u := by rintro rfl; exact hv hu
  have hvg : v ≠ g := by rintro rfl; exact hv (groups_self P hg)
  simp only [H_adj_iff, hk.2.2.1, hk.2.2.2]
  constructor
  · rintro ⟨_, h1, _, h3⟩; exact ⟨hvg, h1, groups_rej P hg, h3⟩
  · rintro ⟨_, h1, _, h3⟩; exact ⟨hvu, h1, rej_of_mem P hu, h3⟩

theorem adj_rejected_left {u v : Fin n} (h : Rejected P u) : ¬ (H P).Adj u v :=
  fun h' => h'.2.1 h

theorem adj_rejected_right {u v : Fin n} (h : Rejected P v) : ¬ (H P).Adj u v :=
  fun h' => h'.2.2.1 h

theorem zero_mem_Dset (γ : ℝ) (g : Fin n) : 0 ∈ Dset P γ g := by
  simp [Dset]

theorem le_of_mem_Dset {γ : ℝ} {g : Fin n} {x : ℕ} (h : x ∈ Dset P γ g) : x ≤ gsize P g := by
  simp only [Dset, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at h
  omega

theorem insub_le {X a : ℕ} (h : InSubtree X a) : X ≤ a := by
  obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _

theorem insub_rfl (C : ℕ) : InSubtree C C := ⟨0, by simp⟩

theorem insub_trans {X Y Z : ℕ} (h1 : InSubtree X Y) (h2 : InSubtree Y Z) : InSubtree X Z := by
  obtain ⟨k, rfl⟩ := h1; obtain ⟨l, rfl⟩ := h2
  exact ⟨l + k, by rw [pow_add, Nat.div_div_eq_div_mul]⟩

theorem div_pow_shift {a k k' : ℕ} (h : k ≤ k') : a / 2 ^ k' = a / 2 ^ k / 2 ^ (k' - k) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]

theorem div_two_pow_le {m d : ℕ} (hd : 1 ≤ d) : m / 2 ^ d ≤ m / 2 := by
  apply Nat.div_le_div_left _ (by norm_num)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd

theorem insub_child {C a : ℕ} :
    InSubtree C a ↔ a = C ∨ InSubtree (2 * C) a ∨ InSubtree (2 * C + 1) a := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => left; simpa using hk
    | succ k =>
      right
      have e : a / 2 ^ (k + 1) = a / 2 ^ k / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [e] at hk
      have : a / 2 ^ k = 2 * C ∨ a / 2 ^ k = 2 * C + 1 := by omega
      rcases this with h | h
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, h⟩
  · rintro (rfl | h | h)
    · exact insub_rfl _
    · exact insub_trans ⟨1, by rw [pow_one]; omega⟩ h
    · exact insub_trans ⟨1, by rw [pow_one]; omega⟩ h

theorem insub_sib {C a : ℕ} (hC : 1 ≤ C) (h0 : InSubtree (2 * C) a)
    (h1 : InSubtree (2 * C + 1) a) : False := by
  obtain ⟨k, hk⟩ := h0; obtain ⟨k', hk'⟩ := h1
  rcases le_total k k' with h | h
  · rw [div_pow_shift h, hk] at hk'
    rcases Nat.eq_zero_or_pos (k' - k) with hd | hd
    · rw [hd] at hk'; simp at hk'
    · have := div_two_pow_le (m := 2 * C) hd; omega
  · rw [div_pow_shift h, hk'] at hk
    rcases Nat.eq_zero_or_pos (k - k') with hd | hd
    · rw [hd] at hk; simp at hk
    · have := div_two_pow_le (m := 2 * C + 1) hd; omega

theorem sib_incomp {C a a' : ℕ} (hC : 1 ≤ C) (h0 : InSubtree (2 * C) a)
    (h1 : InSubtree (2 * C + 1) a') : ¬ Comparable a a' := by
  rintro (h | h)
  · exact insub_sib hC (insub_trans h0 h) h1
  · exact insub_sib hC h0 (insub_trans h1 h)

theorem descend_ge (a b : ℤ) : ∀ (fuel C : ℕ), C ≤ descend n a b fuel C := by
  intro fuel
  induction fuel with
  | zero => intro C; simp [descend]
  | succ f ih =>
    intro C
    simp only [descend]
    split_ifs
    · exact le_trans (by omega) (ih (2 * C))
    · exact le_trans (by omega) (ih (2 * C + 1))
    · exact le_rfl

theorem anchor_pos (v : Fin n) : 1 ≤ anchor P v := by
  unfold anchor
  refine le_trans ?_ (descend_ge _ _ _ _)
  unfold home
  have := Nat.one_le_two_pow (n := Nat.log 2 (4 * bigM n) - Nat.log 2 (homeLen P v))
  omega

theorem insub_one (C : ℕ) (h : 1 ≤ C) : InSubtree 1 C := by
  refine ⟨Nat.log 2 C, ?_⟩
  have h1 := Nat.pow_log_le_self 2 (show C ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C
  rw [pow_succ] at h2
  have hp : 0 < 2 ^ Nat.log 2 C := by positivity
  have e1 : 1 ≤ C / 2 ^ Nat.log 2 C := (Nat.one_le_div_iff hp).2 h1
  have e2 : C / 2 ^ Nat.log 2 C < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
  omega

theorem fourM_eq (n : ℕ) : 4 * bigM n = 2 ^ (Nat.clog 2 (2 * n + 1) + 2) := by
  unfold bigM; rw [pow_add]; ring

theorem len_facts {C : ℕ} (hC : 1 ≤ C) :
    (2 ≤ cellLen n C → C < 4 * bigM n) ∧ (cellLen n C = 1 → 4 * bigM n ≤ C) ∧
    (C < 8 * bigM n → cellLen n C ≠ 1 → 2 * C + 1 < 8 * bigM n) := by
  set c := Nat.clog 2 (2 * n + 1)
  have h4 : 4 * bigM n = 2 ^ (c + 2) := fourM_eq n
  have h8 : 8 * bigM n = 2 ^ (c + 3) := by
    rw [show 8 * bigM n = 2 * (4 * bigM n) by ring, h4, pow_succ]; ring
  set d := Nat.log 2 C with hd
  have hd1 : 2 ^ d ≤ C := Nat.pow_log_le_self 2 (show C ≠ 0 by omega)
  have hd2 : C < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C
  have hlen : cellLen n C = 2 ^ (c + 2) / 2 ^ d := by
    unfold cellLen cellDepth; rw [h4]
  have case1 : d ≤ c + 2 → cellLen n C = 2 ^ (c + 2 - d) := by
    intro h; rw [hlen, Nat.pow_div h (by norm_num)]
  have case2 : c + 2 < d → cellLen n C = 0 := by
    intro h; rw [hlen]; apply Nat.div_eq_of_lt
    exact Nat.pow_lt_pow_right (by norm_num) h
  have key2 : 2 ≤ cellLen n C → C < 4 * bigM n := by
    intro h2
    rcases le_or_gt d (c + 2) with h | h
    · rw [case1 h] at h2
      have : c + 2 - d ≠ 0 := by
        intro e; rw [e] at h2; simp at h2
      have : d + 1 ≤ c + 2 := by omega
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
      rw [h4]; omega
    · rw [case2 h] at h2; omega
  refine ⟨key2, ?_, ?_⟩
  · intro h1
    rcases le_or_gt d (c + 2) with h | h
    · rw [case1 h] at h1
      have : c + 2 - d = 0 := by
        rcases Nat.eq_zero_or_pos (c + 2 - d) with e | e
        · exact e
        · have := Nat.one_lt_two_pow (n := c + 2 - d) (by omega); omega
      have : d = c + 2 := by omega
      rw [h4, ← this]; exact hd1
    · rw [case2 h] at h1; omega
  · intro hlt hne
    have hdc : d ≤ c + 2 := by
      by_contra hcon
      have : 2 ^ (c + 3) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : 2 ≤ cellLen n C := by
      rw [case1 hdc] at hne ⊢
      rcases Nat.eq_zero_or_pos (c + 2 - d) with e | e
      · rw [e] at hne; simp at hne
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (c + 2 - d) := Nat.pow_le_pow_right (by norm_num) e
    have := key2 this
    omega

theorem depth_child {C j : ℕ} (hC : 1 ≤ C) (hj : j ≤ 2 * C + 1) (hj0 : j ≠ 0) :
    cellDepth j ≤ cellDepth C + 1 := by
  unfold cellDepth
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C
  have : j < 2 ^ (Nat.log 2 C + 2) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow hj0 this
  omega

theorem mem_VC {D : ℕ} {v : Fin n} : v ∈ VC P D ↔ ¬ Rejected P v ∧ InSubtree D (anchor P v) := by
  simp [VC]

noncomputable def OC (C : ℕ) : Finset (Fin n) := (own P C).biUnion (groupOf P)

theorem mem_own {C : ℕ} {g : Fin n} : g ∈ own P C ↔ g ∈ groups P ∧ anchor P g = C := by
  simp [own]

theorem mem_OC {C : ℕ} {v : Fin n} : v ∈ OC P C ↔ ¬ Rejected P v ∧ anchor P v = C := by
  unfold OC; rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨h, hh, hv⟩
    exact ⟨rej_of_mem P hv, ((key_eq_of_mem P hv).1).trans ((mem_own P).1 hh).2⟩
  · rintro ⟨hv, ha⟩
    obtain ⟨h1, h2, _⟩ := rep_mem P hv
    refine ⟨rep P v, (mem_own P).2 ⟨h2, ?_⟩, mem_group_rep P hv⟩
    rw [(key_eq_of_mem P h1).1, ha]

theorem own_groups {C : ℕ} : own P C ⊆ groups P := fun g hg => ((mem_own P).1 hg).1

theorem own_disj (C : ℕ) : ((own P C : Set (Fin n))).PairwiseDisjoint (groupOf P) := by
  intro g hg g' hg' hne
  exact groups_disj P (own_groups P hg) (own_groups P hg') hne

theorem VC_split {C : ℕ} : VC P C = OC P C ∪ VC P (2 * C) ∪ VC P (2 * C + 1) := by
  ext v
  simp only [Finset.mem_union, mem_VC, mem_OC]
  rw [insub_child]; tauto

theorem disj_O_V0 {C : ℕ} (hC : 1 ≤ C) : Disjoint (OC P C) (VC P (2 * C)) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  have := insub_le ((mem_VC P).1 h2).2; rw [((mem_OC P).1 h1).2] at this; omega

theorem disj_O_V1 {C : ℕ} (hC : 1 ≤ C) : Disjoint (OC P C) (VC P (2 * C + 1)) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  have := insub_le ((mem_VC P).1 h2).2; rw [((mem_OC P).1 h1).2] at this; omega

theorem disj_V0_V1 {C : ℕ} (hC : 1 ≤ C) : Disjoint (VC P (2 * C)) (VC P (2 * C + 1)) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  exact insub_sib hC ((mem_VC P).1 h1).2 ((mem_VC P).1 h2).2

theorem disj_OV0_V1 {C : ℕ} (hC : 1 ≤ C) :
    Disjoint (OC P C ∪ VC P (2 * C)) (VC P (2 * C + 1)) :=
  Finset.disjoint_union_left.2 ⟨disj_O_V1 P hC, disj_V0_V1 P hC⟩

theorem group_sub_VC {D : ℕ} {g : Fin n} (h : InSubtree D (anchor P g)) :
    groupOf P g ⊆ VC P D := by
  intro u hu; rw [mem_VC, (key_eq_of_mem P hu).1]; exact ⟨rej_of_mem P hu, h⟩

theorem group_disj_VC {D : ℕ} {g : Fin n} (h : ¬ InSubtree D (anchor P g)) :
    Disjoint (groupOf P g) (VC P D) := by
  rw [Finset.disjoint_left]; intro u hu hu'
  rw [mem_VC, (key_eq_of_mem P hu).1] at hu'; exact h hu'.2

theorem VC_child_sub {C j : ℕ} (hj : j = 2 * C ∨ j = 2 * C + 1) : VC P j ⊆ VC P C := by
  intro v hv; rw [mem_VC] at hv ⊢
  refine ⟨hv.1, insub_trans ?_ hv.2⟩
  rcases hj with rfl | rfl
  · exact ⟨1, by rw [pow_one]; omega⟩
  · exact ⟨1, by rw [pow_one]; omega⟩

theorem own_disj_child {C j : ℕ} (hC : 1 ≤ C) (hj : j = 2 * C ∨ j = 2 * C + 1) {h : Fin n}
    (hh : h ∈ own P C) : Disjoint (VC P j) (groupOf P h) := by
  rw [disjoint_comm]; apply group_disj_VC
  intro hs; have := insub_le hs; rw [((mem_own P).1 hh).2] at this; omega

theorem anchor_lt (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {v : Fin n} (hv : ¬ Rejected P v) :
    anchor P v < 4 * bigM n :=
  (len_facts (anchor_pos P v)).1 (lemma_4_5 P hb hθ v hv).1.2.2.2

theorem VC_leaf_child (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {C j : ℕ} (hC : IsCell n C)
    (hl : IsLeaf n C) (hj : j = 2 * C ∨ j = 2 * C + 1) : VC P j = ∅ := by
  have h4 := (len_facts hC.1).2.1 hl
  ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
  rw [mem_VC] at hv
  have h1 := insub_le hv.2
  have h2 := anchor_lt P hb hθ hv.1
  rcases hj with rfl | rfl <;> omega

theorem anchor_recent_lt {C : ℕ} (hC : 1 ≤ C) {g : Fin n} (hg : g ∈ recent P C) :
    anchor P g < C := by
  simp only [recent, Finset.mem_filter] at hg
  obtain ⟨k, hk, e⟩ := hg.2.1
  rw [← e]; apply Nat.div_lt_self (by omega)
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem recent_not_own {C : ℕ} (hC : 1 ≤ C) {g : Fin n} (hg : g ∈ recent P C) : g ∉ own P C := by
  intro h; have := anchor_recent_lt P hC hg; rw [((mem_own P).1 h).2] at this; omega

theorem recent_groups {C : ℕ} {g : Fin n} (hg : g ∈ recent P C) : g ∈ groups P := by
  simp only [recent, Finset.mem_filter] at hg; exact hg.1

theorem recent_not_old {C : ℕ} {g : Fin n} (hg : g ∈ recent P C) : g ∉ old P C := by
  simp only [recent, old, Finset.mem_filter] at hg ⊢; omega

theorem own_not_old_child (hb : 4 ≤ P.b) {C j : ℕ} (hC : 1 ≤ C) (hj : j = 2 * C ∨ j = 2 * C + 1)
    {h : Fin n} (hh : h ∈ own P C) : h ∉ old P j := by
  intro ho
  simp only [old, Finset.mem_filter] at ho
  have ha := ho.2.2.1
  unfold age at ha
  rw [((mem_own P).1 hh).2] at ha
  have := depth_child hC (show j ≤ 2 * C + 1 by omega) (show j ≠ 0 by omega)
  omega

noncomputable def cr (T1 T2 S : Finset (Fin n)) : ℤ :=
  ∑ a ∈ T1, ∑ b ∈ T2, if a ∈ S ∧ b ∉ S ∧ (H P).Adj a b then 1 else 0

noncomputable def rt (U S : Finset (Fin n)) (g : Fin n) (z : ℕ) : ℤ :=
  ∑ v ∈ U, if (H P).Adj v g then (if v ∈ S then (gsize P g : ℤ) - z else (z : ℤ)) else 0

theorem sum_ite_mem (G S : Finset (Fin n)) (a b : ℤ) :
    ∑ v ∈ G, (if v ∈ S then a else b) =
      ((S ∩ G).card : ℤ) * a + ((G.card : ℤ) - (S ∩ G).card) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : G.filter (fun v => v ∈ S) = S ∩ G := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
  have e2 := Finset.card_filter_add_card_filter_not (s := G) (fun v => v ∈ S)
  rw [e1] at e2 ⊢
  have : ((G.filter (fun v => ¬ v ∈ S)).card : ℤ) = G.card - (S ∩ G).card := by
    rw [← e2]; push_cast; ring
  rw [this]

theorem cr_union_left {T1 T1' T2 S : Finset (Fin n)} (h : Disjoint T1 T1') :
    cr P (T1 ∪ T1') T2 S = cr P T1 T2 S + cr P T1' T2 S := by
  unfold cr; rw [Finset.sum_union h]

theorem cr_union_right {T1 T2 T2' S : Finset (Fin n)} (h : Disjoint T2 T2') :
    cr P T1 (T2 ∪ T2') S = cr P T1 T2 S + cr P T1 T2' S := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_union h)

theorem rt_union {U U' S : Finset (Fin n)} {g : Fin n} {z : ℕ} (h : Disjoint U U') :
    rt P (U ∪ U') S g z = rt P U S g z + rt P U' S g z := by
  unfold rt; rw [Finset.sum_union h]

theorem cr_biUnion_left (s : Finset (Fin n)) (f : Fin n → Finset (Fin n))
    (hf : (s : Set (Fin n)).PairwiseDisjoint f) (T2 S : Finset (Fin n)) :
    cr P (s.biUnion f) T2 S = ∑ i ∈ s, cr P (f i) T2 S := by
  unfold cr; rw [Finset.sum_biUnion hf]

theorem cr_biUnion_right (s : Finset (Fin n)) (f : Fin n → Finset (Fin n))
    (hf : (s : Set (Fin n)).PairwiseDisjoint f) (T1 S : Finset (Fin n)) :
    cr P T1 (s.biUnion f) S = ∑ i ∈ s, cr P T1 (f i) S := by
  unfold cr
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_biUnion hf]

theorem rt_biUnion (s : Finset (Fin n)) (f : Fin n → Finset (Fin n))
    (hf : (s : Set (Fin n)).PairwiseDisjoint f) (S : Finset (Fin n)) (g : Fin n) (z : ℕ) :
    rt P (s.biUnion f) S g z = ∑ i ∈ s, rt P (f i) S g z := by
  unfold rt; rw [Finset.sum_biUnion hf]

theorem cr_empty_left (T2 S : Finset (Fin n)) : cr P ∅ T2 S = 0 := by simp [cr]
theorem cr_empty_right (T1 S : Finset (Fin n)) : cr P T1 ∅ S = 0 := by simp [cr]
theorem rt_empty (S : Finset (Fin n)) (g : Fin n) (z : ℕ) : rt P ∅ S g z = 0 := by simp [rt]

theorem cr_inter {T1 T2 D S : Finset (Fin n)} (h1 : T1 ⊆ D) (h2 : T2 ⊆ D) :
    cr P T1 T2 (S ∩ D) = cr P T1 T2 S := by
  unfold cr
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  simp only [Finset.mem_inter, h1 ha, h2 hb, and_true]

theorem rt_inter {U D S : Finset (Fin n)} (h : U ⊆ D) (g : Fin n) (z : ℕ) :
    rt P U (S ∩ D) g z = rt P U S g z := by
  unfold rt
  refine Finset.sum_congr rfl (fun v hv => ?_)
  simp only [Finset.mem_inter, h hv, and_true]

theorem val_eq {C : ℕ} {S : Finset (Fin n)} (hS : S ⊆ VC P C) (x : Fin n → ℕ) :
    val P C S x = cr P (VC P C) (VC P C) S + ∑ g ∈ recent P C, rt P (VC P C) S g (x g) := by
  unfold val
  congr 1
  · rw [Finset.card_filter, Finset.sum_product]
    push_cast
    unfold cr
    have e1 : VC P C \ S = (VC P C).filter (fun b => b ∉ S) := Finset.sdiff_eq_filter _ _
    have e3 : ∀ f : Fin n → ℤ, ∑ a ∈ S, f a = ∑ a ∈ VC P C, if a ∈ S then f a else 0 := by
      intro f; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
    rw [e3, e1]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_filter]
    by_cases ha : a ∈ S
    · rw [if_pos ha]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hb : b ∈ S <;> simp [ha, hb]
    · rw [if_neg ha]; symm; apply Finset.sum_eq_zero; intro b _; simp [ha]
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    unfold rt; rw [Finset.sum_filter]

theorem row_out {v : Fin n} {G S : Finset (Fin n)} {c : Prop} [Decidable c]
    (hc : ∀ u ∈ G, ((H P).Adj v u ↔ c)) :
    ∑ u ∈ G, (if v ∈ S ∧ u ∉ S ∧ (H P).Adj v u then (1 : ℤ) else 0) =
      if v ∈ S ∧ c then (G.card : ℤ) - (S ∩ G).card else 0 := by
  by_cases h : v ∈ S ∧ c
  · rw [if_pos h]
    have : ∀ u ∈ G, (if v ∈ S ∧ u ∉ S ∧ (H P).Adj v u then (1 : ℤ) else 0) =
        if u ∈ S then 0 else 1 := by
      intro u hu
      by_cases hu' : u ∈ S
      · simp [hu']
      · simp [hu', h.1, (hc u hu).2 h.2]
    rw [Finset.sum_congr rfl this, sum_ite_mem]; ring
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro u hu
    rw [if_neg]; rintro ⟨h1, _, h3⟩; exact h ⟨h1, (hc u hu).1 h3⟩

theorem row_in {v : Fin n} {G S : Finset (Fin n)} {c : Prop} [Decidable c]
    (hc : ∀ u ∈ G, ((H P).Adj v u ↔ c)) :
    ∑ u ∈ G, (if u ∈ S ∧ v ∉ S ∧ (H P).Adj u v then (1 : ℤ) else 0) =
      if v ∉ S ∧ c then ((S ∩ G).card : ℤ) else 0 := by
  by_cases h : v ∉ S ∧ c
  · rw [if_pos h]
    have : ∀ u ∈ G, (if u ∈ S ∧ v ∉ S ∧ (H P).Adj u v then (1 : ℤ) else 0) =
        if u ∈ S then 1 else 0 := by
      intro u hu
      by_cases hu' : u ∈ S
      · simp [hu', h.1, (H P).adj_comm u v, (hc u hu).2 h.2]
      · simp [hu']
    rw [Finset.sum_congr rfl this, sum_ite_mem]; ring
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro u hu
    rw [if_neg]; rintro ⟨_, h2, h3⟩; exact h ⟨h2, (hc u hu).1 (((H P).adj_comm u v).1 h3)⟩

theorem cr_const {G G' S : Finset (Fin n)} {c : Prop} [Decidable c]
    (hc : ∀ a ∈ G, ∀ b ∈ G', a ∈ S → b ∉ S → ((H P).Adj a b ↔ c)) :
    cr P G G' S = if c then ((S ∩ G).card : ℤ) * ((G'.card : ℤ) - (S ∩ G').card) else 0 := by
  unfold cr
  have : ∀ a ∈ G, ∑ b ∈ G', (if a ∈ S ∧ b ∉ S ∧ (H P).Adj a b then (1 : ℤ) else 0) =
      if a ∈ S then (if c then (G'.card : ℤ) - (S ∩ G').card else 0) else 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · rw [if_pos haS]
      have : ∀ b ∈ G', (if a ∈ S ∧ b ∉ S ∧ (H P).Adj a b then (1 : ℤ) else 0) =
          if b ∈ S then 0 else (if c then 1 else 0) := by
        intro b hb
        by_cases hbS : b ∈ S
        · simp [hbS]
        · have := hc a ha b hb haS hbS
          by_cases hcc : c <;> simp [haS, hbS, this, hcc]
      rw [Finset.sum_congr rfl this, sum_ite_mem]; split_ifs <;> ring
    · rw [if_neg haS]; apply Finset.sum_eq_zero; intro b _; simp [haS]
  rw [Finset.sum_congr rfl this, sum_ite_mem]; split_ifs <;> ring

theorem rt_const {G S : Finset (Fin n)} {g : Fin n} {z : ℕ} {c : Prop} [Decidable c]
    (hc : ∀ v ∈ G, ((H P).Adj v g ↔ c)) :
    rt P G S g z = if c then ((S ∩ G).card : ℤ) * ((gsize P g : ℤ) - z) +
      ((G.card : ℤ) - (S ∩ G).card) * z else 0 := by
  unfold rt
  have : ∀ v ∈ G, (if (H P).Adj v g then (if v ∈ S then (gsize P g : ℤ) - z else (z : ℤ)) else 0) =
      if v ∈ S then (if c then (gsize P g : ℤ) - z else 0) else (if c then (z : ℤ) else 0) := by
    intro v hv
    by_cases hcc : c
    · simp [(hc v hv).2 hcc, hcc]
    · have : ¬ (H P).Adj v g := fun h => hcc ((hc v hv).1 h)
      simp [this, hcc]
  rw [Finset.sum_congr rfl this, sum_ite_mem]; split_ifs <;> ring

theorem cr_group {U S : Finset (Fin n)} {h : Fin n} (hh : h ∈ groups P)
    (hU : Disjoint U (groupOf P h)) :
    cr P U (groupOf P h) S + cr P (groupOf P h) U S = rt P U S h (S ∩ groupOf P h).card := by
  unfold cr rt
  rw [Finset.sum_comm (s := groupOf P h) (t := U), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hvG : v ∉ groupOf P h := Finset.disjoint_left.1 hU hv
  have hc : ∀ u ∈ groupOf P h, ((H P).Adj v u ↔ (H P).Adj v h) :=
    fun u hu => adj_group P hu hh hvG
  rw [row_out P hc, row_in P hc, gsize_eq]
  by_cases h1 : v ∈ S <;> by_cases h2 : (H P).Adj v h <;> simp [h1, h2]

theorem adj_groups {h h' a b : Fin n} (hh : h ∈ groups P) (hh' : h' ∈ groups P) (hne : h ≠ h')
    (ha : a ∈ groupOf P h) (hb' : b ∈ groupOf P h') : (H P).Adj a b ↔ GAdj P h h' := by
  have ka := key_eq_of_mem P ha; have kb := key_eq_of_mem P hb'
  have hab : a ≠ b := fun e =>
    Finset.disjoint_left.1 (groups_disj P hh hh' hne) ha (by rw [e]; exact hb')
  simp only [H_adj_iff, GAdj, ka.2.2.1, ka.2.2.2, kb.2.2.1, kb.2.2.2]
  exact ⟨fun h => ⟨hne, h.2.2.2⟩, fun h => ⟨hab, rej_of_mem P ha, rej_of_mem P hb', h.2⟩⟩

theorem adj_same {h a b : Fin n} (hAB : A P h ≤ B P h) (ha : a ∈ groupOf P h)
    (hb' : b ∈ groupOf P h) : (H P).Adj a b ↔ a ≠ b := by
  have ka := key_eq_of_mem P ha; have kb := key_eq_of_mem P hb'
  simp only [H_adj_iff, ka.2.2.1, ka.2.2.2, kb.2.2.1, kb.2.2.2, max_self, min_self]
  exact ⟨fun h => h.1, fun h => ⟨h, rej_of_mem P ha, rej_of_mem P hb', hAB⟩⟩

theorem cr_diag {h : Fin n} (hAB : A P h ≤ B P h) (S : Finset (Fin n)) :
    cr P (groupOf P h) (groupOf P h) S =
      ((S ∩ groupOf P h).card : ℤ) * ((gsize P h : ℤ) - (S ∩ groupOf P h).card) := by
  rw [cr_const P (c := True), if_pos trivial, gsize_eq]
  intro a ha b hb haS hbS
  rw [adj_same P hAB ha hb]
  exact ⟨fun _ => trivial, fun _ e => hbS (e ▸ haS)⟩

theorem cr_off {h h' : Fin n} (hh : h ∈ groups P) (hh' : h' ∈ groups P) (hne : h ≠ h')
    (S : Finset (Fin n)) :
    cr P (groupOf P h) (groupOf P h') S = if GAdj P h h' then
      ((S ∩ groupOf P h).card : ℤ) * ((gsize P h' : ℤ) - (S ∩ groupOf P h').card) else 0 := by
  rw [cr_const P (c := GAdj P h h'), gsize_eq]
  intro a ha b hb _ _
  exact adj_groups P hh hh' hne ha hb

theorem rt_off {h g : Fin n} (hh : h ∈ groups P) (hg : g ∈ groups P) (hne : h ≠ g)
    (S : Finset (Fin n)) (z : ℕ) :
    rt P (groupOf P h) S g z = if GAdj P h g then
      ((S ∩ groupOf P h).card : ℤ) * ((gsize P g : ℤ) - z) +
        ((gsize P h : ℤ) - (S ∩ groupOf P h).card) * z else 0 := by
  rw [rt_const P (c := GAdj P h g), gsize_eq P h]
  intro v hv
  exact adj_groups P hh hg hne hv (groups_self P hg)

theorem sum_pairs (s : Finset (Fin n)) (f : Fin n → Fin n → ℤ) :
    ∑ i ∈ s, ∑ j ∈ s, f i j =
      ∑ i ∈ s, f i i + ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), (f i j + f j i) := by
  have h1 : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp
    · simp [h, h.ne', not_lt_of_gt h]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
  simp only [Finset.sum_add_distrib]
  have e1 : ∀ i ∈ s, ∑ j ∈ s, (if i = j then f i j else 0) = f i i := by
    intro i hi; rw [Finset.sum_ite_eq]; simp [hi]
  rw [Finset.sum_congr rfl e1]
  have e3 : ∑ i ∈ s, ∑ j ∈ s, (if j < i then f i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then f j i else 0) := Finset.sum_comm
  rw [e3, add_assoc]; congr 1
  simp only [Finset.sum_filter]

theorem gadj_comm (g g' : Fin n) : GAdj P g g' ↔ GAdj P g' g := by
  unfold GAdj; rw [max_comm, min_comm, ne_comm]

theorem cr_OO {C : ℕ} (hAB : ∀ h ∈ own P C, A P h ≤ B P h) (S : Finset (Fin n)) (y : Fin n → ℕ)
    (hy : ∀ h ∈ own P C, y h = (S ∩ groupOf P h).card) :
    cr P (OC P C) (OC P C) S =
      (∑ g ∈ own P C, (y g : ℤ) * ((gsize P g : ℤ) - y g)) +
      (∑ g ∈ own P C, ∑ g' ∈ (own P C).filter (fun g' => g < g' ∧ GAdj P g g'),
        ((y g : ℤ) * ((gsize P g' : ℤ) - y g') + ((gsize P g : ℤ) - y g) * y g')) := by
  unfold OC
  rw [cr_biUnion_left P _ _ (own_disj P C)]
  simp only [cr_biUnion_right P (own P C) (groupOf P) (own_disj P C)]
  rw [sum_pairs]
  congr 1
  · refine Finset.sum_congr rfl (fun h hh => ?_)
    rw [cr_diag P (hAB h hh), ← hy h hh]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    by_cases hij : i < j
    · rw [cr_off P (own_groups P hi) (own_groups P hj) (ne_of_lt hij),
        cr_off P (own_groups P hj) (own_groups P hi) (ne_of_lt hij).symm, gadj_comm P j i,
        ← hy i hi, ← hy j hj]
      by_cases hg : GAdj P i j
      · simp only [hij, hg, and_self, if_true]; ring
      · simp [hij, hg]
    · simp [hij]

theorem rt_OR {C : ℕ} (hC : 1 ≤ C) (S : Finset (Fin n)) (x y : Fin n → ℕ)
    (hy : ∀ h ∈ own P C, y h = (S ∩ groupOf P h).card) :
    ∑ g ∈ recent P C, rt P (OC P C) S g (x g) =
      ∑ g ∈ own P C, ∑ g' ∈ (recent P C).filter (fun g' => GAdj P g g'),
        ((y g : ℤ) * ((gsize P g' : ℤ) - x g') + ((gsize P g : ℤ) - y g) * x g') := by
  unfold OC
  simp only [rt_biUnion P (own P C) (groupOf P) (own_disj P C)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  have hne : h ≠ g := by
    rintro rfl; exact recent_not_own P hC hg hh
  rw [rt_off P (own_groups P hh) (recent_groups P hg) hne, ← hy h hh]

theorem cr_sib_zero (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {C : ℕ} (hC : 1 ≤ C)
    (S : Finset (Fin n)) :
    cr P (VC P (2 * C)) (VC P (2 * C + 1)) S = 0 ∧ cr P (VC P (2 * C + 1)) (VC P (2 * C)) S = 0 := by
  have key : ∀ a ∈ VC P (2 * C), ∀ b ∈ VC P (2 * C + 1), ¬ (H P).Adj a b := by
    intro a ha b hb' h
    exact sib_incomp hC ((mem_VC P).1 ha).2 ((mem_VC P).1 hb').2
      ((lemma_4_5 P hb hθ a ((mem_VC P).1 ha).1).2.2.2 a b h)
  constructor
  · unfold cr; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb'
    rw [if_neg]; rintro ⟨_, _, h⟩; exact key a ha b hb' h
  · unfold cr; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb'
    rw [if_neg]; rintro ⟨_, _, h⟩; exact key b hb' a ha (((H P).adj_comm a b).1 h)

noncomputable def blk (C j : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ) : ℤ :=
  cr P (OC P C) (VC P j) S + cr P (VC P j) (OC P C) S + cr P (VC P j) (VC P j) S +
    ∑ g ∈ recent P C, rt P (VC P j) S g (x g)

theorem val_expand (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {C : ℕ} (hC : 1 ≤ C)
    {S : Finset (Fin n)} (hS : S ⊆ VC P C) (x y : Fin n → ℕ)
    (hy : ∀ h ∈ own P C, y h = (S ∩ groupOf P h).card) :
    val P C S x = Loc P C x y + blk P C (2 * C) S x + blk P C (2 * C + 1) S x := by
  have hAB : ∀ h ∈ own P C, A P h ≤ B P h := fun h hh => by
    have := (lemma_4_5 P hb hθ h (groups_rej P (own_groups P hh))).1
    omega
  rw [val_eq P hS, VC_split P (C := C)]
  simp only [cr_union_left P (disj_OV0_V1 P hC), cr_union_left P (disj_O_V0 P hC),
    cr_union_right P (disj_OV0_V1 P hC), cr_union_right P (disj_O_V0 P hC),
    rt_union P (disj_OV0_V1 P hC), rt_union P (disj_O_V0 P hC), Finset.sum_add_distrib]
  rw [cr_OO P hAB S y hy, rt_OR P hC S x y hy, (cr_sib_zero P hb hθ hC S).1,
    (cr_sib_zero P hb hθ hC S).2]
  unfold Loc blk; ring

theorem child_cell {C j : ℕ} (hC : IsCell n C) (hl : ¬ IsLeaf n C)
    (hj : j = 2 * C ∨ j = 2 * C + 1) : IsCell n j := by
  have := (len_facts hC.1).2.2 hC.2 hl
  have h1 := hC.1
  constructor <;> rcases hj with rfl | rfl <;> omega

theorem blk_leaf (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {C j : ℕ} (hC : IsCell n C)
    (hl : IsLeaf n C) (hj : j = 2 * C ∨ j = 2 * C + 1) (S : Finset (Fin n)) (x : Fin n → ℕ) :
    blk P C j S x = 0 := by
  unfold blk; rw [VC_leaf_child P hb hθ hC hl hj]
  simp [cr_empty_left, cr_empty_right, rt_empty]

theorem blk_child (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) {C j : ℕ} (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (hj : j = 2 * C ∨ j = 2 * C + 1) (S : Finset (Fin n)) (x y : Fin n → ℕ)
    (hy : ∀ h ∈ own P C, y h = (S ∩ groupOf P h).card) :
    blk P C j S x = val P j (S ∩ VC P j) (xChild P C x y) +
      ((S ∩ VC P j).card : ℤ) * (dU P C j - dR P C j x) +
      ((W P j : ℤ) - (S ∩ VC P j).card) * dR P C j x := by
  obtain ⟨ha, ⟨_, hb2⟩, hc⟩ := (lemma_4_9 P hb hθ C hC).1 j hl hj
  have hjc : IsCell n j := child_cell hC hl hj
  have hC1 := hC.1
  rw [val_eq P Finset.inter_subset_right, cr_inter P (subset_refl _) (subset_refl _)]
  simp only [rt_inter P (subset_refl (VC P j))]

  have e1 : cr P (OC P C) (VC P j) S + cr P (VC P j) (OC P C) S =
      ∑ h ∈ own P C, rt P (VC P j) S h (y h) := by
    unfold OC
    rw [cr_biUnion_left P _ _ (own_disj P C), cr_biUnion_right P _ _ (own_disj P C),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    rw [add_comm, cr_group P (own_groups P hh) (own_disj_child P hC1 hj hh), ← hy h hh]

  set φ : Fin n → ℤ := fun g => rt P (VC P j) S g (xChild P C x y g) with hφ
  have hdisj : Disjoint (recent P C) (own P C) := by
    rw [Finset.disjoint_left]; intro g hg; exact recent_not_own P hC1 hg
  have e2 : ∑ h ∈ own P C, rt P (VC P j) S h (y h) + ∑ g ∈ recent P C, rt P (VC P j) S g (x g) =
      ∑ g ∈ recent P C ∪ own P C, φ g := by
    rw [Finset.sum_union hdisj, add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun g hg => ?_)
      simp only [hφ, xChild, if_neg (recent_not_own P hC1 hg)]
    · refine Finset.sum_congr rfl (fun g hg => ?_)
      simp only [hφ, xChild, if_pos hg]
  have e3 : ∀ g ∈ recent P C ∪ own P C, φ g =
      (if g ∈ recent P j then φ g else 0) + (if g ∈ old P j then φ g else 0) := by
    intro g hg
    by_cases h1 : g ∈ recent P j
    · simp [h1, recent_not_old P h1]
    · by_cases h2 : g ∈ old P j
      · simp [h1, h2]
      · simp only [h1, h2, if_false, add_zero, hφ]
        unfold rt; apply Finset.sum_eq_zero; intro v hv
        have hgg : g ∈ groups P := by
          rcases Finset.mem_union.1 hg with h | h
          · exact recent_groups P h
          · exact own_groups P h
        have := hc g hg h1 h2 g (groups_self P hgg) v hv
        rw [if_neg (fun h => this (((H P).adj_comm v g).1 h))]
  have e4 : ∑ g ∈ recent P C ∪ own P C, (if g ∈ recent P j then φ g else 0) =
      ∑ g ∈ recent P j, φ g := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ha]
  have hset : (recent P C ∪ own P C) ∩ old P j = old P j \ old P C := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h | h, ho⟩
      · exact ⟨ho, recent_not_old P h⟩
      · exact absurd ho (own_not_old_child P hb hC1 hj h)
    · rintro ⟨ho, hno⟩
      exact ⟨Or.inl (hb2 (Finset.mem_sdiff.2 ⟨ho, hno⟩)), ho⟩
  have e5 : ∑ g ∈ recent P C ∪ own P C, (if g ∈ old P j then φ g else 0) =
      ∑ g ∈ old P j \ old P C, (((S ∩ VC P j).card : ℤ) * ((gsize P g : ℤ) - x g) +
        ((W P j : ℤ) - (S ∩ VC P j).card) * x g) := by
    rw [Finset.sum_ite_mem, hset]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hgR : g ∈ recent P C := hb2 hg
    have hgo : g ∈ old P j := (Finset.mem_sdiff.1 hg).1
    simp only [hφ, xChild, if_neg (recent_not_own P hC1 hgR)]
    rw [rt_const P (c := True), if_pos trivial]
    · rfl
    · intro v hv
      have := (lemma_4_7 P hb hθ j hjc g hgo).2.2 g (groups_self P (recent_groups P hgR)) v hv
      exact ⟨fun _ => trivial, fun _ => ((H P).adj_comm v g).2 this⟩
  have e6 : ∑ g ∈ old P j \ old P C, (((S ∩ VC P j).card : ℤ) * ((gsize P g : ℤ) - x g) +
        ((W P j : ℤ) - (S ∩ VC P j).card) * x g) =
      ((S ∩ VC P j).card : ℤ) * (dU P C j - dR P C j x) +
        ((W P j : ℤ) - (S ∩ VC P j).card) * dR P C j x := by
    unfold dU dR
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have := Finset.sum_congr rfl e3
  rw [Finset.sum_add_distrib, e4, e5, e6] at this
  unfold blk
  have e7 : ∑ g ∈ recent P j, rt P (VC P j) S g (xChild P C x y g) = ∑ g ∈ recent P j, φ g := rfl
  rw [e7]
  linarith [e1, e2, this]

section Tables

variable (γ : ℝ)

theorem le_F {C : ℕ} {S : Finset (Fin n)} (hS : S ⊆ VC P C) (hA : Allowed P γ S) (x : Fin n → ℕ) :
    ((val P C S x : ℤ) : WithBot ℤ) ≤ F P γ C x S.card := by
  unfold F
  apply Finset.le_max
  apply Finset.mem_image_of_mem
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hS, hA, rfl⟩

theorem F_le {C : ℕ} {x : Fin n → ℕ} {t : ℕ} {v : WithBot ℤ}
    (h : ∀ S : Finset (Fin n), S ⊆ VC P C → Allowed P γ S → S.card = t →
      ((val P C S x : ℤ) : WithBot ℤ) ≤ v) : F P γ C x t ≤ v := by
  unfold F
  apply Finset.max_le
  intro a ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at ha
  obtain ⟨S, ⟨_, h1, h2, h3⟩, rfl⟩ := ha
  exact h S h1 h2 h3

theorem F_attained {C : ℕ} {x : Fin n → ℕ} {t : ℕ} (h : F P γ C x t ≠ ⊥) :
    ∃ S : Finset (Fin n), S ⊆ VC P C ∧ Allowed P γ S ∧ S.card = t ∧
      F P γ C x t = ((val P C S x : ℤ) : WithBot ℤ) := by
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h
  have hm := Finset.mem_of_max (ha.symm)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hm
  obtain ⟨S, ⟨_, h1, h2, h3⟩, hS⟩ := hm
  exact ⟨S, h1, h2, h3, by rw [← ha, hS]⟩

theorem card_split {C : ℕ} (hC : 1 ≤ C) {S : Finset (Fin n)} (hS : S ⊆ VC P C) :
    S.card = ∑ h ∈ own P C, (S ∩ groupOf P h).card + (S ∩ VC P (2 * C)).card +
      (S ∩ VC P (2 * C + 1)).card := by
  have e : S = (S ∩ OC P C ∪ S ∩ VC P (2 * C)) ∪ S ∩ VC P (2 * C + 1) := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, ← VC_split,
      Finset.inter_eq_left.2 hS]
  conv_lhs => rw [e]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · congr 2
    unfold OC
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    intro g hg g' hg' hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (own_disj P C hg hg' hne)
  · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disj_O_V0 P hC)
  · exact Disjoint.mono (Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right)
      Finset.inter_subset_right (disj_OV0_V1 P hC)

theorem inter_group_VC {D : ℕ} {g : Fin n} (S : Finset (Fin n)) (h : InSubtree D (anchor P g)) :
    S ∩ VC P D ∩ groupOf P g = S ∩ groupOf P g := by
  rw [Finset.inter_assoc, Finset.inter_eq_right.2 (group_sub_VC P h)]

theorem inter_group_VC' {D : ℕ} {g : Fin n} {S : Finset (Fin n)} (hS : S ⊆ VC P D)
    (h : ¬ InSubtree D (anchor P g)) : S ∩ groupOf P g = ∅ := by
  rw [← Finset.disjoint_iff_inter_eq_empty]
  exact Disjoint.mono_left hS (group_disj_VC P h).symm

theorem allowed_inter {S : Finset (Fin n)} (hA : Allowed P γ S) (D : ℕ) :
    Allowed P γ (S ∩ VC P D) := by
  intro g hg
  by_cases h : InSubtree D (anchor P g)
  · rw [inter_group_VC P S h]; exact hA g hg
  · rw [inter_group_VC' P Finset.inter_subset_right h]; exact zero_mem_Dset P γ g

theorem allowed_empty : Allowed P γ ∅ := by
  intro g _; simp [zero_mem_Dset]

noncomputable def yOf (C : ℕ) (S : Finset (Fin n)) : Fin n → ℕ :=
  fun h => if h ∈ own P C then (S ∩ groupOf P h).card else 0

theorem yOf_mem {C : ℕ} {S : Finset (Fin n)} (hA : Allowed P γ S) : yOf P C S ∈ ownVecs P γ C := by
  unfold ownVecs; rw [Fintype.mem_piFinset]; intro g
  unfold yOf
  by_cases hg : g ∈ own P C
  · simp only [hg, if_true]; exact hA g (own_groups P hg)
  · simp [hg]

theorem yOf_spec (C : ℕ) (S : Finset (Fin n)) :
    ∀ h ∈ own P C, yOf P C S h = (S ∩ groupOf P h).card := by
  intro h hh; simp [yOf, hh]

theorem ysize_yOf (C : ℕ) (S : Finset (Fin n)) :
    ysize P C (yOf P C S) = ∑ h ∈ own P C, (S ∩ groupOf P h).card := by
  unfold ysize; exact Finset.sum_congr rfl (fun h hh => yOf_spec P C S h hh)

theorem build {C : ℕ} (hC : 1 ≤ C) {y : Fin n → ℕ} (hy : y ∈ ownVecs P γ C)
    {S0 S1 : Finset (Fin n)} (h0 : S0 ⊆ VC P (2 * C)) (hA0 : Allowed P γ S0)
    (h1 : S1 ⊆ VC P (2 * C + 1)) (hA1 : Allowed P γ S1) :
    ∃ S : Finset (Fin n), S ⊆ VC P C ∧ Allowed P γ S ∧
      (∀ h ∈ own P C, y h = (S ∩ groupOf P h).card) ∧
      S ∩ VC P (2 * C) = S0 ∧ S ∩ VC P (2 * C + 1) = S1 ∧
      S.card = ysize P C y + S0.card + S1.card := by
  have hyD : ∀ h ∈ own P C, y h ∈ Dset P γ h := by
    intro h hh
    have := (Fintype.mem_piFinset.1 hy) h
    rwa [if_pos hh] at this
  have hT : ∀ h, ∃ T ⊆ groupOf P h, h ∈ own P C → T.card = y h := by
    intro h
    by_cases hh : h ∈ own P C
    · obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (le_of_mem_Dset P (hyD h hh))
      exact ⟨T, hT, fun _ => hc⟩
    · exact ⟨∅, Finset.empty_subset _, fun h' => absurd h' hh⟩
  choose T hTsub hTcard using hT
  set U := (own P C).biUnion T with hU
  have hUO : U ⊆ OC P C := Finset.biUnion_mono (fun h _ => hTsub h)
  set S := U ∪ S0 ∪ S1 with hSdef
  have hSC : S ⊆ VC P C := by
    rw [VC_split P (C := C)]
    exact Finset.union_subset_union (Finset.union_subset_union hUO h0) h1

  have hSG : ∀ h ∈ own P C, S ∩ groupOf P h = T h := by
    intro h hh
    have d0 : Disjoint S0 (groupOf P h) :=
      Disjoint.mono_left h0 (own_disj_child P hC (Or.inl rfl) hh)
    have d1 : Disjoint S1 (groupOf P h) :=
      Disjoint.mono_left h1 (own_disj_child P hC (Or.inr rfl) hh)
    rw [hSdef, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1 d0, Finset.disjoint_iff_inter_eq_empty.1 d1,
      Finset.union_empty, Finset.union_empty, hU, Finset.biUnion_inter]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨h', hh', hv, hvh⟩
      by_cases e : h' = h
      · rw [← e]; exact hv
      · exact absurd hvh (Finset.disjoint_left.1
          (own_disj P C hh' hh e) (hTsub h' hv))
    · intro hv; exact ⟨h, hh, hv, hTsub h hv⟩
  have hS0 : S ∩ VC P (2 * C) = S0 := by
    have dU0 : U ∩ VC P (2 * C) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hUO (disj_O_V0 P hC))
    have d10 : S1 ∩ VC P (2 * C) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left h1 (disj_V0_V1 P hC).symm)
    rw [hSdef, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, dU0, d10,
      Finset.inter_eq_left.2 h0]
    simp
  have hS1 : S ∩ VC P (2 * C + 1) = S1 := by
    have dU1 : U ∩ VC P (2 * C + 1) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left hUO (disj_O_V1 P hC))
    have d01 : S0 ∩ VC P (2 * C + 1) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Disjoint.mono_left h0 (disj_V0_V1 P hC))
    rw [hSdef, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, dU1, d01,
      Finset.inter_eq_left.2 h1]
    simp
  refine ⟨S, hSC, ?_, ?_, hS0, hS1, ?_⟩
  · intro g hg
    by_cases hgC : InSubtree C (anchor P g)
    · rcases insub_child.1 hgC with e | e | e
      · have hgo : g ∈ own P C := (mem_own P).2 ⟨hg, e⟩
        rw [hSG g hgo, hTcard g hgo]; exact hyD g hgo
      · rw [← inter_group_VC P S e, hS0]; exact hA0 g hg
      · rw [← inter_group_VC P S e, hS1]; exact hA1 g hg
    · rw [inter_group_VC' P hSC hgC]; exact zero_mem_Dset P γ g
  · intro h hh; rw [hSG h hh, hTcard h hh]
  · rw [card_split P hC hSC, hS0, hS1]
    congr 2
    unfold ysize
    exact Finset.sum_congr rfl (fun h hh => by rw [hSG h hh, hTcard h hh])

end Tables

theorem wb_le {a b0 c0 d0 b1 c1 d1 : ℤ} {F0 F1 : WithBot ℤ} (h0 : (b0 : WithBot ℤ) ≤ F0)
    (h1 : (b1 : WithBot ℤ) ≤ F1) :
    ((a + (b0 + c0 + d0) + (b1 + c1 + d1) : ℤ) : WithBot ℤ) ≤
      (a : WithBot ℤ) + (F0 + ((c0 + d0 : ℤ) : WithBot ℤ)) + (F1 + ((c1 + d1 : ℤ) : WithBot ℤ)) := by
  have e : a + (b0 + c0 + d0) + (b1 + c1 + d1) = a + (b0 + (c0 + d0)) + (b1 + (c1 + d1)) := by ring
  rw [e]; simp only [WithBot.coe_add] at h0 h1 ⊢
  exact add_le_add (add_le_add le_rfl (add_le_add h0 le_rfl)) (add_le_add h1 le_rfl)

theorem wb_eq (a b0 c0 d0 b1 c1 d1 : ℤ) :
    (a : WithBot ℤ) + ((b0 : WithBot ℤ) + ((c0 + d0 : ℤ) : WithBot ℤ)) +
      ((b1 : WithBot ℤ) + ((c1 + d1 : ℤ) : WithBot ℤ)) =
    ((a + (b0 + c0 + d0) + (b1 + c1 + d1) : ℤ) : WithBot ℤ) := by
  have e : a + (b0 + c0 + d0) + (b1 + c1 + d1) = a + (b0 + (c0 + d0)) + (b1 + (c1 + d1)) := by ring
  rw [e]; simp only [WithBot.coe_add]

theorem lemma_5_2_pf {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (C : ℕ) (hC : IsCell n C)
    (x : Fin n → ℕ) (hx : IsBoundary P γ C x) (t : ℕ) (ht : t ≤ W P C) :
    F P γ C x t =
      if IsLeaf n C then
        (ownVecs P γ C).sup (fun y =>
          if ysize P C y = t then ((Loc P C x y : ℤ) : WithBot ℤ) else ⊥)
      else
        (ownVecs P γ C ×ˢ (Finset.range (W P (2 * C) + 1) ×ˢ Finset.range (W P (2 * C + 1) + 1))).sup
          (fun z => if ysize P C z.1 + z.2.1 + z.2.2 = t then
              ((Loc P C x z.1 : ℤ) : WithBot ℤ) + childTerm P γ C (2 * C) x z.1 z.2.1 +
                childTerm P γ C (2 * C + 1) x z.1 z.2.2
            else ⊥) := by
  have hC1 := hC.1
  split_ifs with hl
  · apply le_antisymm
    · apply F_le P γ
      intro S hS hA hSt
      have hval := val_expand P hb hθ hC1 hS x (yOf P C S) (yOf_spec P C S)
      rw [blk_leaf P hb hθ hC hl (Or.inl rfl), blk_leaf P hb hθ hC hl (Or.inr rfl)] at hval
      have hcard := card_split P hC1 hS
      rw [VC_leaf_child P hb hθ hC hl (Or.inl rfl), VC_leaf_child P hb hθ hC hl (Or.inr rfl)]
        at hcard
      simp only [Finset.inter_empty, Finset.card_empty, add_zero] at hcard
      refine le_trans ?_ (Finset.le_sup (f := fun y =>
          if ysize P C y = t then ((Loc P C x y : ℤ) : WithBot ℤ) else ⊥) (yOf_mem P γ hA))
      try dsimp only
      rw [if_pos (by rw [ysize_yOf]; omega), hval]
      simp
    · apply Finset.sup_le
      intro y hy
      split_ifs with hyt
      · obtain ⟨S, hS, hA, hyS, _, _, hc⟩ := build P γ hC1 hy (Finset.empty_subset _)
          (allowed_empty P γ) (Finset.empty_subset _) (allowed_empty P γ)
        have hval := val_expand P hb hθ hC1 hS x y hyS
        rw [blk_leaf P hb hθ hC hl (Or.inl rfl), blk_leaf P hb hθ hC hl (Or.inr rfl)] at hval
        have hle := le_F P γ hS hA x
        rw [hval, hc] at hle
        simp only [Finset.card_empty, add_zero] at hle
        rw [← hyt]; exact hle
      · exact bot_le
  · apply le_antisymm
    · apply F_le P γ
      intro S hS hA hSt
      have hval := val_expand P hb hθ hC1 hS x (yOf P C S) (yOf_spec P C S)
      rw [blk_child P hb hθ hC hl (Or.inl rfl) S x _ (yOf_spec P C S),
        blk_child P hb hθ hC hl (Or.inr rfl) S x _ (yOf_spec P C S)] at hval
      have hcard := card_split P hC1 hS
      have hz : (yOf P C S, (S ∩ VC P (2 * C)).card, (S ∩ VC P (2 * C + 1)).card) ∈
          ownVecs P γ C ×ˢ (Finset.range (W P (2 * C) + 1) ×ˢ
            Finset.range (W P (2 * C + 1) + 1)) := by
        simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨yOf_mem P γ hA, ?_, ?_⟩
        · exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)
        · exact Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)
      refine le_trans ?_ (Finset.le_sup hz)
      try dsimp only
      rw [if_pos (by rw [ysize_yOf]; omega), hval]
      unfold childTerm
      exact wb_le (le_F P γ Finset.inter_subset_right (allowed_inter P γ hA _) _)
        (le_F P γ Finset.inter_subset_right (allowed_inter P γ hA _) _)
    · apply Finset.sup_le
      rintro ⟨y, t0, t1⟩ hz
      simp only [Finset.mem_product] at hz
      try dsimp only
      split_ifs with hzt
      · by_cases hF0 : F P γ (2 * C) (xChild P C x y) t0 = ⊥
        · simp [childTerm, hF0]
        by_cases hF1 : F P γ (2 * C + 1) (xChild P C x y) t1 = ⊥
        · simp [childTerm, hF1]
        obtain ⟨S0, h0, hA0, hc0, hF0'⟩ := F_attained P γ hF0
        obtain ⟨S1, h1, hA1, hc1, hF1'⟩ := F_attained P γ hF1
        obtain ⟨S, hS, hA, hyS, hS0, hS1, hc⟩ := build P γ hC1 hz.1 h0 hA0 h1 hA1
        have hval := val_expand P hb hθ hC1 hS x y hyS
        rw [blk_child P hb hθ hC hl (Or.inl rfl) S x y hyS,
          blk_child P hb hθ hC hl (Or.inr rfl) S x y hyS, hS0, hS1] at hval
        have htS : S.card = t := by rw [hc, hc0, hc1, hzt]
        have hle := le_F P γ hS hA x
        rw [htS] at hle
        unfold childTerm
        rw [hF0', hF1', ← hc0, ← hc1, wb_eq, ← hval]
        exact hle
      · exact bot_le

section L51

theorem cut_adj_filter (D : Finset (Fin n)) :
    ((D ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => (H P).Adj p.1 p.2)).card =
      ∑ u ∈ D, (H P).degree u := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← (H P).card_neighborFinset_eq_degree, (H P).neighborFinset_eq_filter, Finset.card_filter]

theorem cut_moved (X Y : Finset (Fin n)) :
    cutCount (H P) Y ≤ cutCount (H P) X + ∑ u ∈ Y \ X, (H P).degree u +
      ∑ u ∈ X \ Y, (H P).degree u := by
  unfold cutCount
  set P1 := ((Y \ X) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => (H P).Adj p.1 p.2)
  set P2 := ((Finset.univ : Finset (Fin n)) ×ˢ (X \ Y)).filter (fun p => (H P).Adj p.1 p.2)
  have hsub : (Y ×ˢ Yᶜ).filter (fun p => (H P).Adj p.1 p.2) ⊆
      ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2) ∪ P1) ∪ P2 := by
    rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
    by_cases hu : u ∈ X
    · by_cases hw : w ∈ X
      · right; exact ⟨⟨hw, hp.1.2⟩, hp.2⟩
      · left; left; exact ⟨⟨hu, hw⟩, hp.2⟩
    · left; right; exact ⟨⟨hp.1.1, hu⟩, hp.2⟩
  have h2 : P2.card ≤ ∑ u ∈ X \ Y, (H P).degree u := by
    rw [← cut_adj_filter]
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro x hx
      simp only [P2, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Prod.fst_swap,
        Prod.snd_swap, Finset.mem_univ, and_true]
      exact ⟨hx.1.2, hx.2.symm⟩
    · intro x _ x' _ he
      exact Prod.swap_injective he
  have h1 : P1.card = ∑ u ∈ Y \ X, (H P).degree u := cut_adj_filter P _
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2)).card + P1.card + P2.card := by
        have := Finset.card_union_le ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2)) P1
        omega
    _ ≤ _ := by omega

theorem adj_same_key {u g w : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P)
    (hwu : w ≠ u) (hwg : w ≠ g) : (H P).Adj u w ↔ (H P).Adj g w := by
  have k := key_eq_of_mem P hu
  simp only [H_adj_iff, k.2.2.1, k.2.2.2]
  constructor
  · rintro ⟨_, _, h3, h4⟩; exact ⟨hwg.symm, groups_rej P hg, h3, h4⟩
  · rintro ⟨_, _, h3, h4⟩; exact ⟨hwu.symm, rej_of_mem P hu, h3, h4⟩

theorem degree_group {u g : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P) :
    (H P).degree u = (H P).degree g := by
  rw [← (H P).card_neighborFinset_eq_degree, ← (H P).card_neighborFinset_eq_degree,
    (H P).neighborFinset_eq_filter, (H P).neighborFinset_eq_filter]
  apply Finset.card_equiv (Equiv.swap u g)
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : w = u
  · subst h1; rw [Equiv.swap_apply_left]
    simp only [SimpleGraph.irrefl]
  · by_cases h2 : w = g
    · subst h2; rw [Equiv.swap_apply_right]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact adj_same_key P hu hg h1 h2

noncomputable def red (γ : ℝ) (g : Fin n) (x : ℕ) : ℕ :=
  if x = gsize P g then x else delta P γ g * (x / delta P γ g)

theorem delta_pos (γ : ℝ) (g : Fin n) : 1 ≤ delta P γ g := le_max_left _ _

theorem red_facts (γ : ℝ) (g : Fin n) (x : ℕ) (hx : x ≤ gsize P g) :
    red P γ g x ≤ x ∧ red P γ g x ∈ Dset P γ g ∧
      x - red P γ g x ≤ ⌊γ * (gsize P g : ℝ)⌋₊ := by
  have hd := delta_pos P γ g
  have e1 := Nat.div_add_mod x (delta P γ g)
  have e2 := Nat.mod_lt x (show 0 < delta P γ g by omega)
  have e3 : delta P γ g - 1 ≤ ⌊γ * (gsize P g : ℝ)⌋₊ := by
    unfold delta; omega
  unfold red
  split_ifs with h
  · refine ⟨le_rfl, ?_, by omega⟩
    rw [h]; unfold Dset; exact Finset.mem_insert_self _ _
  · refine ⟨by omega, ?_, by omega⟩
    unfold Dset
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, dvd_mul_right _ _⟩

theorem sum_gsize_le : ∑ g ∈ groups P, gsize P g ≤ n := by
  have : ∑ g ∈ groups P, gsize P g = ((groups P).biUnion (groupOf P)).card := by
    rw [Finset.card_biUnion]; rfl
    intro g hg g' hg' hne; exact groups_disj P hg hg' hne
  rw [this]
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem groups_disj' : ((groups P : Set (Fin n))).PairwiseDisjoint (groupOf P) := by
  intro g hg g' hg' hne; exact groups_disj P hg hg' hne

theorem lemma_5_1_pf {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (S : Finset (Fin n)) :
    ∃ S' : Finset (Fin n), S' ∩ Z P = S ∩ Z P ∧ Allowed P γ (S' \ Z P) ∧
      |(S'.card : ℝ) - S.card| ≤ γ * n ∧
      (cutCount (H P) S : ℝ) - 2 * γ * ((H P).edgeFinset.card : ℝ) ≤ cutCount (H P) S' := by
  set x : Fin n → ℕ := fun g => (S ∩ groupOf P g).card with hxdef
  have hxle : ∀ g, x g ≤ gsize P g := fun g => Finset.card_le_card Finset.inter_subset_right
  have hR : ∀ g, ∃ T ⊆ S ∩ groupOf P g, T.card = x g - red P γ g (x g) := by
    intro g
    exact Finset.exists_subset_card_eq (show x g - red P γ g (x g) ≤ (S ∩ groupOf P g).card by
      simp only [hxdef]; omega)
  choose R hRsub hRcard using hR
  set RR := (groups P).biUnion R with hRR
  have hRdisj : ((groups P : Set (Fin n))).PairwiseDisjoint R := by
    intro g hg g' hg' hne
    exact Disjoint.mono ((hRsub g).trans Finset.inter_subset_right)
      ((hRsub g').trans Finset.inter_subset_right) (groups_disj P hg hg' hne)
  have hRS : RR ⊆ S := by
    intro v hv; obtain ⟨g, _, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_inter.1 (hRsub g hv)).1
  have hRret : ∀ v ∈ RR, ¬ Rejected P v := by
    intro v hv; obtain ⟨g, _, hv⟩ := Finset.mem_biUnion.1 hv
    exact rej_of_mem P (Finset.mem_inter.1 (hRsub g hv)).2
  have hRG : ∀ g ∈ groups P, RR ∩ groupOf P g = R g := by
    intro g hg
    ext v
    simp only [hRR, Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨g', hg', hv⟩, hvg⟩
      by_cases e : g' = g
      · rw [← e]; exact hv
      · exact absurd hvg (Finset.disjoint_left.1 (groups_disj P hg' hg e)
          ((Finset.mem_inter.1 (hRsub g' hv)).2))
    · intro hv; exact ⟨⟨g, hg, hv⟩, (Finset.mem_inter.1 (hRsub g hv)).2⟩
  have hRcardsum : RR.card = ∑ g ∈ groups P, (R g).card := Finset.card_biUnion hRdisj
  have hRfl : ∀ g ∈ groups P, ((R g).card : ℝ) ≤ γ * gsize P g := by
    intro g _
    rw [hRcard]
    have h1 := (red_facts P γ g (x g) (hxle g)).2.2
    have h2 : (⌊γ * (gsize P g : ℝ)⌋₊ : ℝ) ≤ γ * gsize P g :=
      Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast h1) h2
  refine ⟨S \ RR, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Z, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => hRret v h h3⟩, h3⟩
  · intro g hg
    have e : (S \ RR) \ Z P ∩ groupOf P g = (S ∩ groupOf P g) \ R g := by
      rw [← hRG g hg]
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Z, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4⟩; exact ⟨⟨h1, h4⟩, fun h => h2 h.1⟩
      · rintro ⟨⟨h1, h4⟩, h2⟩
        exact ⟨⟨⟨h1, fun h => h2 ⟨h, h4⟩⟩, rej_of_mem P h4⟩, h4⟩
    rw [e, Finset.card_sdiff_of_subset (hRsub g), hRcard]
    have := red_facts P γ g (x g) (hxle g)
    have h1 : (S ∩ groupOf P g).card - (x g - red P γ g (x g)) = red P γ g (x g) := by
      simp only [hxdef] at this ⊢; omega
    rw [h1]; exact this.2.1
  · have hc : ((S \ RR).card : ℝ) = S.card - RR.card := by
      rw [Finset.card_sdiff_of_subset hRS]
      have := Finset.card_le_card hRS
      push_cast [this]; ring
    rw [hc, show (S.card : ℝ) - RR.card - S.card = -RR.card by ring, abs_neg, abs_of_nonneg
      (by positivity), hRcardsum]
    push_cast
    calc ∑ g ∈ groups P, ((R g).card : ℝ) ≤ ∑ g ∈ groups P, γ * gsize P g :=
          Finset.sum_le_sum hRfl
      _ = γ * ∑ g ∈ groups P, (gsize P g : ℝ) := by rw [Finset.mul_sum]
      _ ≤ γ * n := by
          apply mul_le_mul_of_nonneg_left _ hγ0.le
          exact_mod_cast sum_gsize_le P
  · have hcut := cut_moved P (S \ RR) S
    have e1 : S \ (S \ RR) = RR := Finset.sdiff_sdiff_eq_self hRS
    have e2 : (S \ RR) \ S = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.sdiff_subset
    rw [e1, e2, Finset.sum_empty, add_zero] at hcut
    have hdeg : (∑ u ∈ RR, (H P).degree u : ℝ) ≤ 2 * γ * ((H P).edgeFinset.card : ℝ) := by
      rw [hRR, Finset.sum_biUnion hRdisj]
      have hrow : ∀ g ∈ groups P, (∑ u ∈ R g, ((H P).degree u : ℝ)) =
          (R g).card * (H P).degree g := by
        intro g hg
        rw [Finset.sum_congr rfl (fun u hu => by
          rw [degree_group P (Finset.mem_inter.1 (hRsub g hu)).2 hg]), Finset.sum_const,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hrow]
      have hgrp : ∀ g ∈ groups P, (∑ u ∈ groupOf P g, ((H P).degree u : ℝ)) =
          gsize P g * (H P).degree g := by
        intro g hg
        rw [Finset.sum_congr rfl (fun u hu => by rw [degree_group P hu hg]), Finset.sum_const,
          nsmul_eq_mul, gsize_eq]
      calc ∑ g ∈ groups P, ((R g).card : ℝ) * (H P).degree g
          ≤ ∑ g ∈ groups P, γ * gsize P g * (H P).degree g :=
            Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_right (hRfl g hg) (by positivity))
        _ = γ * ∑ g ∈ groups P, ∑ u ∈ groupOf P g, ((H P).degree u : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g hg => ?_)
            rw [hgrp g hg]; ring
        _ = γ * ∑ u ∈ (groups P).biUnion (groupOf P), ((H P).degree u : ℝ) := by
            rw [Finset.sum_biUnion (groups_disj' P)]
        _ ≤ γ * ∑ u, ((H P).degree u : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hγ0.le
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => by positivity)
        _ = 2 * γ * ((H P).edgeFinset.card : ℝ) := by
            have := (H P).sum_degrees_eq_twice_card_edges
            have h' : (∑ u, ((H P).degree u : ℝ)) = 2 * ((H P).edgeFinset.card : ℝ) := by
              exact_mod_cast this
            rw [h']; ring
    have hcut' : (cutCount (H P) S : ℝ) ≤ cutCount (H P) (S \ RR) + ∑ u ∈ RR, ((H P).degree u : ℝ) := by
      exact_mod_cast hcut
    linarith

end L51

end IntervalMaxCutEPTAS.MC1

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.MC1 Classical

variable {n : ℕ}

theorem mc1_rank_count (T : Finset (Fin n)) (k : ℕ) (hk : k ≤ T.card) :
    (T.filter (fun v => (T.filter (fun u => u < v)).card < k)).card = k := by
  set r : Fin n → ℕ := fun v => (T.filter (fun u => u < v)).card with hr
  have hmono : ∀ v ∈ T, ∀ w ∈ T, v < w → r v < r w := by
    intro v hv w hw h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp [hv, h], by simp⟩
    · intro u hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans hu.2 h⟩
  have hinj : Set.InjOn r T := by
    intro v hv w hw e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono v hv w hw h; omega
    · have := hmono w hw v hv h; omega
  have hlt : ∀ v ∈ T, r v < T.card := by
    intro v hv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨v, hv, by simp⟩
  have himg : T.image r = Finset.range T.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hlt v hv)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have himg2 : (T.filter (fun v => r v < k)).image r = Finset.range k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨v, ⟨_, h1⟩, rfl⟩; exact h1
    · intro hi
      have : i ∈ T.image r := by rw [himg]; exact Finset.mem_range.2 (by omega)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 this
      exact ⟨v, ⟨hv, hi⟩, rfl⟩
  have := Finset.card_image_of_injOn (s := T.filter (fun v => r v < k))
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  rw [himg2, Finset.card_range] at this
  exact this.symm

theorem mc1_chosen_inter (P : Setup n) (y : Fin n → ℕ) {g : Fin n} (hg : g ∈ groups P)
    (hy : y g ≤ gsize P g) : (chosenSet P y ∩ groupOf P g).card = y g := by
  have e : chosenSet P y ∩ groupOf P g =
      (groupOf P g).filter (fun v => ((groupOf P g).filter (fun u => u < v)).card < y g) := by
    ext v
    simp only [chosenSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h2⟩, hv⟩
      rw [groupOf_eq P hv, rep_of_mem P hg hv] at h2
      exact ⟨hv, h2⟩
    · rintro ⟨hv, h2⟩
      refine ⟨⟨rej_of_mem P hv, ?_⟩, hv⟩
      rw [groupOf_eq P hv, rep_of_mem P hg hv]; exact h2
  rw [e]; exact mc1_rank_count _ _ hy

theorem mc1_chosen_sub (P : Setup n) (y : Fin n → ℕ) : chosenSet P y ⊆ VC P 1 := by
  intro v hv
  simp only [chosenSet, Finset.mem_filter] at hv
  rw [mem_VC]; exact ⟨hv.2.1, insub_one _ (anchor_pos P v)⟩

theorem mc1_xChild_self (P : Setup n) (C : ℕ) (y : Fin n → ℕ) : xChild P C y y = y := by
  funext g; unfold xChild; split_ifs <;> rfl

theorem mc1_consist_cells (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) (γ : ℝ)
    (y : Fin n → ℕ) (ts : ℕ → ℕ) (h : Consist P γ y ts) :
    ∀ C, IsCell n C → (chosenSet P y ∩ VC P C).card = ts C ∧
      ((val P C (chosenSet P y ∩ VC P C) y : ℤ) : WithBot ℤ) = F P γ C y (ts C) := by
  intro C
  induction hm : 8 * bigM n - C using Nat.strong_induction_on generalizing C with
  | _ m ih =>
  intro hC
  have hC1 := hC.1
  set X := chosenSet P y with hX
  obtain ⟨_, _, hif⟩ := h.2 C hC
  have hS : X ∩ VC P C ⊆ VC P C := Finset.inter_subset_right
  have hyS : ∀ g ∈ own P C, y g = (X ∩ VC P C ∩ groupOf P g).card := by
    intro g hg
    rw [inter_group_VC P X (by rw [((mem_own P).1 hg).2]; exact insub_rfl C)]
    exact (mc1_chosen_inter P y (own_groups P hg)
      (le_of_mem_Dset P (h.1 g (own_groups P hg)))).symm
  have hval := val_expand P hb hθ hC1 hS y y hyS
  have hcard := card_split P hC1 hS
  have hys : ysize P C y = ∑ g ∈ own P C, (X ∩ VC P C ∩ groupOf P g).card := by
    unfold ysize; exact Finset.sum_congr rfl hyS
  by_cases hl : IsLeaf n C
  · rw [if_pos hl] at hif
    rw [blk_leaf P hb hθ hC hl (Or.inl rfl), blk_leaf P hb hθ hC hl (Or.inr rfl)] at hval
    rw [VC_leaf_child P hb hθ hC hl (Or.inl rfl), VC_leaf_child P hb hθ hC hl (Or.inr rfl)]
      at hcard
    simp only [Finset.inter_empty, Finset.card_empty, add_zero] at hcard hval
    refine ⟨by rw [hcard, ← hys, hif.2], by rw [hval, hif.1]⟩
  · rw [if_neg hl] at hif
    rw [blk_child P hb hθ hC hl (Or.inl rfl) _ y y hyS,
      blk_child P hb hθ hC hl (Or.inr rfl) _ y y hyS, mc1_xChild_self] at hval
    have hsub : ∀ j, (j = 2 * C ∨ j = 2 * C + 1) → X ∩ VC P C ∩ VC P j = X ∩ VC P j := by
      intro j hj
      rw [Finset.inter_assoc, Finset.inter_eq_right.2 (VC_child_sub P hj)]
    rw [hsub _ (Or.inl rfl), hsub _ (Or.inr rfl)] at hval hcard
    have hc0 := child_cell hC hl (Or.inl rfl)
    have hc1 := child_cell hC hl (Or.inr rfl)
    have ih0 := ih (8 * bigM n - 2 * C) (by have := hC.2; omega) (2 * C) rfl hc0
    have ih1 := ih (8 * bigM n - (2 * C + 1)) (by have := hC.2; omega) (2 * C + 1) rfl hc1
    refine ⟨by rw [hcard, ← hys, ih0.1, ih1.1, hif.2], ?_⟩
    rw [hif.1]
    unfold childTerm
    rw [mc1_xChild_self, ← ih0.2, ← ih1.2, ← ih0.1, ← ih1.1, wb_eq, ← hval]

theorem mc1_cell_one : IsCell n 1 := by
  refine ⟨le_rfl, ?_⟩
  have : 1 ≤ bigM n := Nat.one_le_two_pow
  omega

theorem consist_card_pf (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (y : Fin n → ℕ) (ts : ℕ → ℕ) (h : Consist S γ y ts) :
    (chosenSet S y).card = ts 1 := by
  have := (mc1_consist_cells S hb hθ γ y ts h 1 mc1_cell_one).1
  rwa [Finset.inter_eq_left.2 (mc1_chosen_sub S y)] at this

theorem mc1_recent_one (P : Setup n) : recent P 1 = ∅ := by
  ext g; simp only [Finset.notMem_empty, iff_false]; intro hg
  have := anchor_recent_lt P le_rfl hg
  have := anchor_pos P g
  omega

theorem mc1_val_one (P : Setup n) (T : Finset (Fin n)) (x : Fin n → ℕ) :
    val P 1 T x = (((T ×ˢ (VC P 1 \ T)).filter (fun p => (H P).Adj p.1 p.2)).card : ℤ) := by
  unfold val; rw [mc1_recent_one]; simp

theorem mc1_F_one (P : Setup n) (γ : ℝ) (x x' : Fin n → ℕ) (t : ℕ) :
    F P γ 1 x t = F P γ 1 x' t := by
  unfold F
  have : (fun T => val P 1 T x) = (fun T => val P 1 T x') := by
    funext T; rw [mc1_val_one, mc1_val_one]
  rw [this]

theorem mc1_cut_eq (P : Setup n) (T : Finset (Fin n)) (hT : T ⊆ VC P 1) :
    ((cutCount (H P) T : ℕ) : ℤ) = val P 1 T (fun _ => 0) := by
  rw [mc1_val_one]
  unfold cutCount
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, (mem_VC P).2 ⟨h3.2.2.1, insub_one _ (anchor_pos P _)⟩, h2⟩, h3⟩
  · rintro ⟨⟨h1, _, h2⟩, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem consist_val_pf (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (y : Fin n → ℕ) (ts : ℕ → ℕ) (h : Consist S γ y ts) :
    chosenSet S y ⊆ VC S 1 ∧ Allowed S γ (chosenSet S y) ∧ (chosenSet S y).card = ts 1 ∧
      (((cutCount (H S) (chosenSet S y) : ℕ) : ℤ) : WithBot ℤ) = F S γ 1 (fun _ => 0) (ts 1) := by
  have hsub := mc1_chosen_sub S y
  have hc := mc1_consist_cells S hb hθ γ y ts h 1 mc1_cell_one
  rw [Finset.inter_eq_left.2 hsub] at hc
  refine ⟨hsub, ?_, hc.1, ?_⟩
  · intro g hg
    rw [mc1_chosen_inter S y hg (le_of_mem_Dset S (h.1 g hg))]
    exact h.1 g hg
  · rw [mc1_cut_eq S _ hsub, mc1_F_one S γ (fun _ => 0) y, ← hc.2, mc1_val_one, mc1_val_one]

end IntervalMaxCutEPTAS.Impl
end


