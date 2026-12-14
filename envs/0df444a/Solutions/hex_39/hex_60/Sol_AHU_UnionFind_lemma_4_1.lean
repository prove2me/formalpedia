-- Prove2me | solution 1 for AHU.UnionFind.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:06:07.62718+00:00
-- url     : https://prove2.me/submissions/ab4121ad-6c38-4714-9907-b161f30ec0ff

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43

open AHU.UnionFind

namespace Lemma41Helper

lemma anc_zero {V : Type*} (f : V → Option V) (v : V) : anc f v 0 = some v := rfl

lemma anc_succ {V : Type*} (f : V → Option V) (v : V) (d : ℕ) :
    anc f v (d + 1) = (anc f v d).bind f := rfl

lemma anc_add {V : Type*} (f : V → Option V) (v : V) (d₁ d₂ : ℕ) :
    anc f v (d₁ + d₂) = (anc f v d₁).bind (fun u => anc f u d₂) := by
  induction d₂ with
  | zero =>
    simp [anc]
  | succ d₂ ih =>
    rw [← Nat.add_assoc, anc_succ, ih, Option.bind_assoc]
    rfl

lemma anc_succ_left {V : Type*} (f : V → Option V) (v : V) (d : ℕ) :
    anc f v (d + 1) = (f v).bind (fun u => anc f u d) := by
  rw [Nat.add_comm, anc_add]
  rfl

lemma anc_eq_some_of_add {V : Type*} {f : V → Option V} {v u w : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some u) (h₂ : anc f u d₂ = some w) :
    anc f v (d₁ + d₂) = some w := by
  rw [anc_add, h₁]
  exact h₂

lemma anc_none_of_root {V : Type*} {f : V → Option V} {r : V} (hr : f r = none)
    {d : ℕ} (hd : 0 < d) : anc f r d = none := by
  cases d with
  | zero => omega
  | succ d =>
    rw [anc_succ_left, hr]
    rfl

lemma anc_root_unique {V : Type*} {f : V → Option V} {v r₁ r₂ : V} {d₁ d₂ : ℕ}
    (h₁ : anc f v d₁ = some r₁) (h₂ : anc f v d₂ = some r₂)
    (hr₁ : f r₁ = none) (hr₂ : f r₂ = none) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  by_cases hlt : d₁ < d₂
  · have hsub : d₁ + (d₂ - d₁) = d₂ := by omega
    rw [← hsub, anc_add, h₁] at h₂
    have hnone := anc_none_of_root hr₁ (d := d₂ - d₁) (by omega)
    simp [hnone] at h₂
  · by_cases hgt : d₂ < d₁
    · have hsub : d₂ + (d₁ - d₂) = d₁ := by omega
      rw [← hsub, anc_add, h₂] at h₁
      have hnone := anc_none_of_root hr₂ (d := d₁ - d₂) (by omega)
      simp [hnone] at h₁
    · have heq : d₁ = d₂ := by omega
      subst heq
      rw [h₁] at h₂
      exact ⟨rfl, Option.some.inj h₂⟩

lemma isDesc_refl {V : Type*} (f : V → Option V) (v : V) : IsDesc f v v :=
  ⟨0, rfl⟩

lemma isDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h₁ : IsDesc f u v) (h₂ : IsDesc f v w) : IsDesc f u w := by
  rcases h₁ with ⟨d₁, hd₁⟩
  rcases h₂ with ⟨d₂, hd₂⟩
  exact ⟨d₁ + d₂, anc_eq_some_of_add hd₁ hd₂⟩

lemma treeVerts_disjoint {V : Type*} [Fintype V] {f : V → Option V} {r₁ r₂ : V}
    (hr₁ : f r₁ = none) (hr₂ : f r₂ = none) (hne : r₁ ≠ r₂) :
    Disjoint (treeVerts f r₁) (treeVerts f r₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [treeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  rcases hw₁ with ⟨d₁, hd₁⟩
  rcases hw₂ with ⟨d₂, hd₂⟩
  exact hne (anc_root_unique hd₁ hd₂ hr₁ hr₂).2

def IsForest {n : ℕ} (f : Fin n → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ r : Fin n, f r = none ∧ IsDesc f v r

lemma anc_self_imp_zero {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v : Fin n} {d : ℕ} (h : anc f v d = some v) : d = 0 := by
  by_contra hd0
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  rcases hf v with ⟨r, hr, k, hk⟩
  have hk2 : anc f v (d + k) = some r := anc_eq_some_of_add h hk
  have heq := (anc_root_unique hk hk2 hr hr).1
  omega

lemma anc_le_of_eq_some {V : Type*} {f : V → Option V} {v w : V} {d i : ℕ}
    (h : anc f v d = some w) (hi : i ≤ d) :
    ∃ u : V, anc f v i = some u ∧ anc f u (d - i) = some w := by
  have hsub : i + (d - i) = d := by omega
  rw [← hsub, anc_add] at h
  cases hanc : anc f v i with
  | none =>
    rw [hanc] at h
    simp at h
  | some u =>
    rw [hanc] at h
    exact ⟨u, rfl, h⟩

lemma anc_dist_lt_n {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f v d = some w) : d < n := by
  classical
  have hget : ∀ i : Fin (d + 1), ∃ u : Fin n, anc f v i.val = some u := by
    intro i
    rcases anc_le_of_eq_some h (Nat.le_of_lt_succ i.isLt) with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  choose g hg using hget
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · rcases anc_le_of_eq_some (hg j) (Nat.le_of_lt hlt) with ⟨u, hu, hdiff⟩
      rw [hg i] at hu
      have hu_eq : g i = u := Option.some.inj hu
      rw [← hu_eq, hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
    · exact hne (Fin.ext heq)
    · rcases anc_le_of_eq_some (hg i) (Nat.le_of_lt hgt) with ⟨u, hu, hdiff⟩
      rw [hg j] at hu
      have hu_eq : g j = u := Option.some.inj hu
      rw [← hu_eq, ← hij] at hdiff
      have hzero := anc_self_imp_zero hf hdiff
      omega
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

lemma le_height_of_anc_gen {V : Type*} [Fintype V] {f : V → Option V} {v w : V} {d : ℕ}
    (hd : d ≤ Fintype.card V) (h : anc f w d = some v) : d ≤ height f v := by
  classical
  unfold height
  exact Nat.le_findGreatest hd ⟨w, h⟩

lemma exists_anc_height_gen {V : Type*} [Fintype V] (f : V → Option V) (v : V) :
    ∃ w : V, anc f w (height f v) = some v := by
  classical
  unfold height
  exact Nat.findGreatest_spec (P := fun d => ∃ w : V, anc f w d = some v) (m := 0) (Nat.zero_le _) ⟨v, rfl⟩

lemma le_height_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    {v w : Fin n} {d : ℕ} (h : anc f w d = some v) : d ≤ height f v :=
  le_height_of_anc_gen (by simpa using Nat.le_of_lt (anc_dist_lt_n hf h)) h

lemma height_le_iff {n : ℕ} {f : Fin n → Option (Fin n)} (hf : IsForest f)
    (v : Fin n) (m : ℕ) :
    height f v ≤ m ↔ ∀ (w : Fin n) (d : ℕ), anc f w d = some v → d ≤ m := by
  constructor
  · intro hm w d h
    exact le_trans (le_height_of_anc hf h) hm
  · intro h
    rcases exists_anc_height_gen f v with ⟨w, hw⟩
    exact h w _ hw

lemma isRootPath_mem_desc {n : ℕ} {f : Fin n → Option (Fin n)} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath f i l) (hl : l.getLast? = some r) :
    f r = none ∧ (∀ w ∈ l, IsDesc f w r) ∧ (∀ w ∈ l, w ≠ r → f w ≠ none) := by
  induction hp with
  | @root v hv =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨hv, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact isDesc_refl f w
    · intro w hw hne
      simp only [List.mem_singleton] at hw
      exact (hne hw).elim
  | @step v u l' hvu hp' ih =>
    have hne_nil : l' ≠ [] := by
      cases hp' <;> simp
    have hl' : l'.getLast? = some r := by
      cases l' with
      | nil => exact (hne_nil rfl).elim
      | cons a t => simpa using hl
    rcases ih hl' with ⟨hr, hdesc, hnonroot⟩
    refine ⟨hr, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hu_mem : u ∈ l' := by
          cases hp' <;> simp
        rcases hdesc u hu_mem with ⟨d, hd⟩
        exact ⟨d + 1, by rw [anc_succ_left, hvu]; exact hd⟩
      · exact hdesc w hw'
    · intro w hw hne
      rcases List.mem_cons.mp hw with rfl | hw'
      · simp [hvu]
      · exact hnonroot w hw' hne

lemma compress_father_none_iff {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r) (v : Fin n) :
    (s.compress l r).father v = none ↔ s.father v = none := by
  rcases isRootPath_mem_desc hp hl with ⟨_, _, hnonroot⟩
  simp only [State.compress]
  by_cases h : v ∈ l ∧ v ≠ r
  · rw [if_pos h]
    constructor
    · intro hc; simp at hc
    · intro hv; exact (hnonroot v h.1 h.2 hv).elim
  · rw [if_neg h]

lemma compress_anc_le {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {v r' : Fin n} {d : ℕ} (hr' : s.father r' = none) (h : anc s.father v d = some r') :
    ∃ d' ≤ d, anc (s.compress l r).father v d' = some r' := by
  rcases isRootPath_mem_desc hp hl with ⟨hr, hdesc, _⟩
  induction d generalizing v with
  | zero =>
    simp only [anc, Option.some.injEq] at h
    subst h
    exact ⟨0, le_rfl, rfl⟩
  | succ d ih =>
    rw [anc_succ_left] at h
    cases hfv : s.father v with
    | none =>
      rw [hfv] at h; simp at h
    | some u =>
      rw [hfv] at h
      simp only [Option.bind_some] at h
      by_cases hmem : v ∈ l ∧ v ≠ r
      · rcases hdesc v hmem.1 with ⟨dv, hdv⟩
        have hv_r' : anc s.father v (d + 1) = some r' := by
          rw [anc_succ_left, hfv]; exact h
        have hrr' : r = r' := (anc_root_unique hdv hv_r' hr hr').2
        subst hrr'
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le d), ?_⟩
        rw [anc_succ_left]
        simp [State.compress, hmem, anc]
      · rcases ih h with ⟨d', hd'le, hd'⟩
        refine ⟨d' + 1, Nat.succ_le_succ hd'le, ?_⟩
        have hfv' : (s.compress l r).father v = some u := by
          simp [State.compress, hmem, hfv]
        rw [anc_succ_left, hfv']
        exact hd'

lemma compress_anc_imp_desc {n : ℕ} {s : State n} {i r : Fin n} {l : List (Fin n)}
    (hp : IsRootPath s.father i l) (hl : l.getLast? = some r)
    {v u : Fin n} {d : ℕ} (h : anc (s.compress l r).father v d = some u) :
    IsDesc s.father v u := by
  rcases isRootPath_mem_desc hp hl with ⟨_, hdesc, _⟩
  induction d generalizing v with
  | zero =>
    simp only [anc, Option.some.injEq] at h
    subst h
    exact isDesc_refl s.father v
  | succ d ih =>
    rw [anc_succ_left] at h
    cases hfv : (s.compress l r).father v with
    | none =>
      rw [hfv] at h; simp at h
    | some w =>
      rw [hfv] at h
      simp only [Option.bind_some] at h
      have hwu : IsDesc s.father w u := ih h
      have hvw : IsDesc s.father v w := by
        simp only [State.compress] at hfv
        by_cases hmem : v ∈ l ∧ v ≠ r
        · rw [if_pos hmem] at hfv
          have hwr : r = w := Option.some.inj hfv
          subst hwr
          exact hdesc v hmem.1
        · rw [if_neg hmem] at hfv
          exact ⟨1, by rw [anc_succ_left, hfv]; rfl⟩
      exact isDesc_trans hvw hwu

lemma link_anc_of_anc {n : ℕ} {f : Fin n → Option (Fin n)} {small large : Fin n}
    (hsmall : f small = none) {w v : Fin n} {d : ℕ} (h : anc f w d = some v) :
    anc (Function.update f small (some large)) w d = some v := by
  induction d generalizing w with
  | zero => exact h
  | succ d ih =>
    rw [anc_succ_left] at h ⊢
    cases hfw : f w with
    | none => rw [hfw] at h; simp at h
    | some u =>
      rw [hfw] at h
      simp only [Option.bind_some] at h
      have hne : w ≠ small := by
        intro heq; subst heq; rw [hsmall] at hfw; simp at hfw
      rw [Function.update_of_ne hne, hfw]
      exact ih h

lemma link_anc_root_cases {n : ℕ} {f : Fin n → Option (Fin n)} {small large r' : Fin n}
    (_hsmall : f small = none) (hlarge : f large = none) (hne : small ≠ large)
    (_hr' : f r' = none) (_hr'ne : r' ≠ small)
    {w : Fin n} {d : ℕ} (h : anc (Function.update f small (some large)) w d = some r') :
    anc f w d = some r' ∨ (r' = large ∧ ∃ d', d = d' + 1 ∧ anc f w d' = some small) := by
  induction d generalizing w with
  | zero => exact Or.inl h
  | succ d ih =>
    rw [anc_succ_left] at h
    by_cases hws : w = small
    · subst hws
      rw [Function.update_self] at h
      simp only [Option.bind_some] at h
      have hflarge : Function.update f w (some large) large = none := by
        rw [Function.update_of_ne (Ne.symm hne), hlarge]
      cases d with
      | zero =>
        simp only [anc, Option.some.injEq] at h
        exact Or.inr ⟨h.symm, 0, rfl, rfl⟩
      | succ d' =>
        rw [anc_none_of_root hflarge (Nat.succ_pos d')] at h
        simp at h
    · rw [Function.update_of_ne hws] at h
      cases hfw : f w with
      | none => rw [hfw] at h; simp at h
      | some u =>
        rw [hfw] at h
        simp only [Option.bind_some] at h
        rcases ih h with h1 | ⟨hr'l, d', hd', hu⟩
        · exact Or.inl (by rw [anc_succ_left, hfw]; exact h1)
        · refine Or.inr ⟨hr'l, d' + 1, by omega, ?_⟩
          rw [anc_succ_left, hfw]
          exact hu

structure ForestInv {n : ℕ} (s : State n) : Prop where
  isForest : IsForest s.father
  count_eq : ∀ r : Fin n, s.father r = none → s.count r = (treeVerts s.father r).card
  size_ge_pow : ∀ r : Fin n, s.father r = none → 2 ^ height s.father r ≤ (treeVerts s.father r).card

lemma forestInv_init (n : ℕ) : ForestInv (init n) where
  isForest := fun v => ⟨v, rfl, isDesc_refl _ v⟩
  count_eq := by
    intro r _
    have htv : treeVerts (init n).father r = {r} := by
      ext w
      simp only [treeVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨d, hd⟩
        cases d with
        | zero => exact Option.some.inj hd
        | succ d => rw [anc_succ_left] at hd; simp [init] at hd
      · rintro rfl; exact isDesc_refl _ w
    rw [htv]
    simp [init]
  size_ge_pow := by
    intro r _
    have hhf : IsForest (init n).father := fun v => ⟨v, rfl, isDesc_refl _ v⟩
    have hh0 : height (init n).father r ≤ 0 := by
      rw [height_le_iff hhf]
      intro w d hd
      cases d with
      | zero => exact le_rfl
      | succ d => rw [anc_succ_left] at hd; simp [init] at hd
    have hh : height (init n).father r = 0 := Nat.le_zero.mp hh0
    rw [hh, pow_zero]
    have hmem : r ∈ treeVerts (init n).father r := by
      simp [treeVerts, isDesc_refl]
    exact Finset.one_le_card.mpr ⟨r, hmem⟩

lemma forestInv_step {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {ins : Instr n}
    (hinv : ForestInv s) (hstep : Step pc tie m s ins cost m' s') :
    ForestInv s' := by
  cases hstep with
  | @find i r l hp hl =>
    cases pc with
    | false => simpa using hinv
    | true =>
      simp only [ite_true]
      have hroot_iff := compress_father_none_iff hp hl
      have hforest' : IsForest (s.compress l r).father := by
        intro v
        rcases hinv.isForest v with ⟨r', hr', d, hd⟩
        rcases compress_anc_le hp hl hr' hd with ⟨d', _, hd'⟩
        exact ⟨r', (hroot_iff r').mpr hr', d', hd'⟩
      have htv : ∀ r', s.father r' = none → treeVerts (s.compress l r).father r' = treeVerts s.father r' := by
        intro r' hr'
        ext w
        simp only [treeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d, hd⟩
          exact compress_anc_imp_desc hp hl hd
        · rintro ⟨d, hd⟩
          rcases compress_anc_le hp hl hr' hd with ⟨d', _, hd'⟩
          exact ⟨d', hd'⟩
      refine ⟨hforest', ?_, ?_⟩
      · intro r' hr'
        have hr's : s.father r' = none := (hroot_iff r').mp hr'
        rw [htv r' hr's]
        exact hinv.count_eq r' hr's
      · intro r' hr'
        have hr's : s.father r' = none := (hroot_iff r').mp hr'
        rw [htv r' hr's]
        have hhle : height (s.compress l r).father r' ≤ height s.father r' := by
          rw [height_le_iff hforest']
          intro w d' hd'
          rcases compress_anc_imp_desc hp hl hd' with ⟨d, hd⟩
          rcases compress_anc_le hp hl hr's hd with ⟨d'', hd''le, hd''⟩
          have heq := (anc_root_unique hd' hd'' hr' hr').1
          rw [heq]
          exact le_trans hd''le (le_height_of_anc hinv.isForest hd)
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hhle) (hinv.size_ge_pow r' hr's)
  | @union i j k ri rj hri hrj hne _ =>
    set sl := s.smallLarge ri rj (tie m)
    set small := sl.1
    set large := sl.2
    have hsl : (small = ri ∧ large = rj ∧ s.count ri ≤ s.count rj) ∨
               (small = rj ∧ large = ri ∧ s.count rj ≤ s.count ri) := by
      dsimp only [small, large, sl, State.smallLarge]
      split_ifs with h1 h2 h3
      · exact Or.inl ⟨rfl, rfl, Nat.le_of_lt h1⟩
      · exact Or.inr ⟨rfl, rfl, Nat.le_of_lt h2⟩
      · exact Or.inl ⟨rfl, rfl, by omega⟩
      · exact Or.inr ⟨rfl, rfl, by omega⟩
    have hsmall : s.father small = none := by
      rcases hsl with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> rw [hs] <;> [exact hri.1; exact hrj.1]
    have hlarge : s.father large = none := by
      rcases hsl with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ <;> rw [hl] <;> [exact hrj.1; exact hri.1]
    have hsl_ne : small ≠ large := by
      rcases hsl with ⟨hs, hl, _⟩ | ⟨hs, hl, _⟩ <;> rw [hs, hl] <;> [exact hne; exact Ne.symm hne]
    have hcnt_le : s.count small ≤ s.count large := by
      rcases hsl with ⟨hs, hl, hle⟩ | ⟨hs, hl, hle⟩ <;> rw [hs, hl] <;> exact hle
    have hroot_iff : ∀ r', (s.link small large k).father r' = none ↔ s.father r' = none ∧ r' ≠ small := by
      intro r'
      simp only [State.link]
      by_cases h : r' = small
      · subst h
        simp [Function.update_self]
      · rw [Function.update_of_ne h]
        simp [h]
    have hforest' : IsForest (s.link small large k).father := by
      intro v
      rcases hinv.isForest v with ⟨r', hr', d, hd⟩
      have hd' : anc (s.link small large k).father v d = some r' :=
        link_anc_of_anc (large := large) hsmall hd
      by_cases h : r' = small
      · subst h
        refine ⟨large, (hroot_iff large).mpr ⟨hlarge, Ne.symm hsl_ne⟩, d + 1, ?_⟩
        rw [anc_succ, hd']
        simp [State.link, Function.update_self]
      · exact ⟨r', (hroot_iff r').mpr ⟨hr', h⟩, d, hd'⟩
    have htv_ne : ∀ r', s.father r' = none → r' ≠ small → r' ≠ large →
        treeVerts (s.link small large k).father r' = treeVerts s.father r' := by
      intro r' hr' hne_s hne_l
      ext w
      simp only [treeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d, hd⟩
        rcases link_anc_root_cases hsmall hlarge hsl_ne hr' hne_s hd with h1 | ⟨rfl, _⟩
        · exact ⟨d, h1⟩
        · exact (hne_l rfl).elim
      · rintro ⟨d, hd⟩
        exact ⟨d, link_anc_of_anc hsmall hd⟩
    have htv_large : treeVerts (s.link small large k).father large =
        treeVerts s.father large ∪ treeVerts s.father small := by
      ext w
      simp only [treeVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d, hd⟩
        rcases link_anc_root_cases hsmall hlarge hsl_ne hlarge (Ne.symm hsl_ne) hd with h1 | ⟨_, d', _, h2⟩
        · exact Or.inl ⟨d, h1⟩
        · exact Or.inr ⟨d', h2⟩
      · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
        · exact ⟨d, link_anc_of_anc hsmall hd⟩
        · refine ⟨d + 1, ?_⟩
          have hd' : anc (s.link small large k).father w d = some small :=
            link_anc_of_anc (large := large) hsmall hd
          rw [anc_succ, hd']
          simp [State.link, Function.update_self]
    have hcard_large : (treeVerts (s.link small large k).father large).card =
        (treeVerts s.father large).card + (treeVerts s.father small).card := by
      rw [htv_large, Finset.card_union_of_disjoint (treeVerts_disjoint hlarge hsmall (Ne.symm hsl_ne))]
    refine ⟨hforest', ?_, ?_⟩
    · intro r' hr'
      rcases (hroot_iff r').mp hr' with ⟨hr's, hne_s⟩
      by_cases hrl : r' = large
      · subst hrl
        rw [hcard_large, ← hinv.count_eq large hlarge, ← hinv.count_eq small hsmall]
        simp [State.link, Function.update_self]
      · rw [htv_ne r' hr's hne_s hrl]
        simp only [State.link, Function.update_of_ne hrl]
        exact hinv.count_eq r' hr's
    · intro r' hr'
      rcases (hroot_iff r').mp hr' with ⟨hr's, hne_s⟩
      by_cases hrl : r' = large
      · subst hrl
        rw [hcard_large]
        have hhle : height (s.link small large k).father large ≤
            max (height s.father large) (height s.father small + 1) := by
          rw [height_le_iff hforest']
          intro w d hd
          rcases link_anc_root_cases hsmall hlarge hsl_ne hlarge (Ne.symm hsl_ne) hd with h1 | ⟨_, d', rfl, h2⟩
          · exact le_trans (le_height_of_anc hinv.isForest h1) (le_max_left _ _)
          · exact le_trans (Nat.succ_le_succ (le_height_of_anc hinv.isForest h2)) (le_max_right _ _)
        rcases max_cases (height s.father large) (height s.father small + 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax] at hhle
          calc 2 ^ height (s.link small large k).father large
              ≤ 2 ^ height s.father large := Nat.pow_le_pow_right (by norm_num) hhle
            _ ≤ (treeVerts s.father large).card := hinv.size_ge_pow large hlarge
            _ ≤ (treeVerts s.father large).card + (treeVerts s.father small).card := Nat.le_add_right _ _
        · rw [hmax] at hhle
          have hcard_le : (treeVerts s.father small).card ≤ (treeVerts s.father large).card := by
            rw [← hinv.count_eq small hsmall, ← hinv.count_eq large hlarge]
            exact hcnt_le
          calc 2 ^ height (s.link small large k).father large
              ≤ 2 ^ (height s.father small + 1) := Nat.pow_le_pow_right (by norm_num) hhle
            _ = 2 ^ height s.father small * 2 := by rw [pow_succ]
            _ ≤ (treeVerts s.father small).card * 2 := Nat.mul_le_mul_right 2 (hinv.size_ge_pow small hsmall)
            _ ≤ (treeVerts s.father large).card + (treeVerts s.father small).card := by omega
      · rw [htv_ne r' hr's hne_s hrl]
        have hhle : height (s.link small large k).father r' ≤ height s.father r' := by
          rw [height_le_iff hforest']
          intro w d hd
          rcases link_anc_root_cases hsmall hlarge hsl_ne hr's hne_s hd with h1 | ⟨rfl, _⟩
          · exact le_height_of_anc hinv.isForest h1
          · exact (hrl rfl).elim
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hhle) (hinv.size_ge_pow r' hr's)

lemma forestInv_run {n : ℕ} {pc : Bool} {tie : ℕ → Bool} {m : ℕ}
    {s s' : State n} {σ : List (Instr n)} {cost : ℕ}
    (hinv : ForestInv s) (hrun : RunWith pc tie m s σ cost s') :
    ForestInv s' := by
  induction hrun with
  | nil _ _ => exact hinv
  | cons hstep _ ih => exact ih (forestInv_step hinv hstep)

end Lemma41Helper

theorem solution {n : ℕ} (pc : Bool) (tie : ℕ → Bool) (σ : List (Instr n)) (cost : ℕ)
    (s : State n) (hrun : RunWith pc tie 0 (init n) σ cost s)
    (r : Fin n) (hr : s.father r = none) (h : ℕ) (hh : h ≤ height s.father r) :
    2 ^ h ≤ (treeVerts s.father r).card := by
  have hinv := Lemma41Helper.forestInv_run (Lemma41Helper.forestInv_init n) hrun
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hh) (hinv.size_ge_pow r hr)
