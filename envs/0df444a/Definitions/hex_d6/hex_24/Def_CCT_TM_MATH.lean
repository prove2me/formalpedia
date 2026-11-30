-- Prove2me | Definitions.hex_d6.hex_24.Def_CCT_TM_MATH
-- name    : CCT_TM_MATH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:09.285485+00:00
-- url     : https://prove2.me/theorems/d6248651-36d3-4f44-bc9b-4def6009ce37
-- title:
--   Run records of the terminal machine yield legal constructions
-- statement:
--   Combinatorial core: a concrete run record of the merge rounds (representative maps, merge relation, join parents, sorted tails, greedy cover, final guide parents) determines a legal construction in the sense of Section 2 whose terminal set equals the set marked by the machine, and the guide parents form a tree rooted at a dummy vertex.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.HV.mtLC
open ChenCapacityTerminals.Exact

section Part
variable (G : Network) (τ : ℝ)

def mreach (P : Parts) (A B : Finset ℕ) : Prop :=
  quotientReach G τ P A B ∧ quotientReach G τ P B A

noncomputable def Mg (P : Parts) (A : Finset ℕ) : Finset ℕ := (sccParts G τ P A).biUnion id

lemma mem_scc {P : Parts} {A B : Finset ℕ} :
    B ∈ sccParts G τ P A ↔ B ∈ P ∧ mreach G τ P A B := by
  classical
  unfold sccParts mreach
  simp [Finset.mem_filter]

lemma mreach_refl (P : Parts) (A : Finset ℕ) : mreach G τ P A A :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma mreach_symm {P : Parts} {A B : Finset ℕ} (h : mreach G τ P A B) : mreach G τ P B A :=
  ⟨h.2, h.1⟩

lemma mreach_trans {P : Parts} {A B C : Finset ℕ} (h : mreach G τ P A B)
    (h' : mreach G τ P B C) : mreach G τ P A C :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma mergeRound_eq (P : Parts) : mergeRound G τ P = P.image (Mg G τ P) := rfl

lemma partition_eq {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hA : A ∈ P) (hB : B ∈ P) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.2.2 A hA B hB h) hxA hxB

lemma partition_exists {V : Finset ℕ} {P : Parts} (hP : Partition V P) {x : ℕ}
    (hx : x ∈ V) : ∃ A ∈ P, x ∈ A := by
  have := hP.2.1 ▸ hx
  simpa using this

lemma partition_sub {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A : Finset ℕ}
    (hA : A ∈ P) : A ⊆ V := (hP.1 A hA).2

lemma self_sub_Mg {P : Parts} {A : Finset ℕ} (hA : A ∈ P) : A ⊆ Mg G τ P A := by
  intro x hx
  unfold Mg
  simp only [Finset.mem_biUnion, id]
  exact ⟨A, (mem_scc G τ).2 ⟨hA, mreach_refl G τ P A⟩, hx⟩

lemma scc_of_meet {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hB : B ∈ P) {x : ℕ} (hxB : x ∈ B) (hxM : x ∈ Mg G τ P A) :
    B ∈ sccParts G τ P A := by
  unfold Mg at hxM
  simp only [Finset.mem_biUnion, id] at hxM
  obtain ⟨B', hB', hx'⟩ := hxM
  have hB'P := ((mem_scc G τ).1 hB').1
  rw [partition_eq hP hB hB'P hxB hx']
  exact hB'

lemma sub_Mg_iff {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hB : B ∈ P) : B ⊆ Mg G τ P A ↔ mreach G τ P A B := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (hP.1 B hB).1
    exact ((mem_scc G τ).1 (scc_of_meet G τ hP hB hx (h hx))).2
  · intro h x hx
    unfold Mg
    simp only [Finset.mem_biUnion, id]
    exact ⟨B, (mem_scc G τ).2 ⟨hB, h⟩, hx⟩

lemma Mg_eq_of_mreach {P : Parts} {A A' : Finset ℕ} (h : mreach G τ P A A') :
    Mg G τ P A = Mg G τ P A' := by
  have : sccParts G τ P A = sccParts G τ P A' := by
    ext B
    rw [mem_scc, mem_scc]
    constructor
    · rintro ⟨hB, hAB⟩; exact ⟨hB, mreach_trans G τ (mreach_symm G τ h) hAB⟩
    · rintro ⟨hB, hAB⟩; exact ⟨hB, mreach_trans G τ h hAB⟩
  unfold Mg; rw [this]

lemma Mg_sub {V : Finset ℕ} {P : Parts} (hP : Partition V P) (A : Finset ℕ) :
    Mg G τ P A ⊆ V := by
  intro x hx
  unfold Mg at hx
  simp only [Finset.mem_biUnion, id] at hx
  obtain ⟨B, hB, hx⟩ := hx
  exact partition_sub hP ((mem_scc G τ).1 hB).1 hx

lemma partition_mergeRound {V : Finset ℕ} {P : Parts} (hP : Partition V P) :
    Partition V (mergeRound G τ P) := by
  rw [mergeRound_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨x, hx⟩ := (hP.1 A hA).1
    exact ⟨⟨x, self_sub_Mg G τ hA hx⟩, Mg_sub G τ hP A⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨C, ⟨A, hA, rfl⟩, hx⟩; exact Mg_sub G τ hP A hx
    · intro hx
      obtain ⟨A, hA, hxA⟩ := partition_exists hP hx
      exact ⟨_, ⟨A, hA, rfl⟩, self_sub_Mg G τ hA hxA⟩
  · intro C hC C' hC' hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hC'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨B, hB, hxB⟩ := partition_exists hP (Mg_sub G τ hP A hx)
    have h1 := ((mem_scc G τ).1 (scc_of_meet G τ hP hB hxB hx)).2
    have h2 := ((mem_scc G τ).1 (scc_of_meet G τ hP hB hxB hx')).2
    exact hne (Mg_eq_of_mreach G τ (mreach_trans G τ h1 (mreach_symm G τ h2)))

lemma mem_mergeRound {P : Parts} {A : Finset ℕ} (hA : A ∈ P) :
    Mg G τ P A ∈ mergeRound G τ P := Finset.mem_image.2 ⟨A, hA, rfl⟩

end Part

section Seq
variable (G : Network) (τ : ℝ)

noncomputable def P0 : Parts := G.vertices.image (fun v => ({v} : Finset ℕ))

noncomputable def Ps (i : ℕ) : Parts := (mergeRound G τ)^[i] (P0 G)

lemma Ps_zero : Ps G τ 0 = P0 G := rfl

lemma Ps_succ (i : ℕ) : Ps G τ (i + 1) = mergeRound G τ (Ps G τ i) := by
  unfold Ps; rw [Function.iterate_succ_apply']

lemma partition_P0 : Partition G.vertices (P0 G) := by
  unfold P0
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨⟨v, by simp⟩, by simpa using hv⟩
  · ext x; simp
  · intro A hA B hB hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hB
    simp only [Finset.disjoint_singleton]
    intro h; exact hne (by rw [h])

lemma partition_Ps (i : ℕ) : Partition G.vertices (Ps G τ i) := by
  induction i with
  | zero => exact partition_P0 G
  | succ i ih => rw [Ps_succ]; exact partition_mergeRound G τ ih

lemma coarsen1 {i : ℕ} {A : Finset ℕ} (hA : A ∈ Ps G τ i) :
    ∃ B ∈ Ps G τ (i + 1), A ⊆ B := by
  rw [Ps_succ]; exact ⟨_, mem_mergeRound G τ hA, self_sub_Mg G τ hA⟩

lemma coarsen {i j : ℕ} (hij : i ≤ j) {A : Finset ℕ} (hA : A ∈ Ps G τ i) :
    ∃ B ∈ Ps G τ j, A ⊆ B := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨A, hA, le_rfl⟩
  | succ j _ ih =>
    obtain ⟨B, hB, hAB⟩ := ih
    obtain ⟨B', hB', hBB'⟩ := coarsen1 G τ hB
    exact ⟨B', hB', hAB.trans hBB'⟩

lemma part_nonempty {i : ℕ} {A : Finset ℕ} (hA : A ∈ Ps G τ i) : A.Nonempty :=
  ((partition_Ps G τ i).1 A hA).1

lemma coarsen_unique {i j : ℕ} (hij : i ≤ j) {A B : Finset ℕ} (hA : A ∈ Ps G τ i)
    (hB : B ∈ Ps G τ j) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B := by
  obtain ⟨B', hB', hAB'⟩ := coarsen G τ hij hA
  rw [partition_eq (partition_Ps G τ j) hB hB' hxB (hAB' hxA)]
  exact hAB'

lemma persist {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {A : Finset ℕ}
    (ha : A ∈ Ps G τ a) (hc : A ∈ Ps G τ c) : A ∈ Ps G τ b := by
  obtain ⟨x, hx⟩ := part_nonempty G τ ha
  obtain ⟨B, hB, hAB⟩ := coarsen G τ hab ha
  have hBA := coarsen_unique G τ hbc hB hc (hAB hx) hx
  rwa [Finset.Subset.antisymm hAB hBA]

end Seq

section Rounds
variable (G : Network) (τ : ℝ)

lemma card_mergeRound_lt {V : Finset ℕ} {P : Parts} (hP : Partition V P)
    (h : (mergeRound G τ P \ P).Nonempty) : (mergeRound G τ P).card < P.card := by
  rw [mergeRound_eq]
  rcases (Finset.card_image_le (s := P) (f := Mg G τ P)).lt_or_eq with h1 | h1
  · exact h1
  exfalso
  have hinj := Finset.card_image_iff.1 h1
  obtain ⟨C, hC⟩ := h
  rw [Finset.mem_sdiff] at hC
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC.1
  apply hC.2
  have : Mg G τ P A = A := by
    apply Finset.Subset.antisymm _ (self_sub_Mg G τ hA)
    intro x hx
    unfold Mg at hx
    simp only [Finset.mem_biUnion, id] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    have hB' := (mem_scc G τ).1 hB
    have : B = A := hinj hB'.1 hA (Mg_eq_of_mreach G τ (mreach_symm G τ hB'.2))
    rwa [← this]
  change Mg G τ P A ∈ P
  rwa [this]

lemma newSources_sub (P : Parts) : newSources G τ P ⊆ mergeRound G τ P \ P := by
  classical
  intro C hC
  unfold newSources at hC
  rw [Finset.mem_filter] at hC
  exact Finset.mem_sdiff.2 ⟨hC.1, hC.2.1⟩

lemma exists_stop (k : ℕ) : ∃ i, 1 ≤ i ∧ (newSources G τ (Ps G τ (i - 1))).card ≤ k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i, (Ps G τ i).card + i ≤ (Ps G τ 0).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := hcon (i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have hne : (newSources G τ (Ps G τ i)).Nonempty :=
        Finset.card_pos.1 (by omega)
      have := card_mergeRound_lt G τ (partition_Ps G τ i)
        (hne.mono (newSources_sub G τ _))
      rw [Ps_succ]; omega
  have := key ((Ps G τ 0).card + 1)
  omega

end Rounds

section Rep
variable (G : Network) (τ : ℝ)

def genuine (C : Finset ℕ) : Prop := ∃ i, C ∈ Ps G τ (i + 1) ∧ C ∉ Ps G τ i

open Classical in
noncomputable def gi (C : Finset ℕ) : ℕ := if h : genuine G τ C then Nat.find h else 0

noncomputable def childrenOf (C : Finset ℕ) : Parts :=
  by classical exact (Ps G τ (gi G τ C)).filter (· ⊆ C)

open Classical in
noncomputable def heavyOf (C : Finset ℕ) : Finset ℕ :=
  if h : (childrenOf G τ C).Nonempty then
    Classical.choose (Finset.exists_max_image (childrenOf G τ C) Finset.card h)
  else C

lemma gi_spec {C : Finset ℕ} (h : genuine G τ C) :
    C ∈ Ps G τ (gi G τ C + 1) ∧ C ∉ Ps G τ (gi G τ C) := by
  classical
  unfold gi; rw [dif_pos h]; exact Nat.find_spec h

lemma gi_le {C : Finset ℕ} {i : ℕ} (hi : C ∈ Ps G τ (i + 1)) (hi' : C ∉ Ps G τ i) :
    gi G τ C ≤ i := by
  classical
  have h : genuine G τ C := ⟨i, hi, hi'⟩
  unfold gi; rw [dif_pos h]; exact Nat.find_min' h ⟨hi, hi'⟩

lemma gi_eq {C : Finset ℕ} {i : ℕ} (hi : C ∈ Ps G τ (i + 1)) (hi' : C ∉ Ps G τ i) :
    gi G τ C = i := by
  have h : genuine G τ C := ⟨i, hi, hi'⟩
  have h1 := gi_le G τ hi hi'
  obtain ⟨g1, g2⟩ := gi_spec G τ h
  by_contra hne
  have hlt : gi G τ C < i := lt_of_le_of_ne h1 hne
  exact hi' (persist G τ (by omega) (by omega) g1 hi)

lemma mem_childrenOf {C B : Finset ℕ} :
    B ∈ childrenOf G τ C ↔ B ∈ Ps G τ (gi G τ C) ∧ B ⊆ C := by
  classical
  unfold childrenOf; rw [Finset.mem_filter]

lemma childrenOf_nonempty {C : Finset ℕ} (h : genuine G τ C) :
    (childrenOf G τ C).Nonempty := by
  obtain ⟨g1, _⟩ := gi_spec G τ h
  rw [Ps_succ, mergeRound_eq] at g1
  obtain ⟨A, hA, hAC⟩ := Finset.mem_image.1 g1
  exact ⟨A, (mem_childrenOf G τ).2 ⟨hA, hAC ▸ self_sub_Mg G τ hA⟩⟩

lemma heavy_spec {C : Finset ℕ} (h : genuine G τ C) :
    heavyOf G τ C ∈ childrenOf G τ C ∧
      ∀ B ∈ childrenOf G τ C, B.card ≤ (heavyOf G τ C).card := by
  classical
  have hn := childrenOf_nonempty G τ h
  unfold heavyOf; rw [dif_pos hn]
  exact Classical.choose_spec (Finset.exists_max_image (childrenOf G τ C) Finset.card hn)

lemma heavy_card_lt {C : Finset ℕ} (h : genuine G τ C) :
    (heavyOf G τ C).card < C.card := by
  obtain ⟨hm, _⟩ := heavy_spec G τ h
  obtain ⟨hP, hsub⟩ := (mem_childrenOf G τ).1 hm
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
  intro heq; rw [heq] at hP; exact (gi_spec G τ h).2 hP

noncomputable def rep (C : Finset ℕ) : ℕ :=
  by classical exact
  if h : genuine G τ C ∧ (heavyOf G τ C).card < C.card then rep (heavyOf G τ C)
  else if h' : C.Nonempty then C.min' h' else 0
termination_by C.card
decreasing_by exact h.2

lemma rep_genuine {C : Finset ℕ} (h : genuine G τ C) : rep G τ C = rep G τ (heavyOf G τ C) := by
  rw [rep]; simp only [dif_pos (And.intro h (heavy_card_lt G τ h))]

lemma rep_mem (n : ℕ) : ∀ C : Finset ℕ, C.card ≤ n → C.Nonempty → rep G τ C ∈ C := by
  induction n with
  | zero => intro C hC hne; exact absurd (Finset.card_pos.2 hne) (by omega)
  | succ n ih =>
    intro C hC hne
    by_cases h : genuine G τ C
    · rw [rep_genuine G τ h]
      obtain ⟨hm, _⟩ := heavy_spec G τ h
      obtain ⟨hP, hsub⟩ := (mem_childrenOf G τ).1 hm
      exact hsub (ih _ (by have := heavy_card_lt G τ h; omega) (part_nonempty G τ hP))
    · rw [rep]
      simp only [h, false_and, dif_neg, not_false_eq_true, dif_pos hne]
      exact Finset.min'_mem C hne

lemma rep_mem' {C : Finset ℕ} (hne : C.Nonempty) : rep G τ C ∈ C :=
  rep_mem G τ C.card C le_rfl hne

end Rep

section BFS
variable {α : Type} (E : α → α → Prop) (H : α)

def dE : ℕ → α → Prop
  | 0, B => B = H
  | k + 1, B => ∃ A, dE k A ∧ E A B

lemma rtg_dE {B : α} (h : Relation.ReflTransGen E H B) : ∃ k, dE E H k B := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, hk, hab⟩

lemma bfs_measure (K : Set α) (hK : ∀ B ∈ K, Relation.ReflTransGen E H B) :
    ∃ f : α → ℕ, ∀ B ∈ K, B ≠ H → ∃ A, f A < f B ∧ E A B := by
  classical
  refine ⟨fun B => if h : ∃ k, dE E H k B then Nat.find h else 0, ?_⟩
  intro B hB hne
  have h := rtg_dE E H (hK B hB)
  simp only [dif_pos h]
  obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := by
    rcases hfk : Nat.find h with _ | k
    · have := Nat.find_spec h; rw [hfk] at this; exact absurd this hne
    · exact ⟨k, rfl⟩
  have hs := Nat.find_spec h
  rw [hk] at hs
  obtain ⟨A, hA, hAB⟩ := hs
  have hA' : ∃ k, dE E H k A := ⟨k, hA⟩
  refine ⟨A, ?_, hAB⟩
  simp only [dif_pos hA']
  have := Nat.find_min' hA' hA
  omega

end BFS

section Join
variable (G : Network) (τ : ℝ)

lemma genuine_repr {C : Finset ℕ} (h : genuine G τ C) :
    ∃ A0 ∈ Ps G τ (gi G τ C), C = Mg G τ (Ps G τ (gi G τ C)) A0 := by
  obtain ⟨g1, _⟩ := gi_spec G τ h
  rw [Ps_succ, mergeRound_eq] at g1
  obtain ⟨A, hA, hAC⟩ := Finset.mem_image.1 g1
  exact ⟨A, hA, hAC.symm⟩

lemma join_exists {C : Finset ℕ} (h : genuine G τ C) :
    ∃ edges : List (ℕ × Finset ℕ),
      LegalJoin G τ (rep G τ) ⟨C, childrenOf G τ C, heavyOf G τ C, edges⟩ := by
  classical
  set P := Ps G τ (gi G τ C) with hPdef
  have hPpart : Partition G.vertices P := partition_Ps G τ _
  obtain ⟨A0, hA0, hC⟩ := genuine_repr G τ h
  set K := childrenOf G τ C with hKdef
  have memK : ∀ B, B ∈ K ↔ B ∈ P ∧ mreach G τ P A0 B := by
    intro B
    rw [hKdef, mem_childrenOf]
    constructor
    · rintro ⟨hB, hsub⟩; exact ⟨hB, (sub_Mg_iff G τ hPpart hB).1 (hC ▸ hsub)⟩
    · rintro ⟨hB, hm⟩; exact ⟨hB, hC ▸ (sub_Mg_iff G τ hPpart hB).2 hm⟩
  obtain ⟨hHK, hHmax⟩ := heavy_spec G τ h
  set Hv := heavyOf G τ C with hHv
  have hpartC : Partition C K := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨hBP, hsub⟩ := (mem_childrenOf G τ).1 hB
      exact ⟨part_nonempty G τ hBP, hsub⟩
    · ext x
      simp only [Finset.mem_biUnion, id]
      constructor
      · rintro ⟨B, hB, hx⟩; exact ((mem_childrenOf G τ).1 hB).2 hx
      · intro hx
        have hx' := hx
        rw [hC] at hx'
        unfold Mg at hx'
        simp only [Finset.mem_biUnion, id] at hx'
        obtain ⟨B, hB, hxB⟩ := hx'
        exact ⟨B, (memK B).2 ((mem_scc G τ).1 hB), hxB⟩
    · intro A hA B hB hne
      exact hPpart.2.2 A ((memK A).1 hA).1 B ((memK B).1 hB).1 hne
  have hcard : 2 ≤ K.card := by
    by_contra hlt
    push Not at hlt
    have hK1 : K = {Hv} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hHK, fun B hB => ?_⟩
      exact Finset.card_le_one.1 (by omega) B hB Hv hHK
    have : C = Hv := by
      have := hpartC.2.1
      rw [hK1] at this
      simpa using this.symm
    have hHP := ((memK Hv).1 hHK).1
    rw [← this] at hHP
    exact (gi_spec G τ h).2 hHP

  let E : Finset ℕ → Finset ℕ → Prop := fun X Y => X ∈ K ∧ Y ∈ K ∧ quotientEdge G τ X Y
  have hreachK : ∀ B ∈ K, Relation.ReflTransGen E Hv B := by
    have gen : ∀ Y, quotientReach G τ P Hv Y → quotientReach G τ P Y Hv →
        Relation.ReflTransGen E Hv Y := by
      intro Y h1 h2
      induction h1 with
      | refl => exact Relation.ReflTransGen.refl
      | @tail X Y' hHX hXY ih =>
        have hXH : quotientReach G τ P X Hv :=
          Relation.ReflTransGen.head hXY h2
        have hmH := ((memK Hv).1 hHK).2
        have hXK : X ∈ K := (memK X).2 ⟨hXY.1,
          mreach_trans G τ hmH ⟨hHX, hXH⟩⟩
        have hYK : Y' ∈ K := (memK Y').2 ⟨hXY.2.1,
          mreach_trans G τ hmH ⟨hHX.tail hXY, h2⟩⟩
        exact (ih hXH).tail ⟨hXK, hYK, hXY.2.2⟩
    intro B hB
    have hm : mreach G τ P Hv B :=
      mreach_trans G τ (mreach_symm G τ ((memK Hv).1 hHK).2) ((memK B).1 hB).2
    exact gen B hm.1 hm.2
  obtain ⟨f, hf⟩ := bfs_measure E Hv {B | B ∈ K} hreachK
  have hpred : ∀ B ∈ K \ {Hv}, ∃ A u, f A < f B ∧ E A B ∧ u ∈ A ∧ τ < weight G {u} B := by
    intro B hB
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hB
    obtain ⟨A, hfA, hE⟩ := hf B hB.1 hB.2
    obtain ⟨u, hu, hw⟩ := hE.2.2.2
    exact ⟨A, u, hfA, hE, hu, hw⟩
  choose! pa wu hpa using hpred
  refine ⟨(K \ {Hv}).toList.map (fun B => (wu B, B)), ?_⟩
  refine ⟨hcard, hpartC, hHK, hHmax, rep_genuine G τ h, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_map]
    have : (Prod.snd ∘ fun B => (wu B, B)) = id := rfl
    rw [this, List.map_id]; exact Finset.nodup_toList _
  · simp only [List.map_map]
    have : (Prod.snd ∘ fun B => (wu B, B)) = id := rfl
    rw [this, List.map_id, Finset.toList_toFinset]
  · intro u B hmem
    simp only [List.mem_map, Finset.mem_toList] at hmem
    obtain ⟨B', hB', heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨_, hE, hu, hw⟩ := hpa B' hB'
    exact ⟨pa B', hE.1, hu, hE.2.2.1, hw⟩
  · intro B hB
    induction hn : f B using Nat.strong_induction_on generalizing B with
    | _ n ih =>
      by_cases hBH : B = Hv
      · rw [hBH]
      · have hB' : B ∈ K \ {Hv} := by simp [hB, hBH]
        obtain ⟨hlt, hE, hu, _⟩ := hpa B hB'
        have := ih (f (pa B)) (hn ▸ hlt) (pa B) hE.1 rfl
        refine this.tail ⟨wu B, ?_, hu⟩
        simp only [List.mem_map, Finset.mem_toList]
        exact ⟨B, hB', rfl⟩

end Join

section Guide
variable (G : Network) (τ : ℝ)

structure PreOK (c : Construction) : Prop where
  rounds_pos : 1 ≤ c.rounds
  parts : c.partitions = Ps G τ
  repr : ∀ N : Finset ℕ, N.Nonempty → c.representative N ∈ N
  joins_legal : ∀ j ∈ c.joins, LegalJoin G τ c.representative j ∧
    ∃ i < c.rounds, j.parent ∈ c.partitions (i + 1) ∧ j.parent ∉ c.partitions i ∧
      j.children = (c.partitions i).filter (fun C => C ⊆ j.parent)
  joins_nodup : (c.joins.map JoinGuide.parent).Nodup
  joins_all : ∀ i < c.rounds, ∀ C ∈ c.partitions (i + 1), C ∉ c.partitions i →
    ∃ j ∈ c.joins, j.parent = C
  fe_nodup : (c.finalEdges.map Prod.snd).Nodup
  fe_eq : (c.finalEdges.map Prod.snd).toFinset = c.partitions c.rounds \ c.finalSources G τ
  fe_wit : ∀ u Q, (u, Q) ∈ c.finalEdges → ∃ A ∈ c.partitions (c.rounds - 1),
    ∃ C ∈ c.partitions (c.rounds - 1),
      u ∈ A ∧ Disjoint A Q ∧ C ⊆ Q ∧ τ < weight G {u} C

lemma mem_guide (c : Construction) (w u : ℕ) :
    (w, u) ∈ c.guide G τ ↔
      (∃ j ∈ c.joins, ∃ e ∈ j.edges, e.1 = w ∧ c.representative e.2 = u) ∨
      (∃ e ∈ c.finalEdges, e.1 = w ∧ c.representative e.2 = u) ∨
      (∃ Q ∈ c.finalSources G τ, dummy G = w ∧ c.representative Q = u) := by
  unfold Construction.guide
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ((⟨j, hj, e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩) | ⟨Q, hQ, h1, h2⟩)
    · exact Or.inl ⟨j, hj, e, he, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, he, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨Q, hQ, h1, h2⟩)
  · rintro (⟨j, hj, e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨Q, hQ, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨j, hj, e, he, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨e, he, h1, h2⟩)
    · exact Or.inr ⟨Q, hQ, h1, h2⟩

lemma mem_finalSources (c : Construction) (Q : Finset ℕ) :
    Q ∈ c.finalSources G τ ↔ Q ∈ c.partitions c.rounds ∧
      FinalSource G τ (c.partitions (c.rounds - 1)) Q := by
  classical
  unfold Construction.finalSources; rw [Finset.mem_filter]

variable {G τ}

lemma rep_part_mem {c : Construction} (h : PreOK G τ c) {i : ℕ} {N : Finset ℕ}
    (hN : N ∈ Ps G τ i) : c.representative N ∈ N := by
  exact h.repr N (part_nonempty G τ hN)

lemma part_sub_V {i : ℕ} {N : Finset ℕ} (hN : N ∈ Ps G τ i) : N ⊆ G.vertices :=
  partition_sub (partition_Ps G τ i) hN

lemma join_round {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins) :
    gi G τ j.parent < c.rounds ∧ j.parent ∈ Ps G τ (gi G τ j.parent + 1) ∧
      j.parent ∉ Ps G τ (gi G τ j.parent) ∧
      j.children = (Ps G τ (gi G τ j.parent)).filter (fun C => C ⊆ j.parent) := by
  obtain ⟨_, i, hi, h1, h2, h3⟩ := h.joins_legal j hj
  rw [h.parts] at h1 h2 h3
  rw [gi_eq G τ h1 h2]
  exact ⟨hi, h1, h2, h3⟩

lemma join_child {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {B : Finset ℕ} : B ∈ j.children ↔ B ∈ Ps G τ (gi G τ j.parent) ∧ B ⊆ j.parent := by
  rw [(join_round h hj).2.2.2, Finset.mem_filter]

lemma join_of_new {c : Construction} (h : PreOK G τ c) {k : ℕ} (hk : k < c.rounds)
    {N : Finset ℕ} (hN : N ∈ Ps G τ (k + 1)) (hN' : N ∉ Ps G τ k) :
    ∃ j ∈ c.joins, j.parent = N ∧ gi G τ N = k := by
  have := h.joins_all k hk N (by rw [h.parts]; exact hN) (by rw [h.parts]; exact hN')
  obtain ⟨j, hj, rfl⟩ := this
  exact ⟨j, hj, rfl, gi_eq G τ hN hN'⟩

lemma chain_rep {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {B : Finset ℕ} (hB : B ∈ j.children) (hBH : B ≠ j.heavy) :
    ∀ k, gi G τ j.parent + 1 ≤ k → k ≤ c.rounds → ∀ N ∈ Ps G τ k,
      c.representative B ∈ N → c.representative N ≠ c.representative B := by
  obtain ⟨hlegal, -⟩ := h.joins_legal j hj
  obtain ⟨hr, hp1, hp2, -⟩ := join_round h hj
  obtain ⟨hBP, hBsub⟩ := (join_child h hj).1 hB
  have hrepB := rep_part_mem h hBP
  intro k hk1 hk2
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro N hN hmem
    rw [partition_eq (partition_Ps G τ _) hN hp1 hmem (hBsub hrepB), hlegal.2.2.2.2.1]
    have hH := hlegal.2.2.1
    have hHP := ((join_child h hj).1 hH).1
    have hdisj := hlegal.2.1.2.2 _ hH _ hB (Ne.symm hBH)
    intro heq
    exact Finset.disjoint_left.1 hdisj (rep_part_mem h hHP) (heq ▸ hrepB)
  | succ k hk ih =>
    intro N hN hmem
    have hV : c.representative B ∈ G.vertices := part_sub_V hBP hrepB
    obtain ⟨N', hN', hmem'⟩ := partition_exists (partition_Ps G τ k) hV
    have ih' := ih (by omega) N' hN' hmem'
    by_cases hNk : N ∈ Ps G τ k
    · rw [partition_eq (partition_Ps G τ k) hNk hN' hmem hmem']; exact ih'
    · obtain ⟨j', hj', hpar, hgi⟩ := join_of_new h (by omega) hN hNk
      obtain ⟨hl', -⟩ := h.joins_legal j' hj'
      have hN'ch : N' ∈ j'.children := by
        rw [join_child h hj', hpar, hgi]
        exact ⟨hN', coarsen_unique G τ (by omega) hN' hN hmem' hmem⟩
      rw [← hpar, hl'.2.2.2.2.1]
      by_cases hHN : j'.heavy = N'
      · rw [hHN]; exact ih'
      · have hH := hl'.2.2.1
        have hHP := ((join_child h hj').1 hH).1
        have hdisj := hl'.2.1.2.2 _ hH _ hN'ch hHN
        intro heq
        exact Finset.disjoint_left.1 hdisj (rep_part_mem h hHP) (heq ▸ hmem')

lemma join_target {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) : e.2 ∈ j.children ∧ e.2 ≠ j.heavy := by
  have h7 := (h.joins_legal j hj).1.2.2.2.2.2.2.1
  have : e.2 ∈ (j.edges.map Prod.snd).toFinset := by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he
  rw [h7, Finset.mem_sdiff, Finset.mem_singleton] at this
  exact this

lemma final_target {c : Construction} (h : PreOK G τ c) {e : ℕ × Finset ℕ}
    (he : e ∈ c.finalEdges) : e.2 ∈ Ps G τ c.rounds ∧ e.2 ∉ c.finalSources G τ := by
  have : e.2 ∈ (c.finalEdges.map Prod.snd).toFinset := by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he
  rw [h.fe_eq, Finset.mem_sdiff, h.parts] at this
  exact this

lemma source_part {c : Construction} (h : PreOK G τ c) {Q : Finset ℕ}
    (hQ : Q ∈ c.finalSources G τ) : Q ∈ Ps G τ c.rounds := by
  have := ((mem_finalSources G τ c Q).1 hQ).1
  rwa [h.parts] at this

lemma join_vs_part {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) {k : ℕ} (hk1 : gi G τ j.parent + 1 ≤ k)
    (hk2 : k ≤ c.rounds) {N : Finset ℕ} (hN : N ∈ Ps G τ k)
    (heq : c.representative e.2 = c.representative N) : False := by
  obtain ⟨hB, hBH⟩ := join_target h hj he
  have := chain_rep h hj hB hBH k hk1 hk2 N hN (heq ▸ rep_part_mem h hN)
  exact this heq.symm

lemma join_join {c : Construction} (h : PreOK G τ c) {j j' : JoinGuide} (hj : j ∈ c.joins)
    (hj' : j' ∈ c.joins) {e e' : ℕ × Finset ℕ} (he : e ∈ j.edges) (he' : e' ∈ j'.edges)
    (hle : gi G τ j.parent ≤ gi G τ j'.parent)
    (heq : c.representative e.2 = c.representative e'.2) : e.1 = e'.1 := by
  obtain ⟨hB', -⟩ := join_target h hj' he'
  obtain ⟨hB'P, hB'sub⟩ := (join_child h hj').1 hB'
  rcases hle.lt_or_eq with hlt | hEq
  · exact (join_vs_part h hj he (by omega) (join_round h hj').1.le hB'P heq).elim
  · obtain ⟨hB, -⟩ := join_target h hj he
    obtain ⟨hBP, hBsub⟩ := (join_child h hj).1 hB
    rw [hEq] at hBP
    have hu' := rep_part_mem h hB'P
    have h2 : e.2 = e'.2 := partition_eq (partition_Ps G τ _) hBP hB'P (by rw [← heq]; exact rep_part_mem h hBP) hu'
    have hp1 := (join_round h hj).2.1
    have hp2 := (join_round h hj').2.1
    rw [hEq] at hp1
    have hpar : j.parent = j'.parent :=
      partition_eq (partition_Ps G τ _) hp1 hp2 (hBsub (h2 ▸ hu')) (hB'sub hu')
    have hjj : j = j' := List.inj_on_of_nodup_map h.joins_nodup hj hj' hpar
    subst hjj
    have hee : e = e' :=
      List.inj_on_of_nodup_map (h.joins_legal j hj).1.2.2.2.2.2.1 he he' h2
    rw [hee]

lemma unique_parent {c : Construction} (h : PreOK G τ c) (w w' u : ℕ)
    (h1 : (w, u) ∈ c.guide G τ) (h2 : (w', u) ∈ c.guide G τ) : w = w' := by
  rw [mem_guide] at h1 h2
  rcases h1 with ⟨j, hj, e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨Q, hQ, rfl, rfl⟩ <;>
  rcases h2 with ⟨j', hj', e', he', rfl, heq⟩ | ⟨e', he', rfl, heq⟩ | ⟨Q', hQ', rfl, heq⟩
  · rcases le_total (gi G τ j.parent) (gi G τ j'.parent) with hle | hle
    · exact join_join h hj hj' he he' hle heq.symm
    · exact (join_join h hj' hj he' he hle heq).symm
  · exact (join_vs_part h hj he (join_round h hj).1 le_rfl (final_target h he').1 heq.symm).elim
  · exact (join_vs_part h hj he (join_round h hj).1 le_rfl (source_part h hQ') heq.symm).elim
  · exact (join_vs_part h hj' he' (join_round h hj').1 le_rfl (final_target h he).1 heq).elim
  · have hP1 := (final_target h he).1
    have hP2 := (final_target h he').1
    have hu := rep_part_mem h hP2
    have h2 : e.2 = e'.2 := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    rw [List.inj_on_of_nodup_map h.fe_nodup he he' h2]
  · have hP1 := (final_target h he).1
    have hP2 := source_part h hQ'
    have hu := rep_part_mem h hP2
    have h2 : e.2 = Q' := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    exact ((final_target h he).2 (h2 ▸ hQ')).elim
  · exact (join_vs_part h hj' he' (join_round h hj').1 le_rfl (source_part h hQ) heq).elim
  · have hP1 := (final_target h he').1
    have hP2 := source_part h hQ
    have hu := rep_part_mem h hP2
    have h2 : e'.2 = Q := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    exact ((final_target h he').2 (h2 ▸ hQ)).elim
  · rfl

lemma join_edge_mem {c : Construction} {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) : (e.1, c.representative e.2) ∈ c.guide G τ :=
  (mem_guide G τ c _ _).2 (Or.inl ⟨j, hj, e, he, rfl, rfl⟩)

lemma reach_part {c : Construction} (h : PreOK G τ c) :
    ∀ k ≤ c.rounds, ∀ N ∈ Ps G τ k, ∀ v ∈ N,
      Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (c.representative N) v := by
  intro k
  induction k with
  | zero =>
    intro _ N hN v hv
    have h1 := rep_part_mem h hN
    rw [Ps_zero] at hN
    unfold P0 at hN
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hN
    rw [Finset.mem_singleton] at hv h1
    rw [h1, hv]
  | succ k ih =>
    intro hk N hN v hv
    by_cases hNk : N ∈ Ps G τ k
    · exact ih (by omega) N hNk v hv
    obtain ⟨j, hj, hpar, hgi⟩ := join_of_new h (by omega) hN hNk
    obtain ⟨hl, -⟩ := h.joins_legal j hj
    have hchild : ∀ B, B ∈ j.children → B ∈ Ps G τ k := by
      intro B hB
      have := ((join_child h hj).1 hB).1
      rwa [hpar, hgi] at this
    rw [← hpar, hl.2.2.2.2.1]
    have claim : ∀ B, Relation.ReflTransGen (childRelation j) j.heavy B →
        ∀ x ∈ B, x ∈ j.parent →
          Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ)
            (c.representative j.heavy) x := by
      intro B hB
      induction hB with
      | refl =>
        intro x hx _
        exact ih (by omega) _ (hchild _ hl.2.2.1) x hx
      | @tail A B' _ hAB ihA =>
        intro x hx _
        obtain ⟨u, he, hu⟩ := hAB
        obtain ⟨A', hA', huA', -⟩ := hl.2.2.2.2.2.2.2.1 u B' he
        have hupar : u ∈ j.parent := (hl.2.1.1 A' hA').2 huA'
        have h1 := ihA u hu hupar
        have h2 := join_edge_mem (G := G) (τ := τ) hj he
        have hB'ch := (join_target h hj he).1
        exact (h1.tail h2).trans (ih (by omega) B' (hchild B' hB'ch) x hx)
    have hvpar : v ∈ j.parent := hpar ▸ hv
    have := hl.2.1.2.1
    rw [← this] at hvpar
    simp only [Finset.mem_biUnion, id] at hvpar
    obtain ⟨B, hB, hvB⟩ := hvpar
    exact claim B (hl.2.2.2.2.2.2.2.2 B hB) v hvB (hpar ▸ hv)

open Classical in
noncomputable def mu (c : Construction) (Q : Finset ℕ) : ℕ :=
  ((c.partitions (c.rounds - 1)).filter (fun B => ∃ C ∈ c.partitions (c.rounds - 1),
    C ⊆ Q ∧ quotientReach G τ (c.partitions (c.rounds - 1)) B C)).card

lemma mu_lt {c : Construction} (h : PreOK G τ c) {Q Q' A C : Finset ℕ}
    (hQ : Q ∈ Ps G τ c.rounds) (hQ' : Q' ∈ Ps G τ c.rounds)
    (hA : A ∈ Ps G τ (c.rounds - 1)) (hC : C ∈ Ps G τ (c.rounds - 1))
    (hAQ' : A ⊆ Q') (hCQ : C ⊆ Q) (hdisj : Disjoint A Q) (hE : quotientEdge G τ A C) :
    mu (G := G) (τ := τ) c Q' < mu (G := G) (τ := τ) c Q := by
  classical
  set O := Ps G τ (c.rounds - 1) with hO
  have hOpart : Partition G.vertices O := partition_Ps G τ _
  have hround : Ps G τ c.rounds = mergeRound G τ O := by
    rw [hO, ← Ps_succ, Nat.sub_add_cancel h.rounds_pos]
  rw [hround, mergeRound_eq] at hQ hQ'
  obtain ⟨A1, hA1, rfl⟩ := Finset.mem_image.1 hQ'
  obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.1 hQ
  have hmA : mreach G τ O A1 A := (sub_Mg_iff G τ hOpart hA).1 hAQ'
  have hmC : mreach G τ O C1 C := (sub_Mg_iff G τ hOpart hC).1 hCQ
  rw [Mg_eq_of_mreach G τ hmA] at hAQ' ⊢
  rw [Mg_eq_of_mreach G τ hmC] at hCQ hdisj ⊢
  have hAC : quotientReach G τ O A C := Relation.ReflTransGen.single ⟨hA, hC, hE⟩
  unfold mu
  rw [h.parts]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hC, C, hC, self_sub_Mg G τ hC, Relation.ReflTransGen.refl⟩
    · rw [Finset.mem_filter]
      rintro ⟨-, C', hC', hC'sub, hreach⟩
      have hm' := (sub_Mg_iff G τ hOpart hC').1 hC'sub
      have hmAC : mreach G τ O A C := ⟨hAC, hreach.trans hm'.2⟩
      have hCA : C ⊆ Mg G τ O A := (sub_Mg_iff G τ hOpart hC).2 hmAC
      rw [Mg_eq_of_mreach G τ hmAC] at hAQ'
      obtain ⟨x, hx⟩ := part_nonempty G τ hA
      exact Finset.disjoint_left.1 hdisj hx (hAQ' hx)
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    obtain ⟨hBO, C', hC', hC'sub, hreach⟩ := hB
    have hm' := (sub_Mg_iff G τ hOpart hC').1 hC'sub
    exact ⟨hBO, C, hC, self_sub_Mg G τ hC, (hreach.trans hm'.2).trans hAC⟩

lemma reach_final {c : Construction} (h : PreOK G τ c) :
    ∀ n, ∀ Q ∈ Ps G τ c.rounds, mu (G := G) (τ := τ) c Q ≤ n →
      Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (dummy G)
        (c.representative Q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hQ hmu
    by_cases hs : Q ∈ c.finalSources G τ
    · exact Relation.ReflTransGen.single
        ((mem_guide G τ c _ _).2 (Or.inr (Or.inr ⟨Q, hs, rfl, rfl⟩)))
    · have : Q ∈ (c.finalEdges.map Prod.snd).toFinset := by
        rw [h.fe_eq, Finset.mem_sdiff, h.parts]; exact ⟨hQ, hs⟩
      rw [List.mem_toFinset, List.mem_map] at this
      obtain ⟨e, he, rfl⟩ := this
      obtain ⟨A, hA, C, hC, hu, hdisj, hCQ, hw⟩ := h.fe_wit e.1 e.2 he
      rw [h.parts] at hA hC
      have huV : e.1 ∈ G.vertices := part_sub_V hA hu
      obtain ⟨Q', hQ', huQ'⟩ := partition_exists (partition_Ps G τ c.rounds) huV
      have hAQ' : A ⊆ Q' := coarsen_unique G τ (Nat.sub_le _ _) hA hQ' hu huQ'
      have hE : quotientEdge G τ A C := by
        refine ⟨?_, e.1, hu, hw⟩
        rintro rfl
        obtain ⟨x, hx⟩ := part_nonempty G τ hA
        exact Finset.disjoint_left.1 hdisj hx (hCQ hx)
      have hlt := mu_lt h hQ hQ' hA hC hAQ' hCQ hdisj hE
      have h1 := ih _ (by omega) Q' hQ' le_rfl
      have h2 := reach_part h c.rounds le_rfl Q' hQ' e.1 huQ'
      have h3 : (e.1, c.representative e.2) ∈ c.guide G τ :=
        (mem_guide G τ c _ _).2 (Or.inr (Or.inl ⟨e, he, rfl, rfl⟩))
      exact (h1.trans h2).tail h3

lemma reach_all {c : Construction} (h : PreOK G τ c) {v : ℕ} (hv : v ∈ G.vertices) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (dummy G) v := by
  obtain ⟨Q, hQ, hvQ⟩ := partition_exists (partition_Ps G τ c.rounds) hv
  exact (reach_final h _ Q hQ le_rfl).trans (reach_part h c.rounds le_rfl Q hQ v hvQ)

end Guide

section Generic

lemma mem_guideChildren {E : List (ℕ × ℕ)} {v u : ℕ} :
    u ∈ guideChildren E v ↔ (v, u) ∈ E := by
  unfold guideChildren
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(v, u), ⟨h, rfl⟩, rfl⟩

def reachN (E : List (ℕ × ℕ)) (ρ : ℕ) : ℕ → ℕ → Prop
  | 0, x => x = ρ
  | k + 1, x => ∃ w, reachN E ρ k w ∧ (w, x) ∈ E

lemma rtg_reachN {E : List (ℕ × ℕ)} {ρ x : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ E) ρ x) : ∃ k, reachN E ρ k x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, hab⟩

lemma wf_children (E : List (ℕ × ℕ)) (ρ : ℕ)
    (huniq : ∀ w w' u, (w, u) ∈ E → (w', u) ∈ E → w = w')
    (hroot : ∀ w, (w, ρ) ∉ E)
    (hreach : ∀ v u, (v, u) ∈ E → Relation.ReflTransGen (fun a b => (a, b) ∈ E) ρ v) :
    WellFounded (fun u v => u ∈ guideChildren E v) := by
  classical
  let D : ℕ → ℕ := fun x => if h : ∃ k, reachN E ρ k x then Nat.find h else 0
  have key : ∀ v u, (v, u) ∈ E → D v < D u := by
    intro v u he
    have hv := rtg_reachN (hreach v u he)
    have hu : ∃ k, reachN E ρ k u := ⟨Nat.find hv + 1, v, Nat.find_spec hv, he⟩
    simp only [D, dif_pos hv, dif_pos hu]
    rcases hk : Nat.find hu with _ | k
    · have := Nat.find_spec hu
      rw [hk] at this
      exact absurd (this ▸ he) (hroot v)
    · have := Nat.find_spec hu
      rw [hk] at this
      obtain ⟨w, hw, hwu⟩ := this
      rw [huniq w v u hwu he] at hw
      have := Nat.find_min' hv hw
      omega
  let Bd := (E.map (fun e => D e.2)).sum
  have hbd : ∀ v u, (v, u) ∈ E → D u ≤ Bd := by
    intro v u he
    exact List.le_sum_of_mem (List.mem_map.2 ⟨(v, u), he, rfl⟩)
  refine Subrelation.wf ?_ (InvImage.wf (fun x => Bd - D x) Nat.lt_wfRel.wf)
  intro u v huv
  rw [mem_guideChildren] at huv
  have h1 := key v u huv
  have h2 := hbd v u huv
  show Bd - D u < Bd - D v
  omega

lemma exists_ret (E : List (ℕ × ℕ)) (bb : ℕ → ℕ) (t : ℕ)
    (hwf : WellFounded (fun u v => u ∈ guideChildren E v)) :
    ∃ ret : ℕ → ℕ, ∀ v, ret v =
      if t < bb v + ∑ u ∈ guideChildren E v, ret u then 0
      else bb v + ∑ u ∈ guideChildren E v, ret u := by
  let F : ∀ v, (∀ u, u ∈ guideChildren E v → ℕ) → ℕ := fun v rec =>
    let s := bb v + ∑ u ∈ (guideChildren E v).attach, rec u.1 u.2
    if t < s then 0 else s
  refine ⟨hwf.fix F, fun v => ?_⟩
  rw [hwf.fix_eq]
  simp only [F]
  rw [Finset.sum_attach (guideChildren E v) (fun u => hwf.fix F u)]

lemma exists_sorted (G : Network) (C : Finset ℕ) : ∃ xs, SortedTails G C xs := by
  let le : ℕ → ℕ → Bool := fun u v => decide (weight G {v} C ≤ weight G {u} C)
  let xs := (positiveExternalTails G C).toList.mergeSort le
  have hperm : xs.Perm (positiveExternalTails G C).toList := List.mergeSort_perm _ _
  refine ⟨xs, hperm.nodup_iff.2 (Finset.nodup_toList _), ?_, ?_⟩
  · ext x; rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  · have := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; linarith)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (positiveExternalTails G C).toList
    exact this.imp (fun hab => by simpa [le] using hab)

lemma exists_greedy (V : Finset ℕ) :
    ∀ n, ∀ groups : List (Finset ℕ), groups.length ≤ n →
      (∀ g ∈ groups, g.Nonempty ∧ g ⊆ V) → ∃ l, Greedy V groups l := by
  intro n
  induction n with
  | zero =>
    intro groups hlen _
    have : groups = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], this⟩
  | succ n ih =>
    intro groups hlen hg
    rcases groups with _ | ⟨g0, rest⟩
    · exact ⟨[], rfl⟩
    obtain ⟨x, hx⟩ := (hg g0 (by simp)).1
    have hxV : x ∈ V := (hg g0 (by simp)).2 hx
    obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image V (uncoveredCount (g0 :: rest)) ⟨x, hxV⟩
    have hpos : 0 < uncoveredCount (g0 :: rest) v := by
      have h1 := hvmax x hxV
      have h2 : 0 < uncoveredCount (g0 :: rest) x := by
        unfold uncoveredCount
        apply List.length_pos_of_mem (a := g0)
        simp [hx]
      omega
    have hlt : ((g0 :: rest).filter fun g => v ∉ g).length < (g0 :: rest).length := by
      unfold uncoveredCount at hpos
      obtain ⟨g, hg1⟩ := List.length_pos_iff_exists_mem.1 hpos
      rw [List.mem_filter] at hg1
      apply List.length_filter_lt_length_iff_exists.2
      exact ⟨g, hg1.1, by simpa using hg1.2⟩
    obtain ⟨l, hl⟩ := ih ((g0 :: rest).filter fun g => v ∉ g) (by omega)
      (fun g hgm => hg g (List.mem_of_mem_filter hgm))
    exact ⟨v :: l, hvV, hpos, hvmax, hl⟩

lemma fullGroups_spec {d : ℕ} (hd : 1 ≤ d) {xs : List ℕ} {g : Finset ℕ}
    (hg : g ∈ fullGroups d xs) : g.Nonempty ∧ ∀ x ∈ g, x ∈ xs := by
  unfold fullGroups at hg
  rw [List.mem_map] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  rw [List.mem_range] at hi
  constructor
  · have h1 : (i + 1) * d ≤ xs.length := by
      calc (i + 1) * d ≤ xs.length / d * d := Nat.mul_le_mul_right _ hi
        _ ≤ xs.length := Nat.div_mul_le_self _ _
    have hlen : 0 < ((xs.drop (i * d)).take d).length := by
      rw [List.length_take, List.length_drop]
      have : i * d + d ≤ xs.length := by rw [Nat.add_mul, one_mul] at h1; exact h1
      omega
    obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.1 hlen
    exact ⟨y, List.mem_toFinset.2 hy⟩
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

end Generic
end ChenCapacityTerminals.Exact.HV.mtLC

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

def mt_blk (n : ℕ) (p : ℕ → ℕ) (x : ℕ) : Finset ℕ := (Finset.range n).filter (fun v => p v = x)

def mt_reps (n : ℕ) (p : ℕ → ℕ) : Finset ℕ := (Finset.range n).filter (fun x => p x = x)

def mt_blocks (n : ℕ) (p : ℕ → ℕ) : Parts := (mt_reps n p).image (mt_blk n p)

structure mt_Compat (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (G : Network) (τ : ℝ) :
    Prop where
  verts : G.vertices = Finset.range n
  hw : ∀ (u : ℕ) (C : Finset ℕ), weight G {u} C =
    ∑ j ∈ Finset.range m, if T j = u ∧ H j ∈ C then (Cp j : ℝ) else 0
  hH : ∀ j < m, H j < n
  hthr : ∀ w : ℕ, thr w ↔ τ < (w : ℝ)
  hτ : 0 < τ

section Blocks
variable {n : ℕ} {p : ℕ → ℕ}

lemma mt_mem_blk {x v : ℕ} : v ∈ mt_blk n p x ↔ v < n ∧ p v = x := by
  simp [mt_blk]

lemma mt_mem_reps {x : ℕ} : x ∈ mt_reps n p ↔ IsRep n p x := by
  simp [mt_reps, IsRep]

lemma mt_self_mem {x : ℕ} (hx : IsRep n p x) : x ∈ mt_blk n p x :=
  mt_mem_blk.2 hx

lemma mt_blk_inj {x y : ℕ} (hx : IsRep n p x) (h : mt_blk n p x = mt_blk n p y) : x = y := by
  have h1 := mt_self_mem hx
  rw [h, mt_mem_blk] at h1
  rw [← h1.2, hx.2]

lemma mt_mem_blocks {C : Finset ℕ} :
    C ∈ mt_blocks n p ↔ ∃ x, IsRep n p x ∧ C = mt_blk n p x := by
  unfold mt_blocks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, mt_mem_reps.1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, mt_mem_reps.2 hx, rfl⟩

lemma mt_rep_of (hp : RepMap n p) {v : ℕ} (hv : v < n) : IsRep n p (p v) :=
  ⟨(hp v hv).1, (hp v hv).2⟩

lemma mt_blk_mem_blocks {x : ℕ} (hx : IsRep n p x) : mt_blk n p x ∈ mt_blocks n p :=
  mt_mem_blocks.2 ⟨x, hx, rfl⟩

lemma mt_partition_blocks (hp : RepMap n p) : Partition (Finset.range n) (mt_blocks n p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := mt_mem_blocks.1 hA
    exact ⟨⟨x, mt_self_mem hx⟩, fun v hv => Finset.mem_range.2 (mt_mem_blk.1 hv).1⟩
  · ext v
    simp only [Finset.mem_biUnion, id, Finset.mem_range]
    constructor
    · rintro ⟨A, hA, hv⟩
      obtain ⟨x, hx, rfl⟩ := mt_mem_blocks.1 hA
      exact (mt_mem_blk.1 hv).1
    · intro hv
      exact ⟨_, mt_blk_mem_blocks (mt_rep_of hp hv), mt_mem_blk.2 ⟨hv, rfl⟩⟩
  · intro A hA B hB hne
    obtain ⟨x, hx, rfl⟩ := mt_mem_blocks.1 hA
    obtain ⟨y, hy, rfl⟩ := mt_mem_blocks.1 hB
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mt_mem_blk] at h1 h2
    apply hne; rw [← h1.2, h2.2]

end Blocks

section MRl
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {p p' : ℕ → ℕ}

lemma mt_MR_refl (x : ℕ) : MR n m T H Cp thr p x x :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma mt_MR_symm {x y : ℕ} (h : MR n m T H Cp thr p x y) : MR n m T H Cp thr p y x :=
  ⟨h.2, h.1⟩

lemma mt_MR_trans {x y z : ℕ} (h1 : MR n m T H Cp thr p x y) (h2 : MR n m T H Cp thr p y z) :
    MR n m T H Cp thr p x z :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

lemma mt_heavy_unique {x h h' : ℕ} (h1 : Heavy n m T H Cp thr p x h)
    (h2 : Heavy n m T H Cp thr p x h') : h = h' := by
  have a := h1.2.2 h' h2.1 h2.2.1
  have b := h2.2.2 h h1.1 h1.2.1
  omega

lemma mt_heavy_congr {x y h : ℕ} (h1 : Heavy n m T H Cp thr p x h)
    (hxy : MR n m T H Cp thr p x y) : Heavy n m T H Cp thr p y h :=
  ⟨h1.1, mt_MR_trans (mt_MR_symm hxy) h1.2.1, fun z hz hyz => h1.2.2 z hz (mt_MR_trans hxy hyz)⟩

lemma mt_merge_iff (hm : MergeMap n m T H Cp thr p p') {v w : ℕ} (hv : v < n) (hw : w < n) :
    p' v = p' w ↔ MR n m T H Cp thr p (p v) (p w) := by
  constructor
  · intro h
    have a := hm v hv
    have b := hm w hw
    rw [h] at a
    exact mt_MR_trans a.2.1 (mt_MR_symm b.2.1)
  · intro h
    exact mt_heavy_unique (hm v hv) (mt_heavy_congr (hm w hw) (mt_MR_symm h))

lemma mt_rep_of_rep' (hm : MergeMap n m T H Cp thr p p') {h : ℕ} (hh : IsRep n p' h) :
    IsRep n p h := by
  have := (hm h hh.1).1
  rwa [hh.2] at this

lemma mt_heavy_rep (hm : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : IsRep n p x) :
    Heavy n m T H Cp thr p x (p' x) := by
  have := hm x hx.1
  rwa [hx.2] at this

lemma mt_heavy_self_iff (hm : MergeMap n m T H Cp thr p p') {h : ℕ} (hh : IsRep n p h) :
    Heavy n m T H Cp thr p h h ↔ p' h = h := by
  constructor
  · intro H1; exact mt_heavy_unique (mt_heavy_rep hm hh) H1
  · intro H1; have := mt_heavy_rep hm hh; rwa [H1] at this

lemma mt_merge_rep (hm : MergeMap n m T H Cp thr p p') {x v : ℕ} (hx : IsRep n p x) (hv : v < n) :
    p' v = p' x ↔ MR n m T H Cp thr p x (p v) := by
  rw [mt_merge_iff hm hv hx.1, hx.2]
  exact ⟨mt_MR_symm, mt_MR_symm⟩

lemma mt_blk_sub (hm : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : IsRep n p x) :
    mt_blk n p x ⊆ mt_blk n p' (p' x) := by
  intro v hv
  rw [mt_mem_blk] at hv ⊢
  refine ⟨hv.1, (mt_merge_rep hm hx hv.1).2 ?_⟩
  rw [hv.2]; exact mt_MR_refl _

lemma mt_blk_eq_blk (hm : MergeMap n m T H Cp thr p p') {h z : ℕ} (hh : IsRep n p' h)
    (heq : mt_blk n p' h = mt_blk n p z) : z = h := by
  have := mt_self_mem hh
  rw [heq, mt_mem_blk] at this
  rw [← this.2, (mt_rep_of_rep' hm hh).2]

lemma mt_sub_iff (hm : MergeMap n m T H Cp thr p p') {h z : ℕ} (hh : IsRep n p' h)
    (hz : IsRep n p z) : mt_blk n p z ⊆ mt_blk n p' h ↔ MR n m T H Cp thr p h z := by
  have hhp := mt_rep_of_rep' hm hh
  constructor
  · intro hs
    have := mt_mem_blk.1 (hs (mt_self_mem hz))
    have h2 := (mt_merge_rep hm hhp hz.1).1 (by rw [this.2, hh.2])
    rwa [hz.2] at h2
  · intro hM v hv
    rw [mt_mem_blk] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have := (mt_merge_rep hm hhp hv.1).2 (by rw [hv.2]; exact hM)
    rw [this, hh.2]

lemma mt_blk_same (hp : RepMap n p) (hm : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : IsRep n p x)
    (hx' : p' x = x) : mt_blk n p' x = mt_blk n p x ↔ ¬ GenuineAt n m T H Cp thr p x := by
  constructor
  · rintro heq ⟨y, hy, hyx, hM⟩
    have h1 : y ∈ mt_blk n p' x := by
      rw [mt_mem_blk]; refine ⟨hy.1, ?_⟩
      have := (mt_merge_rep hm hx hy.1).2 (by rw [hy.2]; exact hM)
      rw [this, hx']
    rw [heq, mt_mem_blk] at h1
    exact hyx (by rw [← h1.2, hy.2])
  · intro hng
    ext v
    rw [mt_mem_blk, mt_mem_blk]
    constructor
    · rintro ⟨hv, hpv⟩
      refine ⟨hv, ?_⟩
      have hM := (mt_merge_rep hm hx hv).1 (by rw [hpv, hx'])
      by_contra hne
      exact hng ⟨p v, mt_rep_of hp hv, hne, hM⟩
    · rintro ⟨hv, hpv⟩
      refine ⟨hv, ?_⟩
      have := (mt_merge_rep hm hx hv).2 (by rw [hpv]; exact mt_MR_refl _)
      rw [this, hx']

end MRl

section Compat
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {G : Network} {τ : ℝ}
  {p p' : ℕ → ℕ}

lemma mt_weight_blk (hc : mt_Compat n m T H Cp thr G τ) (u y : ℕ) :
    weight G {u} (mt_blk n p y) = (wsum m T H Cp p u y : ℝ) := by
  rw [hc.hw]; unfold wsum; push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hHj := hc.hH j (Finset.mem_range.1 hj)
  simp only [mt_mem_blk, hHj, true_and]

lemma mt_not_thr0 (hc : mt_Compat n m T H Cp thr G τ) : ¬ thr 0 := by
  rw [hc.hthr, Nat.cast_zero]; exact not_lt.2 hc.hτ.le

lemma mt_thr_pos (hc : mt_Compat n m T H Cp thr G τ) {w : ℕ} (h : thr w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact absurd h (mt_not_thr0 hc)
  · exact hw

lemma mt_wsum_pos_rep (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p) {u y : ℕ}
    (h : 0 < wsum m T H Cp p u y) : IsRep n p y := by
  unfold wsum at h
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  split_ifs at hne with hT
  · rw [← hT.2]; exact mt_rep_of hp (hc.hH j (Finset.mem_range.1 hj))
  · exact absurd rfl hne

lemma mt_QE_rep (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p) {x y : ℕ}
    (h : QE n m T H Cp thr p x y) : IsRep n p x ∧ IsRep n p y := by
  obtain ⟨_, u, hu, rfl, ht⟩ := h
  exact ⟨mt_rep_of hp hu, mt_wsum_pos_rep hc hp (mt_thr_pos hc ht)⟩

lemma mt_qedge_iff (hc : mt_Compat n m T H Cp thr G τ) {x y : ℕ} (hx : IsRep n p x) :
    quotientEdge G τ (mt_blk n p x) (mt_blk n p y) ↔ QE n m T H Cp thr p x y := by
  unfold quotientEdge QE
  constructor
  · rintro ⟨hne, u, hu, hw⟩
    rw [mt_mem_blk] at hu
    refine ⟨fun h => hne (h ▸ rfl), u, hu.1, hu.2, ?_⟩
    rw [hc.hthr, ← mt_weight_blk hc]; exact hw
  · rintro ⟨hne, u, hu, hpu, ht⟩
    refine ⟨fun h => hne (mt_blk_inj hx h), u, mt_mem_blk.2 ⟨hu, hpu⟩, ?_⟩
    rw [mt_weight_blk hc]; exact (hc.hthr _).1 ht

lemma mt_reach_of (hc : mt_Compat n m T H Cp thr G τ) {x : ℕ} (hx : IsRep n p x)
    {D : Finset ℕ} (h : quotientReach G τ (mt_blocks n p) (mt_blk n p x) D) :
    ∃ y, IsRep n p y ∧ D = mt_blk n p y ∧ Relation.ReflTransGen (QE n m T H Cp thr p) x y := by
  induction h with
  | refl => exact ⟨x, hx, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hBD ih =>
    obtain ⟨y, hy, rfl, hr⟩ := ih
    obtain ⟨-, hD, he⟩ := hBD
    obtain ⟨z, hz, rfl⟩ := mt_mem_blocks.1 hD
    exact ⟨z, hz, rfl, hr.tail ((mt_qedge_iff hc hy).1 he)⟩

lemma mt_reach_iff (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p) {x y : ℕ}
    (hx : IsRep n p x) (hy : IsRep n p y) :
    quotientReach G τ (mt_blocks n p) (mt_blk n p x) (mt_blk n p y) ↔
      Relation.ReflTransGen (QE n m T H Cp thr p) x y := by
  constructor
  · intro h
    obtain ⟨z, hz, he, hr⟩ := mt_reach_of hc hx h
    rwa [mt_blk_inj hy he]
  · intro h
    clear hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      have h2 := mt_QE_rep hc hp he
      exact ih.tail ⟨mt_blk_mem_blocks h2.1, mt_blk_mem_blocks h2.2, (mt_qedge_iff hc h2.1).2 he⟩

lemma mt_scc_sub (P : Parts) (A : Finset ℕ) : sccParts G τ P A ⊆ P := by
  classical
  unfold sccParts
  exact Finset.filter_subset _ _

lemma mt_mem_scc (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p) {x y : ℕ}
    (hx : IsRep n p x) (hy : IsRep n p y) :
    mt_blk n p y ∈ sccParts G τ (mt_blocks n p) (mt_blk n p x) ↔ MR n m T H Cp thr p x y := by
  rw [mtLC.mem_scc, mtLC.mreach, mt_reach_iff hc hp hx hy, mt_reach_iff hc hp hy hx]
  exact ⟨fun h => h.2, fun h => ⟨mt_blk_mem_blocks hy, h⟩⟩

lemma mt_blk_merge (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p)
    (hm : MergeMap n m T H Cp thr p p') {x : ℕ} (hx : IsRep n p x) :
    mt_blk n p' (p' x) = mtLC.Mg G τ (mt_blocks n p) (mt_blk n p x) := by
  ext v
  unfold mtLC.Mg
  rw [mt_mem_blk, Finset.mem_biUnion]
  constructor
  · rintro ⟨hv, hpv⟩
    refine ⟨mt_blk n p (p v), (mt_mem_scc hc hp hx (mt_rep_of hp hv)).2
      ((mt_merge_rep hm hx hv).1 hpv), mt_mem_blk.2 ⟨hv, rfl⟩⟩
  · rintro ⟨B, hB, hvB⟩
    obtain ⟨z, hz, rfl⟩ := mt_mem_blocks.1 (mt_scc_sub _ _ hB)
    have hMR := (mt_mem_scc hc hp hx hz).1 hB
    rw [id, mt_mem_blk] at hvB
    refine ⟨hvB.1, (mt_merge_rep hm hx hvB.1).2 ?_⟩
    rw [hvB.2]; exact hMR

lemma mt_blocks_merge (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p)
    (hp' : RepMap n p') (hm : MergeMap n m T H Cp thr p p') :
    mt_blocks n p' = mergeRound G τ (mt_blocks n p) := by
  ext C
  rw [mt_mem_blocks, mtLC.mergeRound_eq, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hhp := mt_rep_of_rep' hm hh
    refine ⟨mt_blk n p h, mt_blk_mem_blocks hhp, ?_⟩
    rw [← mt_blk_merge hc hp hm hhp, hh.2]
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mt_mem_blocks.1 hA
    exact ⟨p' x, mt_rep_of hp' hx.1, (mt_blk_merge hc hp hm hx).symm⟩

lemma mt_finalSource_iff (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p)
    (hp' : RepMap n p') (hm : MergeMap n m T H Cp thr p p') {h : ℕ} (hh : IsRep n p' h) :
    FinalSource G τ (mt_blocks n p) (mt_blk n p' h) ↔ SourceAt n m T H Cp thr p h := by
  constructor
  · rintro ⟨-, hF⟩ y z hy hz hMz hQ
    have := hF _ (mt_blk_mem_blocks hy) _ (mt_blk_mem_blocks hz) ((mt_sub_iff hm hh hz).2 hMz)
      ((mt_qedge_iff hc hy).2 hQ)
    exact (mt_sub_iff hm hh hy).1 this
  · intro hS
    refine ⟨?_, ?_⟩
    · rw [← mt_blocks_merge hc hp hp' hm]; exact mt_blk_mem_blocks hh
    · intro A hA B hB hBC hAB
      obtain ⟨y, hy, rfl⟩ := mt_mem_blocks.1 hA
      obtain ⟨z, hz, rfl⟩ := mt_mem_blocks.1 hB
      exact (mt_sub_iff hm hh hy).2 (hS y z hy hz ((mt_sub_iff hm hh hz).1 hBC)
        ((mt_qedge_iff hc hy).1 hAB))

lemma mt_mem_newSrc {h : ℕ} : h ∈ newSrc n m T H Cp thr p ↔ h < n ∧ IsRep n p h ∧
    Heavy n m T H Cp thr p h h ∧ GenuineAt n m T H Cp thr p h ∧ SourceAt n m T H Cp thr p h := by
  classical
  unfold newSrc
  rw [Finset.mem_filter, Finset.mem_range]

lemma mt_newSources_eq (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p)
    (hp' : RepMap n p') (hm : MergeMap n m T H Cp thr p p') :
    newSources G τ (mt_blocks n p) = (newSrc n m T H Cp thr p).image (mt_blk n p') := by
  classical
  ext C
  unfold newSources
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hC, hCn, hF⟩
    rw [← mt_blocks_merge hc hp hp' hm] at hC
    obtain ⟨h, hh, rfl⟩ := mt_mem_blocks.1 hC
    have hhp := mt_rep_of_rep' hm hh
    refine ⟨h, mt_mem_newSrc.2 ⟨hh.1, hhp, (mt_heavy_self_iff hm hhp).2 hh.2, ?_,
      (mt_finalSource_iff hc hp hp' hm hh).1 hF⟩, rfl⟩
    by_contra hng
    rw [← mt_blk_same hp hm hhp hh.2] at hng
    exact hCn (hng ▸ mt_blk_mem_blocks hhp)
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨-, hhp, hH, hG, hS⟩ := mt_mem_newSrc.1 hh
    have h2 := (mt_heavy_self_iff hm hhp).1 hH
    have hh' : IsRep n p' h := ⟨hhp.1, h2⟩
    refine ⟨?_, ?_, (mt_finalSource_iff hc hp hp' hm hh').2 hS⟩
    · rw [← mt_blocks_merge hc hp hp' hm]; exact mt_blk_mem_blocks hh'
    · intro hmem
      obtain ⟨z, hz, hze⟩ := mt_mem_blocks.1 hmem
      have := mt_blk_eq_blk hm hh' hze
      subst this
      exact (mt_blk_same hp hm hhp h2).1 hze hG

lemma mt_newSources_card (hc : mt_Compat n m T H Cp thr G τ) (hp : RepMap n p)
    (hp' : RepMap n p') (hm : MergeMap n m T H Cp thr p p') :
    (newSources G τ (mt_blocks n p)).card = (newSrc n m T H Cp thr p).card := by
  rw [mt_newSources_eq hc hp hp' hm]
  apply Finset.card_image_of_injOn
  intro a ha b _ heq
  obtain ⟨-, hap, hH, -⟩ := mt_mem_newSrc.1 (Finset.mem_coe.1 ha)
  exact mt_blk_inj ⟨hap.1, (mt_heavy_self_iff hm hap).1 hH⟩ heq

end Compat

section Seq
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {G : Network} {τ : ℝ}

lemma mt_Ps_eq (hc : mt_Compat n m T H Cp thr G τ) {R : ℕ} {ps : ℕ → ℕ → ℕ}
    (h0 : ∀ v < n, ps 0 v = v) (hrep : ∀ i ≤ R, RepMap n (ps i))
    (hm : ∀ i < R, MergeMap n m T H Cp thr (ps i) (ps (i + 1))) :
    ∀ i ≤ R, mtLC.Ps G τ i = mt_blocks n (ps i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [mtLC.Ps_zero, mtLC.P0, hc.verts]
    ext C
    rw [Finset.mem_image, mt_mem_blocks]
    have hb : ∀ x < n, mt_blk n (ps 0) x = {x} := by
      intro x hx
      ext v
      rw [mt_mem_blk, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, h⟩; rw [← h0 v hv, h]
      · rintro rfl; exact ⟨hx, h0 v hx⟩
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := Finset.mem_range.1 hv
      exact ⟨v, ⟨hv', h0 v hv'⟩, (hb v hv').symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_range.2 hx.1, (hb x hx.1).symm⟩
  | succ i ih =>
    intro hi
    rw [mtLC.Ps_succ, ih (by omega)]
    exact (mt_blocks_merge hc (hrep i (by omega)) (hrep (i + 1) hi) (hm i (by omega))).symm

end Seq

theorem mt_rounds : RoundsLe := by
  intro n m d T H Cp thr R ps hd _ hps0 hstep hcont
  set f : ℕ → ℕ := fun i => ((Finset.range n).filter (fun x => ps i x = x)).card with hf
  have hf0 : f 0 ≤ n := by
    have := Finset.card_filter_le (Finset.range n) (fun x => ps 0 x = x)
    rw [Finset.card_range] at this; exact this
  have key : ∀ i, i < R → f i + i * (n / d + 1) ≤ n := by
    intro i
    induction i with
    | zero => intro _; simpa using hf0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep i (by omega)
      have h3 := hcont (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at h3
      have : f (i + 1) + (n / d + 1) ≤ f i := by
        show ((Finset.range n).filter (fun x => ps (i + 1) x = x)).card + (n / d + 1) ≤
          ((Finset.range n).filter (fun x => ps i x = x)).card
        omega
      rw [Nat.succ_mul]; omega
  by_contra hcon
  push Not at hcon
  have := key d hcon
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n (by omega : d > 0)
  have h3 : d * (n / d + 1) = d * (n / d) + d := by ring
  have h4 : (n / d + 1) * d = d * (n / d) + d := by ring
  omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

structure mt_Seq (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (G : Network) (τ : ℝ) (R : ℕ)
    (ps : ℕ → ℕ → ℕ) : Prop where
  hc : mt_Compat n m T H Cp thr G τ
  h0 : ∀ v < n, ps 0 v = v
  hrep : ∀ i ≤ R, RepMap n (ps i)
  hm : ∀ i < R, MergeMap n m T H Cp thr (ps i) (ps (i + 1))

noncomputable def mt_repr (n R : ℕ) (ps : ℕ → ℕ → ℕ) (C : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ x i, i ≤ R ∧ IsRep n (ps i) x ∧ C = mt_blk n (ps i) x then Classical.choose h
    else if h2 : C.Nonempty then C.min' h2 else 0

noncomputable def mt_edges (n : ℕ) (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) (i h : ℕ) : List (ℕ × Finset ℕ) :=
  ((Finset.range n).filter (fun x => ps i x = x ∧ ps (i + 1) x = h ∧ x ≠ h)).toList.map
    (fun x => ((gp x).toNat, mt_blk n (ps i) x))

noncomputable def mt_join (G : Network) (τ : ℝ) (n R : ℕ) (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ)
    (C : Finset ℕ) : JoinGuide :=
  ⟨C, (mtLC.Ps G τ (mtLC.gi G τ C)).filter (fun B => B ⊆ C),
    mt_blk n (ps (mtLC.gi G τ C)) (mt_repr n R ps C),
    mt_edges n ps gp (mtLC.gi G τ C) (mt_repr n R ps C)⟩

section S
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {G : Network} {τ : ℝ} {R : ℕ}
  {ps : ℕ → ℕ → ℕ}

lemma mt_Seq.Ps (S : mt_Seq n m T H Cp thr G τ R ps) {i : ℕ} (hi : i ≤ R) :
    mtLC.Ps G τ i = mt_blocks n (ps i) :=
  mt_Ps_eq S.hc S.h0 S.hrep S.hm i hi

lemma mt_repr_mem (C : Finset ℕ) (hC : C.Nonempty) : mt_repr n R ps C ∈ C := by
  classical
  unfold mt_repr
  split_ifs with h
  · obtain ⟨i, -, hx, hCx⟩ := Classical.choose_spec h
    have := mt_self_mem hx
    rw [← hCx] at this
    exact this
  · exact C.min'_mem hC

lemma mt_stable (S : mt_Seq n m T H Cp thr G τ R ps) {i x : ℕ} (hx : IsRep n (ps i) x) :
    ∀ k, i ≤ k → k ≤ R → mt_blk n (ps i) x ∈ mtLC.Ps G τ k →
      IsRep n (ps k) x ∧ mt_blk n (ps k) x = mt_blk n (ps i) x := by
  intro k hik
  induction k, hik using Nat.le_induction with
  | base => intro _ _; exact ⟨hx, rfl⟩
  | succ k hik ih =>
    intro hk hC
    have hi : i ≤ R := by omega
    have hCi : mt_blk n (ps i) x ∈ mtLC.Ps G τ i := by
      rw [S.Ps hi]; exact mt_blk_mem_blocks hx
    have hCk := mtLC.persist G τ hik (Nat.le_succ k) hCi hC
    obtain ⟨hxk, hek⟩ := ih (by omega) hCk
    rw [S.Ps hk] at hC
    obtain ⟨h, hh, he⟩ := mt_mem_blocks.1 hC
    have := mt_blk_eq_blk (S.hm k (by omega)) hh (he.symm.trans hek.symm)
    subst this
    exact ⟨hh, he.symm⟩

lemma mt_blk_unique (S : mt_Seq n m T H Cp thr G τ R ps) {i j x y : ℕ} (hi : i ≤ R) (hj : j ≤ R)
    (hx : IsRep n (ps i) x) (hy : IsRep n (ps j) y)
    (he : mt_blk n (ps i) x = mt_blk n (ps j) y) : x = y := by
  rcases le_total i j with hij | hji
  · have hC : mt_blk n (ps i) x ∈ mtLC.Ps G τ j := by
      rw [he, S.Ps hj]; exact mt_blk_mem_blocks hy
    obtain ⟨hxj, hej⟩ := mt_stable S hx j hij hj hC
    exact mt_blk_inj hxj (hej.trans he)
  · have hC : mt_blk n (ps j) y ∈ mtLC.Ps G τ i := by
      rw [← he, S.Ps hi]; exact mt_blk_mem_blocks hx
    obtain ⟨hyi, hei⟩ := mt_stable S hy i hji hi hC
    exact (mt_blk_inj hyi (hei.trans he.symm)).symm

lemma mt_repr_eq (S : mt_Seq n m T H Cp thr G τ R ps) {i x : ℕ} (hi : i ≤ R)
    (hx : IsRep n (ps i) x) : mt_repr n R ps (mt_blk n (ps i) x) = x := by
  classical
  have h : ∃ x' i', i' ≤ R ∧ IsRep n (ps i') x' ∧ mt_blk n (ps i) x = mt_blk n (ps i') x' :=
    ⟨x, i, hi, hx, rfl⟩
  unfold mt_repr
  rw [dif_pos h]
  obtain ⟨i', hi', hx', he⟩ := Classical.choose_spec h
  exact (mt_blk_unique S hi hi' hx hx' he).symm

lemma mt_mem_edges {gp : ℕ → ℤ} {i h : ℕ} {e : ℕ × Finset ℕ} :
    e ∈ mt_edges n ps gp i h ↔ ∃ x, (x < n ∧ ps i x = x ∧ ps (i + 1) x = h ∧ x ≠ h) ∧
      e = ((gp x).toNat, mt_blk n (ps i) x) := by
  unfold mt_edges
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma mt_legal_join (S : mt_Seq n m T H Cp thr G τ R ps) {gp : ℕ → ℤ} {i h : ℕ} (hi : i < R)
    (hJ : JoinParents n m T H Cp thr (ps i) (ps (i + 1)) gp)
    (hh : IsRep n (ps (i + 1)) h) (hgen : mt_blk n (ps (i + 1)) h ∉ mtLC.Ps G τ i) :
    LegalJoin G τ (mt_repr n R ps) ⟨mt_blk n (ps (i + 1)) h,
      (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h),
      mt_blk n (ps i) h, mt_edges n ps gp i h⟩ := by
  have hp := S.hrep i (by omega)
  have hm := S.hm i hi
  have hc := S.hc
  have hhp : IsRep n (ps i) h := mt_rep_of_rep' hm hh
  have hG : GenuineAt n m T H Cp thr (ps i) h := by
    by_contra hng
    rw [← mt_blk_same hp hm hhp hh.2] at hng
    exact hgen (by rw [hng, S.Ps (by omega)]; exact mt_blk_mem_blocks hhp)
  obtain ⟨y, hy, hyh, hMy⟩ := hG
  have memK : ∀ B, B ∈ (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h) ↔
      ∃ z, IsRep n (ps i) z ∧ B = mt_blk n (ps i) z ∧ MR n m T H Cp thr (ps i) h z := by
    intro B
    rw [Finset.mem_filter, mt_mem_blocks]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hs⟩; exact ⟨z, hz, rfl, (mt_sub_iff hm hh hz).1 hs⟩
    · rintro ⟨z, hz, rfl, hM⟩; exact ⟨⟨z, hz, rfl⟩, (mt_sub_iff hm hh hz).2 hM⟩
  have hhK := (memK (mt_blk n (ps i) h)).2 ⟨h, hhp, rfl, mt_MR_refl h⟩
  have hyK := (memK (mt_blk n (ps i) y)).2 ⟨y, hy, rfl, hMy⟩
  have hcls : ∀ z, IsRep n (ps i) z → (ps (i + 1) z = h ↔ MR n m T H Cp thr (ps i) h z) := by
    intro z hz
    have := mt_merge_rep hm hhp hz.1
    rw [hz.2, hh.2] at this
    exact this
  obtain ⟨par, dep, hpar⟩ := hJ
  refine ⟨?_, ?_, hhK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.one_lt_card.2 ⟨_, hhK, _, hyK, fun he => hyh (mt_blk_inj hhp he).symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨z, hz, rfl, -⟩ := (memK A).1 hA
      exact ⟨⟨z, mt_self_mem hz⟩, (Finset.mem_filter.1 hA).2⟩
    · ext v
      simp only [Finset.mem_biUnion, id]
      constructor
      · rintro ⟨A, hA, hv⟩; exact (Finset.mem_filter.1 hA).2 hv
      · intro hv
        have hv' := mt_mem_blk.1 hv
        refine ⟨mt_blk n (ps i) (ps i v), (memK _).2 ⟨ps i v, mt_rep_of hp hv'.1, rfl, ?_⟩,
          mt_mem_blk.2 ⟨hv'.1, rfl⟩⟩
        exact (mt_merge_rep hm hhp hv'.1).1 (by rw [hv'.2, hh.2])
    · intro A hA B hB hne
      exact (mt_partition_blocks hp).2.2 A (Finset.mem_filter.1 hA).1 B
        (Finset.mem_filter.1 hB).1 hne
  · intro B hB
    obtain ⟨z, hz, rfl, hM⟩ := (memK B).1 hB
    have hH : Heavy n m T H Cp thr (ps i) h h := (mt_heavy_self_iff hm hhp).2 hh.2
    rcases hH.2.2 z hz hM with h1 | h1
    · exact h1.le
    · exact h1.1.le
  · show mt_repr n R ps (mt_blk n (ps (i + 1)) h) = mt_repr n R ps (mt_blk n (ps i) h)
    rw [mt_repr_eq S (by omega) hh, mt_repr_eq S (by omega) hhp]
  · show ((mt_edges n ps gp i h).map Prod.snd).Nodup
    unfold mt_edges
    rw [List.map_map]
    apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro a ha b _ he
    simp only [Function.comp, Finset.mem_toList, Finset.mem_filter] at ha he
    exact mt_blk_inj ⟨Finset.mem_range.1 ha.1, ha.2.1⟩ he
  · show ((mt_edges n ps gp i h).map Prod.snd).toFinset =
      (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h) \ {mt_blk n (ps i) h}
    ext B
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, ⟨hx, hpx, hp'x, hxh⟩, rfl⟩ := mt_mem_edges.1 he
      exact ⟨(memK _).2 ⟨x, ⟨hx, hpx⟩, rfl, (hcls x ⟨hx, hpx⟩).1 hp'x⟩,
        fun he => hxh (mt_blk_inj ⟨hx, hpx⟩ he)⟩
    · rintro ⟨hB, hne⟩
      obtain ⟨z, hz, rfl, hM⟩ := (memK B).1 hB
      refine ⟨_, mt_mem_edges.2 ⟨z, ⟨hz.1, hz.2, (hcls z hz).2 hM, ?_⟩, rfl⟩, rfl⟩
      rintro rfl; exact hne rfl
  · intro u B he
    obtain ⟨x, ⟨hx, hpx, hp'x, hxh⟩, he'⟩ := mt_mem_edges.1 he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hxr : IsRep n (ps i) x := ⟨hx, hpx⟩
    obtain ⟨u, hu, hgu, hpu, hpr, hne, hM, ht, -, -⟩ :=
      hpar x hxr (by rw [hp'x]; exact fun e => hxh e.symm)
    refine ⟨mt_blk n (ps i) (par x), (memK _).2 ⟨par x, hpr, rfl, ?_⟩, ?_, ?_, ?_⟩
    · exact mt_MR_trans ((hcls x hxr).1 hp'x) hM
    · rw [hgu, Int.toNat_natCast]; exact mt_mem_blk.2 ⟨hu, hpu⟩
    · intro he; exact hne (mt_blk_inj hpr he)
    · rw [hgu, Int.toNat_natCast, mt_weight_blk hc]; exact (hc.hthr _).1 ht
  · intro B hB
    obtain ⟨z, hz, rfl, hM⟩ := (memK B).1 hB
    clear hB
    induction hd : dep z using Nat.strong_induction_on generalizing z with
    | _ k ih =>
      by_cases hzh : z = h
      · subst hzh; exact Relation.ReflTransGen.refl
      · have hp'z : ps (i + 1) z = h := (hcls z hz).2 hM
        obtain ⟨u, hu, hgu, hpu, hpr, -, hM2, -, -, hd2⟩ :=
          hpar z hz (by rw [hp'z]; exact fun e => hzh e.symm)
        have hMp : MR n m T H Cp thr (ps i) h (par z) := mt_MR_trans hM hM2
        have hp'p : ps (i + 1) (par z) = h := (hcls _ hpr).2 hMp
        have hedge : childRelation ⟨mt_blk n (ps (i + 1)) h,
            (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h),
            mt_blk n (ps i) h, mt_edges n ps gp i h⟩
            (mt_blk n (ps i) (par z)) (mt_blk n (ps i) z) := by
          refine ⟨u, ?_, mt_mem_blk.2 ⟨hu, hpu⟩⟩
          show (u, mt_blk n (ps i) z) ∈ mt_edges n ps gp i h
          exact mt_mem_edges.2 ⟨z, ⟨hz.1, hz.2, hp'z, hzh⟩, by rw [hgu, Int.toNat_natCast]⟩
        by_cases hph : par z = h
        · rw [hph] at hedge; exact Relation.ReflTransGen.single hedge
        · have hlt : dep (par z) < dep z := hd2 (by rw [hp'p]; exact fun e => hph e.symm)
          exact (ih (dep (par z)) (hd ▸ hlt) (par z) hpr hMp rfl).tail hedge

end S

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

structure mt_Run (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (G : Network) (τ : ℝ) (R : ℕ)
    (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) : Prop where
  S : mt_Seq n m T H Cp thr G τ R ps
  hR1 : 1 ≤ R
  hn : 1 ≤ n
  hJ : ∀ i < R, JoinParents n m T H Cp thr (ps i) (ps (i + 1)) gp
  hfin : ∀ q < n, ps R q = q →
    (SourceAt n m T H Cp thr (ps (R - 1)) q → gp q = n) ∧
    (¬ SourceAt n m T H Cp thr (ps (R - 1)) q → ∃ u < n, gp q = u ∧
      ∃ a c, IsRep n (ps (R - 1)) a ∧ IsRep n (ps (R - 1)) c ∧ ps (R - 1) u = a ∧ ps R a ≠ q ∧
        ps R c = q ∧ thr (wsum m T H Cp (ps (R - 1)) u c))

noncomputable def mt_FS (G : Network) (τ : ℝ) (R : ℕ) : Parts := by
  classical
  exact (mtLC.Ps G τ R).filter fun C => FinalSource G τ (mtLC.Ps G τ (R - 1)) C

noncomputable def mt_parents (G : Network) (τ : ℝ) (R : ℕ) : Finset (Finset ℕ) :=
  (Finset.range R).biUnion (fun i => (mtLC.Ps G τ (i + 1)).filter (fun C => C ∉ mtLC.Ps G τ i))

noncomputable def mt_con (G : Network) (τ : ℝ) (n R : ℕ) (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ)
    (tl : ℕ → List ℕ) (gl : List ℕ) (ret : ℕ → ℕ) : Construction :=
  ⟨R, mtLC.Ps G τ, mt_repr n R ps, (mt_parents G τ R).toList.map (mt_join G τ n R ps gp),
    fun C => tl (mt_repr n R ps C), gl,
    (mtLC.Ps G τ R \ mt_FS G τ R).toList.map (fun Q => ((gp (mt_repr n R ps Q)).toNat, Q)), ret⟩

lemma mt_dummy {G : Network} {n : ℕ} (hv : G.vertices = Finset.range n) (hn : 1 ≤ n) :
    dummy G = n := by
  unfold dummy; rw [hv]
  have : (Finset.range n).sup id = n - 1 := by
    apply le_antisymm
    · apply Finset.sup_le; intro b hb; rw [Finset.mem_range] at hb; simp only [id]; omega
    · exact Finset.le_sup (f := id) (Finset.mem_range.2 (by omega))
  omega

lemma mt_depth (E : List (ℕ × ℕ)) (ρ : ℕ)
    (huniq : ∀ w w' u, (w, u) ∈ E → (w', u) ∈ E → w = w')
    (hroot : ∀ w, (w, ρ) ∉ E)
    (hreach : ∀ v u, (v, u) ∈ E → Relation.ReflTransGen (fun a b => (a, b) ∈ E) ρ v) :
    ∃ D : ℕ → ℕ, ∀ v u, (v, u) ∈ E → D v < D u := by
  classical
  let D : ℕ → ℕ := fun x => if h : ∃ k, mtLC.reachN E ρ k x then Nat.find h else 0
  refine ⟨D, ?_⟩
  intro v u he
  have hv := mtLC.rtg_reachN (hreach v u he)
  have hu : ∃ k, mtLC.reachN E ρ k u := ⟨Nat.find hv + 1, v, Nat.find_spec hv, he⟩
  simp only [D, dif_pos hv, dif_pos hu]
  rcases hk : Nat.find hu with _ | k
  · have := Nat.find_spec hu
    rw [hk] at this
    exact absurd (this ▸ he) (hroot v)
  · have := Nat.find_spec hu
    rw [hk] at this
    obtain ⟨w, hw, hwu⟩ := this
    rw [huniq w v u hwu he] at hw
    have := Nat.find_min' hv hw
    omega

section
variable {n m : ℕ} {T H Cp : ℕ → ℕ} {thr : ℕ → Prop} {G : Network} {τ : ℝ} {R : ℕ}
  {ps : ℕ → ℕ → ℕ} {gp : ℕ → ℤ}

lemma mt_mem_FS {C : Finset ℕ} : C ∈ mt_FS G τ R ↔
    C ∈ mtLC.Ps G τ R ∧ FinalSource G τ (mtLC.Ps G τ (R - 1)) C := by
  classical
  unfold mt_FS; rw [Finset.mem_filter]

lemma mt_mem_parents {C : Finset ℕ} : C ∈ mt_parents G τ R ↔
    ∃ i < R, C ∈ mtLC.Ps G τ (i + 1) ∧ C ∉ mtLC.Ps G τ i := by
  unfold mt_parents
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]

lemma mt_Run.mR (X : mt_Run n m T H Cp thr G τ R ps gp) :
    MergeMap n m T H Cp thr (ps (R - 1)) (ps R) := by
  have := X.S.hm (R - 1) (by have := X.hR1; omega)
  rwa [Nat.sub_add_cancel X.hR1] at this

lemma mt_Run.join_eq (X : mt_Run n m T H Cp thr G τ R ps gp) {i h : ℕ} (hi : i < R)
    (hh : IsRep n (ps (i + 1)) h) (hgen : mt_blk n (ps (i + 1)) h ∉ mtLC.Ps G τ i) :
    mt_join G τ n R ps gp (mt_blk n (ps (i + 1)) h) = ⟨mt_blk n (ps (i + 1)) h,
      (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h),
      mt_blk n (ps i) h, mt_edges n ps gp i h⟩ := by
  have hC : mt_blk n (ps (i + 1)) h ∈ mtLC.Ps G τ (i + 1) := by
    rw [X.S.Ps hi]; exact mt_blk_mem_blocks hh
  have hgi := mtLC.gi_eq G τ hC hgen
  unfold mt_join
  rw [hgi, mt_repr_eq X.S hi hh, X.S.Ps (le_of_lt hi)]

lemma mt_Run.parent_of (X : mt_Run n m T H Cp thr G τ R ps gp) {C : Finset ℕ}
    (hC : C ∈ mt_parents G τ R) : ∃ i < R, ∃ h, IsRep n (ps (i + 1)) h ∧
      C = mt_blk n (ps (i + 1)) h ∧ C ∉ mtLC.Ps G τ i ∧ C ∈ mtLC.Ps G τ (i + 1) := by
  obtain ⟨i, hi, h1, h2⟩ := mt_mem_parents.1 hC
  have h1' := h1
  rw [X.S.Ps hi] at h1'
  obtain ⟨h, hh, rfl⟩ := mt_mem_blocks.1 h1'
  exact ⟨i, hi, h, hh, rfl, h2, h1⟩

lemma mt_Run.fs_iff (X : mt_Run n m T H Cp thr G τ R ps gp) {q : ℕ} (hq : IsRep n (ps R) q) :
    mt_blk n (ps R) q ∈ mt_FS G τ R ↔ SourceAt n m T H Cp thr (ps (R - 1)) q := by
  have hR := X.hR1
  rw [mt_mem_FS, X.S.Ps (by omega : R - 1 ≤ R)]
  rw [← mt_finalSource_iff X.S.hc (X.S.hrep (R - 1) (by omega)) (X.S.hrep R le_rfl) X.mR hq]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [X.S.Ps le_rfl]; exact mt_blk_mem_blocks hq, h⟩

variable (tl : ℕ → List ℕ) (gl : List ℕ) (ret : ℕ → ℕ)

lemma mt_preOK (X : mt_Run n m T H Cp thr G τ R ps gp) :
    mtLC.PreOK G τ (mt_con G τ n R ps gp tl gl ret) := by
  refine ⟨X.hR1, rfl, fun N hN => mt_repr_mem N hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [mt_con, List.mem_map, Finset.mem_toList] at hj
    obtain ⟨C, hC, rfl⟩ := hj
    obtain ⟨i, hi, h, hh, rfl, h2, h1⟩ := X.parent_of hC
    refine ⟨?_, i, hi, h1, h2, ?_⟩
    · rw [X.join_eq hi hh h2]; exact mt_legal_join X.S hi (X.hJ i hi) hh h2
    · rw [X.join_eq hi hh h2]
      show (mt_blocks n (ps i)).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h) =
        (mtLC.Ps G τ i).filter (fun B => B ⊆ mt_blk n (ps (i + 1)) h)
      rw [X.S.Ps (le_of_lt hi)]
  · show (((mt_parents G τ R).toList.map (mt_join G τ n R ps gp)).map JoinGuide.parent).Nodup
    rw [List.map_map]
    have : (JoinGuide.parent ∘ mt_join G τ n R ps gp) = id := rfl
    rw [this, List.map_id]; exact Finset.nodup_toList _
  · intro i hi C hC hC'
    exact ⟨mt_join G τ n R ps gp C, List.mem_map.2 ⟨C, Finset.mem_toList.2
      (mt_mem_parents.2 ⟨i, hi, hC, hC'⟩), rfl⟩, rfl⟩
  · show (((mtLC.Ps G τ R \ mt_FS G τ R).toList.map
      (fun Q => ((gp (mt_repr n R ps Q)).toNat, Q))).map Prod.snd).Nodup
    rw [List.map_map]
    have : (Prod.snd ∘ fun Q => ((gp (mt_repr n R ps Q)).toNat, Q)) = id := rfl
    rw [this, List.map_id]; exact Finset.nodup_toList _
  · show (((mtLC.Ps G τ R \ mt_FS G τ R).toList.map
      (fun Q => ((gp (mt_repr n R ps Q)).toNat, Q))).map Prod.snd).toFinset = _
    rw [List.map_map]
    have : (Prod.snd ∘ fun Q => ((gp (mt_repr n R ps Q)).toNat, Q)) = id := rfl
    rw [this, List.map_id, Finset.toList_toFinset]
    rfl
  · intro u Q huQ
    simp only [mt_con, List.mem_map, Finset.mem_toList, Prod.mk.injEq] at huQ
    obtain ⟨Q', hQ', rfl, rfl⟩ := huQ
    rw [Finset.mem_sdiff] at hQ'
    obtain ⟨hQR, hQF⟩ := hQ'
    have hR := X.hR1
    rw [X.S.Ps le_rfl] at hQR
    obtain ⟨q, hq, rfl⟩ := mt_mem_blocks.1 hQR
    have hnS : ¬ SourceAt n m T H Cp thr (ps (R - 1)) q := fun hS => hQF ((X.fs_iff hq).2 hS)
    obtain ⟨u, hu, hgu, a, c, ha, hc', hua, hab, hcq, ht⟩ := (X.hfin q hq.1 hq.2).2 hnS
    rw [mt_repr_eq X.S le_rfl hq, hgu, Int.toNat_natCast]
    have hmR := X.mR
    have hPs : mtLC.Ps G τ (R - 1) = mt_blocks n (ps (R - 1)) := X.S.Ps (by omega)
    refine ⟨mt_blk n (ps (R - 1)) a, ?_, mt_blk n (ps (R - 1)) c, ?_,
      mt_mem_blk.2 ⟨hu, hua⟩, ?_, ?_, ?_⟩
    · show _ ∈ mtLC.Ps G τ (R - 1); rw [hPs]; exact mt_blk_mem_blocks ha
    · show _ ∈ mtLC.Ps G τ (R - 1); rw [hPs]; exact mt_blk_mem_blocks hc'
    · rw [Finset.disjoint_left]
      intro v hv hvq
      rw [mt_mem_blk] at hv hvq
      have := (mt_merge_iff hmR hv.1 ha.1).2 (by rw [hv.2, ha.2]; exact mt_MR_refl _)
      exact hab (this ▸ hvq.2)
    · have := mt_blk_sub hmR hc'
      rwa [hcq] at this
    · rw [mt_weight_blk X.S.hc]; exact (X.S.hc.hthr _).1 ht

lemma mt_classify (S : mt_Seq n m T H Cp thr G τ R ps) {u : ℕ} (hu : u < n) :
    ps R u = u ∨ ∃ k < R, ps k u = u ∧ ps (k + 1) u ≠ u := by
  have key : ∀ k ≤ R, ps k u = u ∨ ∃ i < k, ps i u = u ∧ ps (i + 1) u ≠ u := by
    intro k
    induction k with
    | zero => intro _; left; exact S.h0 u hu
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨i, hi, h1, h2⟩
      · by_cases h' : ps (k + 1) u = u
        · left; exact h'
        · right; exact ⟨k, by omega, h, h'⟩
      · right; exact ⟨i, by omega, h1, h2⟩
  rcases key R le_rfl with h | ⟨i, hi, h1, h2⟩
  · left; exact h
  · right; exact ⟨i, hi, h1, h2⟩

lemma mt_Run.gen_of (X : mt_Run n m T H Cp thr G τ R ps gp) {k u : ℕ} (hk : k < R) (hu : u < n)
    (h1 : ps k u = u) (h2 : ps (k + 1) u ≠ u) :
    IsRep n (ps (k + 1)) (ps (k + 1) u) ∧
      mt_blk n (ps (k + 1)) (ps (k + 1) u) ∉ mtLC.Ps G τ k := by
  have hh := mt_rep_of (X.S.hrep (k + 1) hk) hu
  refine ⟨hh, fun hmem => ?_⟩
  rw [X.S.Ps (le_of_lt hk)] at hmem
  obtain ⟨z, hz, he⟩ := mt_mem_blocks.1 hmem
  have hhk := mt_rep_of_rep' (X.S.hm k hk) hh
  have a1 : ps (k + 1) u ∈ mt_blk n (ps k) z := he ▸ mt_self_mem hh
  have a2 : u ∈ mt_blk n (ps k) z := he ▸ mt_mem_blk.2 ⟨hu, rfl⟩
  rw [mt_mem_blk] at a1 a2
  rw [hhk.2] at a1
  rw [h1] at a2
  exact h2 (a1.2.trans a2.2.symm)

lemma mt_guide_iff (X : mt_Run n m T H Cp thr G τ R ps gp) (w u : ℕ) :
    (w, u) ∈ (mt_con G τ n R ps gp tl gl ret).guide G τ ↔ u < n ∧ (gp u).toNat = w := by
  have hR := X.hR1
  rw [mtLC.mem_guide]
  constructor
  · rintro (⟨j, hj, e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨Q, hQ, h1, h2⟩)
    · simp only [mt_con, List.mem_map, Finset.mem_toList] at hj
      obtain ⟨C, hC, rfl⟩ := hj
      obtain ⟨i, hi, h, hh, rfl, h2', -⟩ := X.parent_of hC
      rw [X.join_eq hi hh h2'] at he
      obtain ⟨x, ⟨hx, hpx, -, -⟩, rfl⟩ := mt_mem_edges.1 he
      have := mt_repr_eq X.S (le_of_lt (Nat.lt_succ_of_lt hi) |> fun _ => (by omega : i ≤ R))
        (show IsRep n (ps i) x from ⟨hx, hpx⟩)
      change mt_repr n R ps (mt_blk n (ps i) x) = u at h2
      rw [this] at h2
      subst h2
      exact ⟨hx, h1⟩
    · simp only [mt_con, List.mem_map, Finset.mem_toList] at he
      obtain ⟨Q, hQ, rfl⟩ := he
      rw [Finset.mem_sdiff, X.S.Ps le_rfl] at hQ
      obtain ⟨q, hq, rfl⟩ := mt_mem_blocks.1 hQ.1
      change mt_repr n R ps (mt_blk n (ps R) q) = u at h2
      rw [mt_repr_eq X.S le_rfl hq] at h2
      subst h2
      refine ⟨hq.1, ?_⟩
      change (gp (mt_repr n R ps (mt_blk n (ps R) q))).toNat = w at h1
      rwa [mt_repr_eq X.S le_rfl hq] at h1
    · change Q ∈ mt_FS G τ R at hQ
      have hQ' := (mt_mem_FS.1 hQ).1
      rw [X.S.Ps le_rfl] at hQ'
      obtain ⟨q, hq, rfl⟩ := mt_mem_blocks.1 hQ'
      change mt_repr n R ps (mt_blk n (ps R) q) = u at h2
      rw [mt_repr_eq X.S le_rfl hq] at h2
      subst h2
      have hS := (X.fs_iff hq).1 hQ
      have := (X.hfin q hq.1 hq.2).1 hS
      refine ⟨hq.1, ?_⟩
      rw [this, ← h1, mt_dummy X.S.hc.verts X.hn]
      simp
  · rintro ⟨hu, rfl⟩
    rcases mt_classify X.S hu with hfin | ⟨k, hk, h1, h2⟩
    · have hq : IsRep n (ps R) u := ⟨hu, hfin⟩
      by_cases hS : SourceAt n m T H Cp thr (ps (R - 1)) u
      · right; right
        refine ⟨mt_blk n (ps R) u, (X.fs_iff hq).2 hS, ?_, mt_repr_eq X.S le_rfl hq⟩
        rw [(X.hfin u hu hfin).1 hS, mt_dummy X.S.hc.verts X.hn]
        simp
      · right; left
        refine ⟨((gp u).toNat, mt_blk n (ps R) u), ?_, rfl, mt_repr_eq X.S le_rfl hq⟩
        show _ ∈ (mtLC.Ps G τ R \ mt_FS G τ R).toList.map
          (fun Q => ((gp (mt_repr n R ps Q)).toNat, Q))
        refine List.mem_map.2 ⟨mt_blk n (ps R) u, Finset.mem_toList.2 ?_, ?_⟩
        · rw [Finset.mem_sdiff, X.S.Ps le_rfl]
          exact ⟨mt_blk_mem_blocks hq, fun h => hS ((X.fs_iff hq).1 h)⟩
        · rw [mt_repr_eq X.S le_rfl hq]
    · obtain ⟨hh, hgen⟩ := X.gen_of hk hu h1 h2
      left
      have hC : mt_blk n (ps (k + 1)) (ps (k + 1) u) ∈ mt_parents G τ R :=
        mt_mem_parents.2 ⟨k, hk, by rw [X.S.Ps hk]; exact mt_blk_mem_blocks hh, hgen⟩
      refine ⟨mt_join G τ n R ps gp (mt_blk n (ps (k + 1)) (ps (k + 1) u)),
        List.mem_map.2 ⟨_, Finset.mem_toList.2 hC, rfl⟩,
        ((gp u).toNat, mt_blk n (ps k) u), ?_, rfl, mt_repr_eq X.S (by omega) ⟨hu, h1⟩⟩
      rw [X.join_eq hk hh hgen]
      exact mt_mem_edges.2 ⟨u, ⟨hu, h1, rfl, fun e => h2 e.symm⟩, rfl⟩

lemma mt_gp_range (X : mt_Run n m T H Cp thr G τ R ps gp) {v : ℕ} (hv : v < n) :
    0 ≤ gp v ∧ (gp v).toNat ≤ n := by
  rcases mt_classify X.S hv with hfin | ⟨k, hk, h1, h2⟩
  · by_cases hS : SourceAt n m T H Cp thr (ps (R - 1)) v
    · rw [(X.hfin v hv hfin).1 hS]; simp
    · obtain ⟨u, hu, hgu, -⟩ := (X.hfin v hv hfin).2 hS
      rw [hgu]; simp; omega
  · obtain ⟨par, dep, hpar⟩ := X.hJ k hk
    obtain ⟨u, hu, hgu, -⟩ := hpar v ⟨hv, h1⟩ h2
    rw [hgu]; simp; omega

lemma mt_Run.acyclic (X : mt_Run n m T H Cp thr G τ R ps gp) :
    ∃ dep : ℕ → ℕ, ∀ v < n, 0 ≤ gp v ∧ (gp v).toNat ≤ n ∧
      ((gp v).toNat < n → dep (gp v).toNat < dep v) := by
  have hpre := mt_preOK (fun _ => []) [] (fun _ => 0) X
  have hd := mt_dummy X.S.hc.verts X.hn
  obtain ⟨D, hD⟩ := mt_depth ((mt_con G τ n R ps gp (fun _ => []) [] (fun _ => 0)).guide G τ)
    (dummy G)
    (fun w w' u h1 h2 => by
      rw [mt_guide_iff _ _ _ X] at h1 h2; rw [← h1.2, ← h2.2])
    (fun w h => by
      rw [mt_guide_iff _ _ _ X, hd] at h; omega)
    (fun v u h => by
      rw [mt_guide_iff _ _ _ X] at h
      obtain ⟨hu, rfl⟩ := h
      rcases (Nat.lt_or_ge (gp u).toNat n) with hlt | hge
      · exact mtLC.reach_all hpre (by rw [X.S.hc.verts]; exact Finset.mem_range.2 hlt)
      · have : (gp u).toNat = dummy G := by have := (mt_gp_range X hu).2; omega
        rw [this])
  refine ⟨D, fun v hv => ⟨(mt_gp_range X hv).1, (mt_gp_range X hv).2, fun hlt => ?_⟩⟩
  exact hD _ _ ((mt_guide_iff _ _ _ X _ _).2 ⟨hv, rfl⟩)

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

lemma mt_list_sum {α : Type} [Inhabited α] (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f l[j]! := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    ring

lemma mt_greedy_perm (V : Finset ℕ) : ∀ (l : List ℕ) (g1 g2 : List (Finset ℕ)),
    g1.Perm g2 → Greedy V g1 l → Greedy V g2 l := by
  intro l
  induction l with
  | nil =>
    intro g1 g2 hp h
    unfold Greedy at h ⊢
    subst h
    exact List.Perm.eq_nil hp.symm
  | cons v rest ih =>
    intro g1 g2 hp h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have huc : ∀ u, uncoveredCount g1 u = uncoveredCount g2 u := fun u =>
      (hp.filter _).length_eq
    refine ⟨h1, (huc v) ▸ h2, fun u hu => (huc u) ▸ (huc v) ▸ h3 u hu, ?_⟩
    exact ih _ _ (hp.filter _) h4

lemma mt_greedy_mem (V : Finset ℕ) : ∀ (l : List ℕ) (g : List (Finset ℕ)),
    Greedy V g l → ∀ v ∈ l, v ∈ V := by
  intro l
  induction l with
  | nil => intro _ _ v hv; simp at hv
  | cons a rest ih =>
    intro g h v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact ih _ h.2.2.2 v hv

section Run
variable {G : IntegerInput} {r d : ℕ} {L : ℚ} {n m : ℕ} {T H Cp : ℕ → ℕ} {R : ℕ}
  {ps : ℕ → ℕ → ℕ} {gp : ℕ → ℤ} {tl : ℕ → List ℕ} {gl : List ℕ}

lemma mt_compat (X : TRunOK G r d L n m T H Cp R ps gp tl gl) :
    mt_Compat n m T H Cp (thrOf L.num.toNat L.den d) G.network ((L : ℝ) / (4 * d)) := by
  have hd' : (0 : ℝ) < 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast X.hd
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Finset.range G.n = _; rw [X.hn]
  · intro u C
    unfold weight IntegerInput.network
    simp only [List.map_map]
    rw [mt_list_sum, X.hm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.comp_apply, X.harcs j (Finset.mem_range.1 hj)]
    simp only [Finset.mem_singleton]
  · intro j hj
    have hj' : j < G.arcs.length := by rw [X.hm]; exact hj
    have hmem : (⟨T j, H j, (Cp j : ℝ)⟩ : Arc) ∈ G.network.arcs := by
      show _ ∈ G.arcs.map _
      refine List.mem_map.2 ⟨G.arcs[j], List.getElem_mem hj', ?_⟩
      have := X.harcs j hj
      rw [getElem!_pos G.arcs j hj'] at this
      rw [this]
    have := (X.hprep.1 _ hmem).2.1
    have h2 : H j ∈ Finset.range G.n := this
    rw [Finset.mem_range, X.hn] at h2
    exact h2
  · intro w
    have hnum : (0 : ℤ) < L.num := Rat.num_pos.2 X.hL
    have e1 : ((L.num.toNat : ℕ) : ℤ) = L.num := Int.toNat_of_nonneg hnum.le
    have hden : (0 : ℝ) < L.den := by exact_mod_cast L.den_pos
    unfold thrOf
    rw [e1, Rat.cast_def, div_div, div_lt_iff₀ (mul_pos hden hd')]
    rw [show (w : ℝ) * ((L.den : ℝ) * (4 * d)) = ((4 * (d : ℤ) * (L.den : ℤ) * (w : ℤ) : ℤ) : ℝ) by
      push_cast; ring]
    exact Int.cast_lt.symm
  · exact div_pos (Rat.cast_pos.2 X.hL) hd'

lemma mt_run_of (X : TRunOK G r d L n m T H Cp R ps gp tl gl) :
    mt_Run n m T H Cp (thrOf L.num.toNat L.den d) G.network ((L : ℝ) / (4 * d)) R ps gp :=
  ⟨⟨mt_compat X, X.ps0, X.rep, X.merge⟩, X.hR, by have := X.hd; have := X.hdn; omega,
    X.joins, X.finals⟩

end Run

theorem mt_acyclic : GuideAcyclic := by
  intro G r d L n m T H Cp R ps gp tl gl X
  exact (mt_run_of X).acyclic

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

section Legal
variable {G : IntegerInput} {r d : ℕ} {L : ℚ} {n m : ℕ} {T H Cp : ℕ → ℕ} {R : ℕ}
  {ps : ℕ → ℕ → ℕ} {gp : ℕ → ℤ} {tl : ℕ → List ℕ} {gl : List ℕ}

lemma mt_r_lt (X : TRunOK G r d L n m T H Cp R ps gp tl gl) : r < n := by
  have h2 : r ∈ Finset.range G.n := X.hprep.2.1
  rw [Finset.mem_range, X.hn] at h2
  exact h2

lemma mt_mem_uS (X : TRunOK G r d L n m T H Cp R ps gp tl gl) {C : Finset ℕ} :
    C ∈ unchangedSources G.network r ((L : ℝ) / (4 * d))
      (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (R - 1)) ↔
      ∃ x, UnchSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) (ps R) r x ∧
        C = mt_blk n (ps (R - 1)) x := by
  have XR := mt_run_of X
  have hR := X.hR
  have hp := X.rep (R - 1) (by omega)
  have hp' := X.rep R le_rfl
  have hmR := XR.mR
  have hc := XR.S.hc
  have hr := mt_r_lt X
  classical
  unfold unchangedSources
  rw [Finset.mem_filter, XR.S.Ps (by omega : R - 1 ≤ R)]
  constructor
  · rintro ⟨hC, hrC, hF⟩
    obtain ⟨x, hx, rfl⟩ := mt_mem_blocks.1 hC
    have hM := hF.1
    rw [← mt_blocks_merge hc hp hp' hmR] at hM
    obtain ⟨h, hh, he⟩ := mt_mem_blocks.1 hM
    have hxh := mt_blk_eq_blk hmR hh he.symm
    subst hxh
    refine ⟨x, ⟨hx, hh.2, (mt_blk_same hp hmR hx hh.2).1 he.symm, ?_, ?_⟩, rfl⟩
    · rw [he] at hF; exact (mt_finalSource_iff hc hp hp' hmR hh).1 hF
    · intro hrx; exact hrC (mt_mem_blk.2 ⟨hr, hrx⟩)
  · rintro ⟨x, ⟨hx, hx', hng, hS, hrx⟩, rfl⟩
    have hsame := (mt_blk_same hp hmR hx hx').2 hng
    refine ⟨mt_blk_mem_blocks hx, fun h => hrx (mt_mem_blk.1 h).2, ?_⟩
    rw [← hsame]
    exact (mt_finalSource_iff hc hp hp' hmR ⟨hx.1, hx'⟩).2 hS

lemma mt_tails (X : TRunOK G r d L n m T H Cp R ps gp tl gl) :
    ∀ C ∈ unchangedSources G.network r ((L : ℝ) / (4 * d))
      (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (R - 1)),
      SortedTails G.network C (tl (mt_repr n R ps C)) := by
  intro C hC
  obtain ⟨x, hU, rfl⟩ := (mt_mem_uS X).1 hC
  have XR := mt_run_of X
  have hR := X.hR
  rw [mt_repr_eq XR.S (by omega) hU.1]
  obtain ⟨h1, h2, h3⟩ := X.tails x hU
  have hc := XR.S.hc
  refine ⟨h1, ?_, ?_⟩
  · ext u
    classical
    unfold positiveExternalTails
    rw [List.mem_toFinset, h2, Finset.mem_filter, Finset.mem_sdiff, mt_weight_blk hc, mt_mem_blk,
      hc.verts, Finset.mem_range, Nat.cast_pos]
    tauto
  · exact h3.imp (fun h => by rw [mt_weight_blk hc, mt_weight_blk hc]; exact_mod_cast h)

lemma mt_greedy (X : TRunOK G r d L n m T H Cp R ps gp tl gl) :
    Greedy G.network.vertices ((unchangedSources G.network r ((L : ℝ) / (4 * d))
      (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (R - 1))).toList.flatMap
        (fun C => fullGroups d (tl (mt_repr n R ps C)))) gl := by
  classical
  have XR := mt_run_of X
  have hR := X.hR
  rw [XR.S.hc.verts]
  apply mt_greedy_perm _ gl _ _ _ X.greedy
  rw [← List.flatMap_map (mt_repr n R ps) (fun x => fullGroups d (tl x))]
  apply List.Perm.flatMap_right
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _)]
  · intro a
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨-, hU⟩
      exact ⟨mt_blk n (ps (R - 1)) a, Finset.mem_toList.2 ((mt_mem_uS X).2 ⟨a, hU, rfl⟩),
        mt_repr_eq XR.S (by omega) hU.1⟩
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨x, hU, rfl⟩ := (mt_mem_uS X).1 (Finset.mem_toList.1 hC)
      rw [mt_repr_eq XR.S (by omega) hU.1]
      exact ⟨hU.1.1, hU⟩
  · apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro C hC C' hC' he
    obtain ⟨x, hU, rfl⟩ := (mt_mem_uS X).1 (Finset.mem_toList.1 hC)
    obtain ⟨x', hU', rfl⟩ := (mt_mem_uS X).1 (Finset.mem_toList.1 hC')
    rw [mt_repr_eq XR.S (by omega) hU.1, mt_repr_eq XR.S (by omega) hU'.1] at he
    rw [he]

lemma mt_children (X : TRunOK G r d L n m T H Cp R ps gp tl gl) (ret : ℕ → ℕ) (v : ℕ) :
    guideChildren ((mt_con G.network ((L : ℝ) / (4 * d)) n R ps gp tl gl ret).guide G.network
      ((L : ℝ) / (4 * d))) v = (Finset.range n).filter (fun u => (gp u).toNat = v) := by
  ext u
  rw [mtLC.mem_guideChildren, mt_guide_iff tl gl ret (mt_run_of X), Finset.mem_filter,
    Finset.mem_range]

lemma mt_early (X : TRunOK G r d L n m T H Cp R ps gp tl gl) (ret : ℕ → ℕ) (v : ℕ) :
    v ∈ (mt_con G.network ((L : ℝ) / (4 * d)) n R ps gp tl gl ret).earlyProbes G.network r
      ((L : ℝ) / (4 * d)) ↔
      v < n ∧ ((v ∈ newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) ∧ ps R r ≠ v) ∨
        (v ∈ gl ∧ v ≠ r)) := by
  have XR := mt_run_of X
  have hR := X.hR
  have hp := X.rep (R - 1) (by omega)
  have hp' := X.rep R le_rfl
  have hmR := XR.mR
  have hc := XR.S.hc
  have hr := mt_r_lt X
  unfold Construction.earlyProbes
  show v ∈ ((newSources G.network ((L : ℝ) / (4 * d))
      (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (R - 1))).filter fun C => r ∉ C).image
        (mt_repr n R ps) ∪ (gl.toFinset \ {r}) ↔ _
  rw [XR.S.Ps (by omega : R - 1 ≤ R), mt_newSources_eq hc hp hp' hmR, Finset.mem_union,
    Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton]
  constructor
  · rintro (⟨C, hC, rfl⟩ | ⟨hg, hrv⟩)
    · rw [Finset.mem_filter, Finset.mem_image] at hC
      obtain ⟨⟨h, hh, rfl⟩, hrC⟩ := hC
      obtain ⟨hhn, hhp, hH, -⟩ := mt_mem_newSrc.1 hh
      have hh' : IsRep n (ps R) h := ⟨hhn, (mt_heavy_self_iff hmR hhp).1 hH⟩
      rw [mt_repr_eq XR.S le_rfl hh']
      exact ⟨hhn, Or.inl ⟨hh, fun e => hrC (mt_mem_blk.2 ⟨hr, e⟩)⟩⟩
    · have := mt_greedy_mem _ gl _ X.greedy v hg
      exact ⟨Finset.mem_range.1 this, Or.inr ⟨hg, hrv⟩⟩
  · rintro ⟨hv, (⟨hh, hrv⟩ | ⟨hg, hrv⟩)⟩
    · left
      obtain ⟨hhn, hhp, hH, -⟩ := mt_mem_newSrc.1 hh
      have hh' : IsRep n (ps R) v := ⟨hhn, (mt_heavy_self_iff hmR hhp).1 hH⟩
      refine ⟨mt_blk n (ps R) v, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨v, hh, rfl⟩,
        fun h => hrv (mt_mem_blk.1 h).2⟩, mt_repr_eq XR.S le_rfl hh'⟩
    · right; exact ⟨hg, hrv⟩

end Legal

theorem mt_legal : RunLegal := by
  intro G r d L b t n m T H Cp R ps gp tl gl ret X ht hret
  dsimp only at hret ⊢
  have XR := mt_run_of X
  have hR := X.hR
  have hc := XR.S.hc
  have hr := mt_r_lt X
  have hdum : dummy G.network = n := mt_dummy hc.verts XR.hn
  have hmR := XR.mR
  have hpre := mt_preOK tl gl ret XR
  have hsub : ∀ v, subtotal (mt_con G.network ((L : ℝ) / (4 * d)) n R ps gp tl gl ret)
      ((mt_con G.network ((L : ℝ) / (4 * d)) n R ps gp tl gl ret).guide G.network
        ((L : ℝ) / (4 * d))) (fun u => if u = dummy G.network then 0 else b u) v =
      (if v = n then 0 else b v) +
        ∑ u ∈ (Finset.range n).filter (fun u => (gp u).toNat = v), ret u := by
    intro v
    unfold subtotal
    rw [mt_children X ret v, hdum]
    rfl
  refine ⟨mt_con G.network ((L : ℝ) / (4 * d)) n R ps gp tl gl ret, ⟨XR.hR1, rfl,
    fun i _ => mtLC.partition_Ps _ _ i, fun i _ => mtLC.Ps_succ _ _ i, ?_, ?_,
    fun i _ C hC => mt_repr_mem C (mtLC.part_nonempty _ _ hC), hpre.joins_nodup,
    hpre.joins_legal, hpre.joins_all, mt_tails X, mt_greedy X, hpre.fe_nodup, hpre.fe_eq,
    hpre.fe_wit, ?_⟩, ?_⟩
  · intro i hi1 hi2
    have hi2' : i < R := hi2
    have hmi : MergeMap n m T H Cp (thrOf L.num.toNat L.den d) (ps (i - 1)) (ps i) := by
      have := X.merge (i - 1) (by omega)
      rwa [Nat.sub_add_cancel hi1] at this
    show G.network.vertices.card / d <
      (newSources G.network ((L : ℝ) / (4 * d)) (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (i - 1))).card
    rw [hc.verts, Finset.card_range, XR.S.Ps (by omega : i - 1 ≤ R),
      mt_newSources_card hc (X.rep (i - 1) (by omega)) (X.rep i (by omega)) hmi]
    exact X.cont i hi1 hi2
  · show (newSources G.network ((L : ℝ) / (4 * d))
      (mtLC.Ps G.network ((L : ℝ) / (4 * d)) (R - 1))).card ≤ G.network.vertices.card / d
    rw [hc.verts, Finset.card_range, XR.S.Ps (by omega : R - 1 ≤ R),
      mt_newSources_card hc (X.rep (R - 1) (by omega)) (X.rep R le_rfl) hmR]
    exact X.stop
  · intro v hv
    rw [Finset.mem_insert, hdum, hc.verts, Finset.mem_range] at hv
    dsimp only
    rw [hsub v]
    exact hret v (by omega)
  · ext v
    unfold Construction.terminals
    rw [Finset.mem_union, mt_early X ret v]
    unfold Construction.marks
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, hsub v, hdum, hc.verts, Finset.mem_range, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro (⟨hv, hAB⟩ | ⟨⟨hv, hts⟩, hne⟩)
      · exact ⟨hv, by tauto⟩
      · have hv' : v < n := by omega
        exact ⟨hv', Or.inr (Or.inr ⟨hts, fun e => hne (Or.inl e)⟩)⟩
    · rintro ⟨hv, (hA | hB | ⟨hts, hrv⟩)⟩
      · exact Or.inl ⟨hv, Or.inl hA⟩
      · exact Or.inl ⟨hv, Or.inr hB⟩
      · exact Or.inr ⟨⟨Or.inr hv, hts⟩, by omega⟩

end ChenCapacityTerminals.Exact.HV

end


