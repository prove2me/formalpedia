-- Prove2me | Definitions.hex_ee.hex_a6.Def_SPGT_S13ELib2
-- name    : SPGT_S13ELib2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T12:10:07.591342+00:00
-- url     : https://prove2.me/theorems/eea660f9-dcdd-5773-8d37-97a5c02afd50
-- title:
--   Support library II for CRST §13 (optimal banisters, trajectories)
-- statement:
--   Second support library for §13 of Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem* (Annals of Math. 164 (2006)), used in the proofs of 13.1 and 13.2 (optimal banisters and trajectories of a strongly maximal staircase).
--
--   Let $G$ be a graph and $S=(A,C,B)$ a step-connected strip. The library collects the following facts (no new definitions are introduced; all items are proved lemmas):
--
--   1. **Strips and steps.** Every vertex of $A\cup B\cup C$ lies in the first rung of some step; every $a\in A$ heads a step; when $C=\emptyset$ every vertex of $A$ has a neighbour in $B$ and conversely; a vertex complete to $A$ or to $B$ is outside $A\cup B\cup C$.
--   2. **Extensions of strips.** Adding a banister $r$-$R$-$w$ to a strip, $(A\cup\{r\},\,C\cup R^{\circ},\,B\cup\{w\})$, is again step-connected; in the complement $\overline G$, the strips $(B\cup\{x\},\emptyset,A\cup\{y\})$ obtained from an edge $xy$ anticomplete to $A\cup B$, or from a left-star/right-star pair, are step-connected; and an antipath with the appropriate attachments is a banister of $\overline G$ for such a strip.
--   3. **Maximality.** A staircase of $G$ (resp. $\overline G$ when $C=\emptyset$) properly enlarging a maximal (resp. strongly maximal) staircase is impossible.
--   4. **Paths as lists.** Concatenation, reversal, prefixes and suffixes of induced paths; parity of holes and of antiholes with an apex ("a vertex adjacent to exactly the two ends of an induced path $L$ with $|L|\ge 3$ in a Berge graph forces $|L|$ odd"); connectivity of the vertex set of a path; a list form of Theorem 2.1 of the paper.
--   5. **Births, optimal banisters and trajectories.** Existence of a $b$-optimal banister with birth no later than a given one; the separation property of an optimal banister from a banister with an earlier birth; members of a trajectory other than the last are $A$-complete; the birth of a vertex bounds the positions of its trajectory.
--   6. **Banister adjacencies.** For a banister $a$-$R$-$b$: a vertex $x\in R$ is adjacent to $s\in A\cup B\cup C$ iff ($x=a$ and $s\in A$) or ($x=b$ and $s\in B$), and $|R|\ge 2$.
--
--   **Formalization Note** Everything lives in namespace `SPGT.S13E` and builds on the definition file `SPGT_S13ELib`; lists of vertices represent paths, and `IsInducedPath Gᶜ` represents antipaths.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, §13 (pp. 145-150), proofs of 13.1 and 13.2

import Mathlib
import Definitions.hex_0c.hex_69.Def_SPGT_S13ELib
set_option autoImplicit false
namespace SPGT.S13E
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem ip2 {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : IsInducedPath H [u, v] := by
  have hne : u ≠ v := H.ne_of_adj h
  refine isInducedPath_of_lt (by simp) (by simp [hne]) ?_
  intro i j a b hij ha hb
  have hj : j < 2 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases j <;> interval_cases i <;> simp at ha hb <;> subst ha <;> subst hb <;> simp [h]
theorem dsRung_mono {G : SimpleGraph V} {A C B A' C' B' : Set V} {p : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) (hC : C ⊆ C')
    (hA : ∀ v ∈ p, v ∈ A' ↔ v ∈ A) (hB : ∀ v ∈ p, v ∈ B' ↔ v ∈ B) :
    StrongPerfectGraph.DoubleSplit.IsRung G A' C' B' p := by
  obtain ⟨hp, a, b, ha, hb, hA0, hB0, hC0⟩ := h
  exact ⟨hp, a, b, ha, hb, fun v hv => (hA v hv).trans (hA0 v hv),
    fun v hv => (hB v hv).trans (hB0 v hv), fun v hv h1 h2 => hC (hC0 v hv h1 h2)⟩
theorem rung_mono {G : SimpleGraph V} {A C B A' C' B' : Set V} {p : List V}
    (h : IsRung G A C B p) (hA : A ⊆ A') (hC : C ⊆ C') (hB : B ⊆ B') : IsRung G A' C' B' p := by
  obtain ⟨hp, a, b, ha, hb, haA, hbB, hC0⟩ := h
  exact ⟨hp, a, b, ha, hb, hA haA, hB hbB, fun v hv h1 h2 => hC (hC0 v hv h1 h2)⟩
theorem step_mono {G : SimpleGraph V} {A C B A' C' B' : Set V} {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) (hA : A ⊆ A') (hC : C ⊆ C') (hB : B ⊆ B') :
    IsStep G A' C' B' r₁ r₂ :=
  ⟨rung_mono h.1 hA hC hB, rung_mono h.2.1 hA hC hB, h.2.2.1, h.2.2.2⟩
theorem rung_mem {G : SimpleGraph V} {A C B : Set V} {p : List V} (h : IsRung G A C B p)
    {v : V} (hv : v ∈ p) : v ∈ A ∪ B ∪ C := by
  obtain ⟨-, a, b, -, -, haA, hbB, hC⟩ := h
  by_cases h1 : v = a
  · subst h1; simp [haA]
  · by_cases h2 : v = b
    · subst h2; simp [hbB]
    · simp [hC v hv h1 h2]
theorem step2 {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ : V} (hdAB : Disjoint A B)
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B)
    (h11 : G.Adj a₁ b₁) (h22 : G.Adj a₂ b₂) (h12a : G.Adj a₁ a₂) (h12b : G.Adj b₁ b₂)
    (hn1 : ¬ G.Adj a₁ b₂) (hn2 : ¬ G.Adj b₁ a₂) :
    IsStep G A C B [a₁, b₁] [a₂, b₂] := by
  have nab : ∀ x y, x ∈ A → y ∈ B → x ≠ y := fun x y hx hy h =>
    Set.disjoint_left.mp hdAB hx (h ▸ hy)
  have e1 : a₁ ≠ a₂ := G.ne_of_adj h12a
  have e2 : b₁ ≠ b₂ := G.ne_of_adj h12b
  refine ⟨⟨ip2 h11, a₁, b₁, rfl, rfl, ha₁, hb₁, fun v hv h1 h2 => by simp_all⟩,
    ⟨ip2 h22, a₂, b₂, rfl, rfl, ha₂, hb₂, fun v hv h1 h2 => by simp_all⟩, ?_, ?_⟩
  · intro x hx hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx2
    rcases hx with hx | hx <;> rcases hx2 with hx2 | hx2 <;> rw [hx] at hx2
    · exact e1 hx2
    · exact nab _ _ ha₁ hb₂ hx2
    · exact nab _ _ ha₂ hb₁ hx2.symm
    · exact e2 hx2
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · simp [h12a]
    · refine iff_of_false hn1 (fun h => ?_)
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · simp at h; exact nab _ _ ha₂ hb₂ h
      · simp at h; exact nab _ _ ha₁ hb₁ h.symm
    · refine iff_of_false hn2 (fun h => ?_)
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · simp at h; exact nab _ _ ha₁ hb₁ h
      · simp at h; exact nab _ _ ha₂ hb₂ h.symm
    · simp [h12b]
theorem exists_nonnbr_A {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {v : V} (hv : v ∈ A ∪ B ∪ C) : ∃ a ∈ A, ¬ G.Adj v a :=
  exists_nonnbr_B (stepConnected_swap hS) (by rw [union_swap]; exact hv)
theorem rung_from {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {a : V} (ha : a ∈ A) : ∃ R, IsRung G A C B R ∧ R.head? = some a := by
  obtain ⟨R, hR, hRa⟩ := rung_to (stepConnected_swap hS) ha
  refine ⟨R.reverse, ?_, by rw [List.head?_reverse]; exact hRa⟩
  have := rung_swap hR
  exact this
theorem step_symm {G : SimpleGraph V} {A C B : Set V} {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) : IsStep G A C B r₂ r₁ := by
  obtain ⟨h1, h2, hd, hadj⟩ := h
  refine ⟨h2, h1, fun x hx hx1 => hd x hx1 hx, fun x hx y hy => ?_⟩
  rw [G.adj_comm, hadj y hy x hx]
  tauto
theorem dsRung2 {G : SimpleGraph V} {A C B : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (haB : a ∉ B) (hbA : b ∉ A) (hab : G.Adj a b) :
    StrongPerfectGraph.DoubleSplit.IsRung G A C B [a, b] := by
  have hne : a ≠ b := G.ne_of_adj hab
  refine ⟨ip2 hab, a, b, rfl, rfl, fun v hv => ?_, fun v hv => ?_, fun v hv h1 h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp [ha]
    · exact ⟨fun h => absurd h hbA, fun h => absurd h hne.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨fun h => absurd h haB, fun h => absurd h hne⟩
    · simp [hb]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
theorem dsRung_mem {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) {v : V} (hv : v ∈ p) :
    v ∈ A ∪ B ∪ C := by
  obtain ⟨-, a, b, ha, hb, hA, hB, hC⟩ := h
  by_cases h1 : v = a
  · have := (hA v hv).mpr h1; simp [this]
  · by_cases h2 : v = b
    · have := (hB v hv).mpr h2; simp [this]
    · simp [hC v hv h1 h2]
theorem extend_AB {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B) {x y : V}
    (hx : x ∉ A ∪ B ∪ C) (hy : y ∉ A ∪ B ∪ C) (hnxy : ¬ G.Adj x y) (hxy : x ≠ y)
    (hxc : ∀ s ∈ A ∪ B, G.Adj x s) (hyc : ∀ s ∈ A ∪ B, G.Adj y s) :
    IsStepConnected G (A ∪ {x}) C (B ∪ {y}) := by
  have hS0 := hS
  obtain ⟨⟨hAB, hAC, hBC, hAne, hBne, hr⟩, hst, hpA, hpB⟩ := hS
  have hxA : x ∉ A := fun h => hx (by simp [h])
  have hxB : x ∉ B := fun h => hx (by simp [h])
  have hxC : x ∉ C := fun h => hx (by simp [h])
  have hyA : y ∉ A := fun h => hy (by simp [h])
  have hyB : y ∉ B := fun h => hy (by simp [h])
  have hyC : y ∉ C := fun h => hy (by simp [h])
  have hdAB' : Disjoint (A ∪ {x}) (B ∪ {y}) := by
    rw [Set.disjoint_left]
    rintro v (hv | hv) (hv' | hv')
    · exact Set.disjoint_left.mp hAB hv hv'
    · rw [Set.mem_singleton_iff.mp hv'] at hv; exact hyA hv
    · rw [Set.mem_singleton_iff.mp hv] at hv'; exact hxB hv'
    · rw [Set.mem_singleton_iff.mp hv] at hv'; exact hxy (Set.mem_singleton_iff.mp hv')
  have mk : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → IsStep G (A ∪ {x}) C (B ∪ {y}) [x, b] [a, y] :=
    fun a ha b hb hab => step2 hdAB' (Or.inr rfl) (Or.inl hb) (Or.inl ha) (Or.inr rfl)
      (hxc b (Or.inr hb)) (hyc a (Or.inl ha)).symm (hxc a (Or.inl ha)) (hyc b (Or.inr hb)).symm
      hnxy (fun h => hab h.symm)
  have mk' : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → IsStep G (A ∪ {x}) C (B ∪ {y}) [a, y] [x, b] :=
    fun a ha b hb hab => step_symm (mk a ha b hb hab)
  have hpair : ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hn⟩ := exists_nonnbr_B hS0 (v := a) (by simp [ha])
    exact ⟨a, ha, b, hb, hn⟩
  refine ⟨⟨hdAB', ?_, ?_, ⟨x, Or.inr rfl⟩, ⟨y, Or.inr rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v (hv | hv) hvC
    · exact Set.disjoint_left.mp hAC hv hvC
    · rw [Set.mem_singleton_iff.mp hv] at hvC; exact hxC hvC
  · rw [Set.disjoint_left]
    rintro v (hv | hv) hvC
    · exact Set.disjoint_left.mp hBC hv hvC
    · rw [Set.mem_singleton_iff.mp hv] at hvC; exact hyC hvC
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      obtain ⟨b, hb⟩ := hBne
      exact ⟨[v, b], dsRung2 (Or.inr rfl) (Or.inl hb) (Set.disjoint_left.mp hdAB' (Or.inr rfl))
        (Set.disjoint_right.mp hdAB' (Or.inl hb)) (hxc b (Or.inr hb)), by simp⟩
    · by_cases hvy : v = y
      · subst hvy
        obtain ⟨a, ha⟩ := hAne
        exact ⟨[a, v], dsRung2 (Or.inl ha) (Or.inr rfl) (Set.disjoint_left.mp hdAB' (Or.inl ha))
          (Set.disjoint_right.mp hdAB' (Or.inr rfl)) (hyc a (Or.inl ha)).symm, by simp⟩
      · have hv' : v ∈ A ∪ B ∪ C := by
          rcases hv with (hv | hv) | hv
          · rcases hv with hv | hv
            · simp [hv]
            · exact absurd (Set.mem_singleton_iff.mp hv) hvx
          · rcases hv with hv | hv
            · simp [hv]
            · exact absurd (Set.mem_singleton_iff.mp hv) hvy
          · simp [hv]
        obtain ⟨p, hp, hvp⟩ := hr v hv'
        refine ⟨p, dsRung_mono hp le_rfl (fun w hw => ?_) (fun w hw => ?_), hvp⟩
        · have := dsRung_mem hp hw
          constructor
          · rintro (h | h)
            · exact h
            · rw [Set.mem_singleton_iff.mp h] at this; exact absurd this hx
          · exact fun h => Or.inl h
        · have := dsRung_mem hp hw
          constructor
          · rintro (h | h)
            · exact h
            · rw [Set.mem_singleton_iff.mp h] at this; exact absurd this hy
          · exact fun h => Or.inl h
  · intro v hv
    by_cases hvxy : v = x ∨ v = y
    · obtain ⟨a, ha, b, hb, hab⟩ := hpair
      refine ⟨[x, b], [a, y], mk a ha b hb hab, ?_⟩
      rcases hvxy with rfl | rfl <;> simp
    · push Not at hvxy
      have hv' : v ∈ A ∪ B ∪ C := by
        rcases hv with (hv | hv) | hv
        · rcases hv with hv | hv
          · simp [hv]
          · exact absurd (Set.mem_singleton_iff.mp hv) hvxy.1
        · rcases hv with hv | hv
          · simp [hv]
          · exact absurd (Set.mem_singleton_iff.mp hv) hvxy.2
        · simp [hv]
      obtain ⟨r₁, r₂, hs, hvr⟩ := hst v hv'
      exact ⟨r₁, r₂, step_mono hs Set.subset_union_left le_rfl Set.subset_union_left, hvr⟩
  · intro X Y hX hY hXY hU
    have hxU : x ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hxU with hxX | hxY
    · obtain ⟨a, ha⟩ := hY
      have haA : a ∈ A := by
        have : a ∈ A ∪ {x} := by rw [← hU]; exact Or.inr ha
        rcases this with h | h
        · exact h
        · rw [Set.mem_singleton_iff.mp h] at ha
          exact absurd ha (Set.disjoint_left.mp hXY hxX)
      obtain ⟨b, hb, hab⟩ := exists_nonnbr_B hS0 (v := a) (by simp [haA])
      exact ⟨[x, b], [a, y], mk a haA b hb hab, ⟨x, hxX, rfl⟩, ⟨a, ha, rfl⟩⟩
    · obtain ⟨a, ha⟩ := hX
      have haA : a ∈ A := by
        have : a ∈ A ∪ {x} := by rw [← hU]; exact Or.inl ha
        rcases this with h | h
        · exact h
        · rw [Set.mem_singleton_iff.mp h] at ha
          exact absurd hxY (Set.disjoint_left.mp hXY ha)
      obtain ⟨b, hb, hab⟩ := exists_nonnbr_B hS0 (v := a) (by simp [haA])
      exact ⟨[a, y], [x, b], mk' a haA b hb hab, ⟨a, ha, rfl⟩, ⟨x, hxY, rfl⟩⟩
  · intro X Y hX hY hXY hU
    have hyU : y ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hyU with hyX | hyY
    · obtain ⟨b, hb⟩ := hY
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {y} := by rw [← hU]; exact Or.inr hb
        rcases this with h | h
        · exact h
        · rw [Set.mem_singleton_iff.mp h] at hb
          exact absurd hb (Set.disjoint_left.mp hXY hyX)
      obtain ⟨a, ha, hba⟩ := exists_nonnbr_A hS0 (v := b) (by simp [hbB])
      exact ⟨[a, y], [x, b], mk' a ha b hbB (fun h => hba h.symm), ⟨y, hyX, rfl⟩, ⟨b, hb, rfl⟩⟩
    · obtain ⟨b, hb⟩ := hX
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {y} := by rw [← hU]; exact Or.inl hb
        rcases this with h | h
        · exact h
        · rw [Set.mem_singleton_iff.mp h] at hb
          exact absurd hyY (Set.disjoint_left.mp hXY hb)
      obtain ⟨a, ha, hba⟩ := exists_nonnbr_A hS0 (v := b) (by simp [hbB])
      exact ⟨[x, b], [a, y], mk a ha b hbB (fun h => hba h.symm), ⟨b, hb, rfl⟩, ⟨y, hyY, rfl⟩⟩
theorem mem_pair_cases {A : Set V} {x v : V} (hv : v ∈ A ∪ {x}) : v ∈ A ∨ v = x := by
  rcases hv with h | h
  · exact Or.inl h
  · exact Or.inr (Set.mem_singleton_iff.mp h)
theorem disjoint_pair {A B : Set V} (hAB : Disjoint A B) {x y : V} (hxB : x ∉ B) (hyA : y ∉ A)
    (hxy : x ≠ y) : Disjoint (A ∪ {x}) (B ∪ {y}) := by
  rw [Set.disjoint_left]
  rintro v (hv | hv) (hv' | hv')
  · exact Set.disjoint_left.mp hAB hv hv'
  · rw [Set.mem_singleton_iff.mp hv'] at hv; exact hyA hv
  · rw [Set.mem_singleton_iff.mp hv] at hv'; exact hxB hv'
  · rw [Set.mem_singleton_iff.mp hv] at hv'; exact hxy (Set.mem_singleton_iff.mp hv')
theorem extend_compl_adj {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB' : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hBA' : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b) {x y : V} (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A)
    (hyB : y ∉ B) (hxy : G.Adj x y) (hxc : ∀ s ∈ A ∪ B, ¬ G.Adj x s)
    (hyc : ∀ s ∈ A ∪ B, ¬ G.Adj y s) :
    IsStepConnected Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) := by
  have hne : x ≠ y := G.ne_of_adj hxy
  have hd : Disjoint (B ∪ {x}) (A ∪ {y}) := disjoint_pair hAB.symm hxA hyB hne
  have nxa : ∀ a ∈ A, x ≠ a := fun a ha h => hxA (h ▸ ha)
  have nxb : ∀ b ∈ B, x ≠ b := fun b hb h => hxB (h ▸ hb)
  have nya : ∀ a ∈ A, y ≠ a := fun a ha h => hyA (h ▸ ha)
  have nyb : ∀ b ∈ B, y ≠ b := fun b hb h => hyB (h ▸ hb)
  have cxa : ∀ a ∈ A, Gᶜ.Adj x a := fun a ha => cadj.mpr ⟨nxa a ha, hxc a (Or.inl ha)⟩
  have cxb : ∀ b ∈ B, Gᶜ.Adj x b := fun b hb => cadj.mpr ⟨nxb b hb, hxc b (Or.inr hb)⟩
  have cya : ∀ a ∈ A, Gᶜ.Adj a y := fun a ha =>
    cadj.mpr ⟨(nya a ha).symm, fun h => hyc a (Or.inl ha) h.symm⟩
  have cyb : ∀ b ∈ B, Gᶜ.Adj b y := fun b hb =>
    cadj.mpr ⟨(nyb b hb).symm, fun h => hyc b (Or.inr hb) h.symm⟩
  have mk : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → IsStep Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [x, a] [b, y] :=
    fun a ha b hb hab => step2 hd (Or.inr rfl) (Or.inl ha) (Or.inl hb) (Or.inr rfl)
      (cxa a ha) (cyb b hb) (cxb b hb) (cya a ha) (fun h => (cadj.mp h).2 hxy)
      (fun h => (cadj.mp h).2 hab)
  have mk' : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → IsStep Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [b, y] [x, a] :=
    fun a ha b hb hab => step_symm (mk a ha b hb hab)
  have rx : ∀ a ∈ A, StrongPerfectGraph.DoubleSplit.IsRung Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [x, a] :=
    fun a ha => dsRung2 (Or.inr rfl) (Or.inl ha) (Set.disjoint_left.mp hd (Or.inr rfl))
      (Set.disjoint_right.mp hd (Or.inl ha)) (cxa a ha)
  have ry : ∀ b ∈ B, StrongPerfectGraph.DoubleSplit.IsRung Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [b, y] :=
    fun b hb => dsRung2 (Or.inl hb) (Or.inr rfl) (Set.disjoint_left.mp hd (Or.inl hb))
      (Set.disjoint_right.mp hd (Or.inr rfl)) (cyb b hb)
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀, hab₀⟩ := hAB' a₀ ha₀
  refine ⟨⟨hd, Set.disjoint_empty _, Set.disjoint_empty _, ⟨x, Or.inr rfl⟩, ⟨y, Or.inr rfl⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · intro v hv
    simp only [Set.union_empty] at hv
    rcases hv with hv | hv
    · rcases mem_pair_cases hv with hv | rfl
      · exact ⟨[v, y], ry v hv, by simp⟩
      · exact ⟨[v, a₀], rx a₀ ha₀, by simp⟩
    · rcases mem_pair_cases hv with hv | rfl
      · exact ⟨[x, v], rx v hv, by simp⟩
      · exact ⟨[b₀, v], ry b₀ hb₀, by simp⟩
  · intro v hv
    simp only [Set.union_empty] at hv
    rcases hv with hv | hv
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨a, ha, hab⟩ := hBA' v hv
        exact ⟨[x, a], [v, y], mk a ha v hv hab, by simp⟩
      · exact ⟨[v, a₀], [b₀, y], mk a₀ ha₀ b₀ hb₀ hab₀, by simp⟩
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨b, hb, hab⟩ := hAB' v hv
        exact ⟨[x, v], [b, y], mk v hv b hb hab, by simp⟩
      · exact ⟨[x, a₀], [b₀, v], mk a₀ ha₀ b₀ hb₀ hab₀, by simp⟩
  · intro X Y hX hY hXY hU
    have hxU : x ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hxU with hxX | hxY
    · obtain ⟨b, hb⟩ := hY
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {x} := by rw [← hU]; exact Or.inr hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hb (Set.disjoint_left.mp hXY hxX)
      obtain ⟨a, ha, hab⟩ := hBA' b hbB
      exact ⟨[x, a], [b, y], mk a ha b hbB hab, ⟨x, hxX, rfl⟩, ⟨b, hb, rfl⟩⟩
    · obtain ⟨b, hb⟩ := hX
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {x} := by rw [← hU]; exact Or.inl hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hxY (Set.disjoint_left.mp hXY hb)
      obtain ⟨a, ha, hab⟩ := hBA' b hbB
      exact ⟨[b, y], [x, a], mk' a ha b hbB hab, ⟨b, hb, rfl⟩, ⟨x, hxY, rfl⟩⟩
  · intro X Y hX hY hXY hU
    have hyU : y ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hyU with hyX | hyY
    · obtain ⟨a, ha⟩ := hY
      have haA : a ∈ A := by
        have : a ∈ A ∪ {y} := by rw [← hU]; exact Or.inr ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd ha (Set.disjoint_left.mp hXY hyX)
      obtain ⟨b, hb, hab⟩ := hAB' a haA
      exact ⟨[b, y], [x, a], mk' a haA b hb hab, ⟨y, hyX, rfl⟩, ⟨a, ha, rfl⟩⟩
    · obtain ⟨a, ha⟩ := hX
      have haA : a ∈ A := by
        have : a ∈ A ∪ {y} := by rw [← hU]; exact Or.inl ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hyY (Set.disjoint_left.mp hXY ha)
      obtain ⟨b, hb, hab⟩ := hAB' a haA
      exact ⟨[x, a], [b, y], mk a haA b hb hab, ⟨a, ha, rfl⟩, ⟨y, hyY, rfl⟩⟩
theorem extend_compl_star {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB' : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)
    (hBA' : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj a b) {x y : V} (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A)
    (hyB : y ∉ B) (hnxy : ¬ G.Adj x y) (hne : x ≠ y) (hxAc : ∀ a ∈ A, G.Adj x a)
    (hxBn : ∀ b ∈ B, ¬ G.Adj x b) (hyBc : ∀ b ∈ B, G.Adj y b) (hyAn : ∀ a ∈ A, ¬ G.Adj y a) :
    IsStepConnected Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) := by
  have hd : Disjoint (B ∪ {x}) (A ∪ {y}) := disjoint_pair hAB.symm hxA hyB hne
  have nxb : ∀ b ∈ B, x ≠ b := fun b hb h => hxB (h ▸ hb)
  have nya : ∀ a ∈ A, y ≠ a := fun a ha h => hyA (h ▸ ha)
  have nab : ∀ a ∈ A, ∀ b ∈ B, b ≠ a := fun a ha b hb h => Set.disjoint_left.mp hAB ha (h ▸ hb)
  have cxy : Gᶜ.Adj x y := cadj.mpr ⟨hne, hnxy⟩
  have cxb : ∀ b ∈ B, Gᶜ.Adj x b := fun b hb => cadj.mpr ⟨nxb b hb, hxBn b hb⟩
  have cya : ∀ a ∈ A, Gᶜ.Adj y a := fun a ha => cadj.mpr ⟨nya a ha, hyAn a ha⟩
  have mk : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → IsStep Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [x, y] [b, a] :=
    fun a ha b hb hab => step2 hd (Or.inr rfl) (Or.inr rfl) (Or.inl hb) (Or.inl ha)
      cxy (cadj.mpr ⟨nab a ha b hb, fun h => hab h.symm⟩) (cxb b hb) (cya a ha)
      (fun h => (cadj.mp h).2 (hxAc a ha)) (fun h => (cadj.mp h).2 (hyBc b hb))
  have mk' : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → IsStep Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [b, a] [x, y] :=
    fun a ha b hb hab => step_symm (mk a ha b hb hab)
  have rxy : StrongPerfectGraph.DoubleSplit.IsRung Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [x, y] :=
    dsRung2 (Or.inr rfl) (Or.inr rfl) (Set.disjoint_left.mp hd (Or.inr rfl))
      (Set.disjoint_right.mp hd (Or.inr rfl)) cxy
  have rba : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b →
      StrongPerfectGraph.DoubleSplit.IsRung Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) [b, a] :=
    fun a ha b hb hab => dsRung2 (Or.inl hb) (Or.inl ha) (Set.disjoint_left.mp hd (Or.inl hb))
      (Set.disjoint_right.mp hd (Or.inl ha)) (cadj.mpr ⟨nab a ha b hb, fun h => hab h.symm⟩)
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀, hab₀⟩ := hAB' a₀ ha₀
  refine ⟨⟨hd, Set.disjoint_empty _, Set.disjoint_empty _, ⟨x, Or.inr rfl⟩, ⟨y, Or.inr rfl⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · intro v hv
    simp only [Set.union_empty] at hv
    rcases hv with hv | hv
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨a, ha, hab⟩ := hBA' v hv
        exact ⟨[v, a], rba a ha v hv hab, by simp⟩
      · exact ⟨[v, y], rxy, by simp⟩
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨b, hb, hab⟩ := hAB' v hv
        exact ⟨[b, v], rba v hv b hb hab, by simp⟩
      · exact ⟨[x, v], rxy, by simp⟩
  · intro v hv
    simp only [Set.union_empty] at hv
    rcases hv with hv | hv
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨a, ha, hab⟩ := hBA' v hv
        exact ⟨[x, y], [v, a], mk a ha v hv hab, by simp⟩
      · exact ⟨[v, y], [b₀, a₀], mk a₀ ha₀ b₀ hb₀ hab₀, by simp⟩
    · rcases mem_pair_cases hv with hv | rfl
      · obtain ⟨b, hb, hab⟩ := hAB' v hv
        exact ⟨[x, y], [b, v], mk v hv b hb hab, by simp⟩
      · exact ⟨[x, v], [b₀, a₀], mk a₀ ha₀ b₀ hb₀ hab₀, by simp⟩
  · intro X Y hX hY hXY hU
    have hxU : x ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hxU with hxX | hxY
    · obtain ⟨b, hb⟩ := hY
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {x} := by rw [← hU]; exact Or.inr hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hb (Set.disjoint_left.mp hXY hxX)
      obtain ⟨a, ha, hab⟩ := hBA' b hbB
      exact ⟨[x, y], [b, a], mk a ha b hbB hab, ⟨x, hxX, rfl⟩, ⟨b, hb, rfl⟩⟩
    · obtain ⟨b, hb⟩ := hX
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {x} := by rw [← hU]; exact Or.inl hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hxY (Set.disjoint_left.mp hXY hb)
      obtain ⟨a, ha, hab⟩ := hBA' b hbB
      exact ⟨[b, a], [x, y], mk' a ha b hbB hab, ⟨b, hb, rfl⟩, ⟨x, hxY, rfl⟩⟩
  · intro X Y hX hY hXY hU
    have hyU : y ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hyU with hyX | hyY
    · obtain ⟨a, ha⟩ := hY
      have haA : a ∈ A := by
        have : a ∈ A ∪ {y} := by rw [← hU]; exact Or.inr ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd ha (Set.disjoint_left.mp hXY hyX)
      obtain ⟨b, hb, hab⟩ := hAB' a haA
      exact ⟨[x, y], [b, a], mk a haA b hb hab, ⟨y, hyX, rfl⟩, ⟨a, ha, rfl⟩⟩
    · obtain ⟨a, ha⟩ := hX
      have haA : a ∈ A := by
        have : a ∈ A ∪ {y} := by rw [← hU]; exact Or.inl ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hyY (Set.disjoint_left.mp hXY ha)
      obtain ⟨b, hb, hab⟩ := hAB' a haA
      exact ⟨[b, a], [x, y], mk' a haA b hb hab, ⟨a, ha, rfl⟩, ⟨y, hyY, rfl⟩⟩
theorem rung_head_last {G : SimpleGraph V} {A C B : Set V} (hdAB : Disjoint A B)
    (hdAC : Disjoint A C) (hdBC : Disjoint B C) {p : List V} (h : IsRung G A C B p) {a b : V}
    (ha : p.head? = some a) (hb : p.getLast? = some b) :
    (∀ v ∈ p, v ∈ A ↔ v = a) ∧ (∀ v ∈ p, v ∈ B ↔ v = b) := by
  obtain ⟨-, a', b', ha', hb', haA, hbB, hC⟩ := h
  rw [ha] at ha'; cases ha'
  rw [hb] at hb'; cases hb'
  constructor
  · intro v hv
    constructor
    · intro hvA
      by_contra hne
      by_cases hvb : v = b
      · subst hvb; exact Set.disjoint_left.mp hdAB hvA hbB
      · exact Set.disjoint_left.mp hdAC hvA (hC v hv hne hvb)
    · rintro rfl; exact haA
  · intro v hv
    constructor
    · intro hvB
      by_contra hne
      by_cases hva : v = a
      · subst hva; exact Set.disjoint_left.mp hdAB haA hvB
      · exact Set.disjoint_left.mp hdBC hvB (hC v hv hva hne)
    · rintro rfl; exact hbB
theorem extend_banister {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {R : List V} (hR : IsBanister G A C B R) {r w : V} (hr : R.head? = some r)
    (hw : R.getLast? = some w) :
    IsStepConnected G (A ∪ {r}) (C ∪ {v | v ∈ R ∧ v ≠ r ∧ v ≠ w}) (B ∪ {w}) := by
  have hS0 := hS
  obtain ⟨⟨hAB, hAC, hBC, hAne, hBne, hrr⟩, hst, hpA, hpB⟩ := hS
  obtain ⟨hL, hRs, hint⟩ := banister_ends hR hr hw
  have hout : ∀ v ∈ R, v ∉ A ∪ B ∪ C := hR.2.1
  have hrw : r ≠ w := by
    intro h
    obtain ⟨b, hb⟩ := hBne
    exact hL.2.2 b (Or.inl hb) (h ▸ hRs.2.1 b hb)
  have hrR : r ∈ R := List.mem_of_mem_head? hr
  have hwR : w ∈ R := List.mem_of_getLast? hw
  set I : Set V := {v | v ∈ R ∧ v ≠ r ∧ v ≠ w} with hI
  have nA : ∀ v ∈ R, v ∉ A := fun v hv h => hout v hv (by simp [h])
  have nB : ∀ v ∈ R, v ∉ B := fun v hv h => hout v hv (by simp [h])
  have nC : ∀ v ∈ R, v ∉ C := fun v hv h => hout v hv (by simp [h])
  have hRrung : IsRung G (A ∪ {r}) (C ∪ I) (B ∪ {w}) R :=
    ⟨hR.1, r, w, hr, hw, Or.inr rfl, Or.inr rfl, fun v hv h1 h2 => Or.inr ⟨hv, h1, h2⟩⟩
  have stepRR1 : ∀ R₁, IsRung G A C B R₁ → IsStep G (A ∪ {r}) (C ∪ I) (B ∪ {w}) R R₁ := by
    intro R₁ hR₁
    obtain ⟨a₁, ha₁⟩ : ∃ a₁, R₁.head? = some a₁ := by
      obtain ⟨-, a, b, ha, -⟩ := hR₁; exact ⟨a, ha⟩
    obtain ⟨b₁, hb₁⟩ : ∃ b₁, R₁.getLast? = some b₁ := by
      obtain ⟨-, a, b, -, hb, -⟩ := hR₁; exact ⟨b, hb⟩
    obtain ⟨hAiff, hBiff⟩ := rung_head_last hAB hAC hBC hR₁ ha₁ hb₁
    refine ⟨hRrung, rung_mono hR₁ Set.subset_union_left Set.subset_union_left
      Set.subset_union_left, fun v hv hv1 => hout v hv (rung_mem hR₁ hv1), fun u hu v hv => ?_⟩
    have hvS := rung_mem hR₁ hv
    by_cases hur : u = r
    · subst hur
      have : G.Adj u v ↔ v ∈ A := by
        constructor
        · intro hadj
          by_contra hvA
          have : v ∈ B ∪ C := by
            rcases hvS with (h | h) | h
            · exact absurd h hvA
            · exact Or.inl h
            · exact Or.inr h
          exact hL.2.2 v this hadj
        · exact hL.2.1 v
      rw [this, hAiff v hv]
      constructor
      · rintro rfl; exact Or.inl ⟨hr, ha₁⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · rw [ha₁] at h; exact (Option.some.inj h).symm
        · rw [hw] at h; exact absurd (Option.some.inj h).symm hrw
    · by_cases huw : u = w
      · subst huw
        have : G.Adj u v ↔ v ∈ B := by
          constructor
          · intro hadj
            by_contra hvB
            have : v ∈ A ∪ C := by
              rcases hvS with (h | h) | h
              · exact Or.inl h
              · exact absurd h hvB
              · exact Or.inr h
            exact hRs.2.2 v this hadj
          · exact hRs.2.1 v
        rw [this, hBiff v hv]
        constructor
        · rintro rfl; exact Or.inr ⟨hw, hb₁⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · rw [hr] at h; exact absurd (Option.some.inj h).symm hur
          · rw [hb₁] at h; exact (Option.some.inj h).symm
      · refine iff_of_false (hint u hu hur huw v hvS) ?_
        rintro (⟨h, -⟩ | ⟨h, -⟩)
        · rw [hr] at h; exact hur (Option.some.inj h).symm
        · rw [hw] at h; exact huw (Option.some.inj h).symm
  have hdAB' : Disjoint (A ∪ {r}) (B ∪ {w}) := disjoint_pair hAB (nB r hrR) (nA w hwR) hrw
  have memV : ∀ v, v ∈ (A ∪ {r}) ∪ (B ∪ {w}) ∪ (C ∪ I) → v ∈ R ∨ v ∈ A ∪ B ∪ C := by
    intro v hv
    rcases hv with (hv | hv) | hv
    · rcases mem_pair_cases hv with h | h
      · right; simp [h]
      · left; rw [h]; exact hrR
    · rcases mem_pair_cases hv with h | h
      · right; simp [h]
      · left; rw [h]; exact hwR
    · rcases hv with h | h
      · right; simp [h]
      · left; exact h.1
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨R₀, hR₀, -⟩ := rung_to hS0 hb₀
  refine ⟨⟨hdAB', ?_, ?_, ⟨r, Or.inr rfl⟩, ⟨w, Or.inr rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v hv (h | h)
    · rcases mem_pair_cases hv with h' | h'
      · exact Set.disjoint_left.mp hAC h' h
      · subst h'; exact nC _ hrR h
    · rcases mem_pair_cases hv with h' | h'
      · exact nA v h.1 h'
      · exact h.2.1 h'
  · rw [Set.disjoint_left]
    rintro v hv (h | h)
    · rcases mem_pair_cases hv with h' | h'
      · exact Set.disjoint_left.mp hBC h' h
      · subst h'; exact nC _ hwR h
    · rcases mem_pair_cases hv with h' | h'
      · exact nB v h.1 h'
      · exact h.2.2 h'
  · intro v hv
    rcases memV v hv with hvR | hvS
    · refine ⟨R, ⟨hR.1, r, w, hr, hw, fun u hu => ?_, fun u hu => ?_, fun u hu h1 h2 =>
        Or.inr ⟨hu, h1, h2⟩⟩, hvR⟩
      · constructor
        · intro h; rcases mem_pair_cases h with h | h
          · exact absurd h (nA u hu)
          · exact h
        · rintro rfl; exact Or.inr rfl
      · constructor
        · intro h; rcases mem_pair_cases h with h | h
          · exact absurd h (nB u hu)
          · exact h
        · rintro rfl; exact Or.inr rfl
    · obtain ⟨p, hp, hvp⟩ := hrr v hvS
      refine ⟨p, dsRung_mono hp Set.subset_union_left (fun u hu => ?_) (fun u hu => ?_), hvp⟩
      · have := dsRung_mem hp hu
        constructor
        · intro h; rcases mem_pair_cases h with h | h
          · exact h
          · subst h; exact absurd this (hout _ hrR)
        · exact fun h => Or.inl h
      · have := dsRung_mem hp hu
        constructor
        · intro h; rcases mem_pair_cases h with h | h
          · exact h
          · subst h; exact absurd this (hout _ hwR)
        · exact fun h => Or.inl h
  · intro v hv
    rcases memV v hv with hvR | hvS
    · exact ⟨R, R₀, stepRR1 R₀ hR₀, Or.inl hvR⟩
    · obtain ⟨r₁, r₂, hs, hvr⟩ := hst v hvS
      exact ⟨r₁, r₂, step_mono hs Set.subset_union_left Set.subset_union_left
        Set.subset_union_left, hvr⟩
  · intro X Y hX hY hXY hU
    have hrU : r ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hrU with hrX | hrY
    · obtain ⟨a, ha⟩ := hY
      have haA : a ∈ A := by
        have : a ∈ A ∪ {r} := by rw [← hU]; exact Or.inr ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd ha (Set.disjoint_left.mp hXY hrX)
      obtain ⟨R₁, hR₁, hR₁a⟩ := rung_from hS0 haA
      exact ⟨R, R₁, stepRR1 R₁ hR₁, ⟨r, hrX, hr⟩, ⟨a, ha, hR₁a⟩⟩
    · obtain ⟨a, ha⟩ := hX
      have haA : a ∈ A := by
        have : a ∈ A ∪ {r} := by rw [← hU]; exact Or.inl ha
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hrY (Set.disjoint_left.mp hXY ha)
      obtain ⟨R₁, hR₁, hR₁a⟩ := rung_from hS0 haA
      exact ⟨R₁, R, step_symm (stepRR1 R₁ hR₁), ⟨a, ha, hR₁a⟩, ⟨r, hrY, hr⟩⟩
  · intro X Y hX hY hXY hU
    have hwU : w ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    rcases hwU with hwX | hwY
    · obtain ⟨b, hb⟩ := hY
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {w} := by rw [← hU]; exact Or.inr hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hb (Set.disjoint_left.mp hXY hwX)
      obtain ⟨R₁, hR₁, hR₁b⟩ := rung_to hS0 hbB
      exact ⟨R, R₁, stepRR1 R₁ hR₁, ⟨w, hwX, hw⟩, ⟨b, hb, hR₁b⟩⟩
    · obtain ⟨b, hb⟩ := hX
      have hbB : b ∈ B := by
        have : b ∈ B ∪ {w} := by rw [← hU]; exact Or.inl hb
        rcases mem_pair_cases this with h | h
        · exact h
        · subst h; exact absurd hwY (Set.disjoint_left.mp hXY hb)
      obtain ⟨R₁, hR₁, hR₁b⟩ := rung_to hS0 hbB
      exact ⟨R₁, R, step_symm (stepRR1 R₁ hR₁), ⟨b, hb, hR₁b⟩, ⟨w, hwY, hw⟩⟩
theorem lp_single (H : SimpleGraph V) (w : V) : IsInducedPath H [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem lhead_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem llast_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem lp_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), llast_iff hnd hi, lhead_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem lp_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := isInducedPath_reverse hp
theorem lp_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem lp_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := lp_append (lp_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem lp_snoc {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  lp_append h (lp_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even2 {G : SimpleGraph V} (hB : SPGT.RR.NoOdd G) {p q : List V}
    (hp : IsInducedPath G p) (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), llast_iff hp.2.1, lhead_iff hq.2.1,
        lhead_iff hp.2.1, llast_iff hq.2.1]
      omega) (by omega)
  have := hh.even hB
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem apex_odd {H : SimpleGraph V} (hB : SPGT.RR.NoOdd H) {L : List V}
    (hL : IsInducedPath H L) (h3 : 3 ≤ L.length) {z : V} (hz : z ∉ L)
    (hzc : ∀ x ∈ L, H.Adj x z ↔ (L.getLast? = some x ∨ L.head? = some x)) : Odd L.length := by
  have := hole_even2 hB hL (lp_single H z) (by intro x hx h; simp at h; subst h; exact hz hx)
    (by intro x hx y hy; simp at hy; subst hy; simp [hzc x hx]) (by simp; omega)
  simp at this
  rcases Nat.even_or_odd L.length with h | h
  · exact absurd this (by simpa [Nat.even_add_one] using h)
  · exact h
theorem noOdd_compl_compl {G : SimpleGraph V} (hG : IsBerge G) : SPGT.RR.NoOdd Gᶜ := hG.2
theorem berge_compl {G : SimpleGraph V} (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
theorem mono_path {H : SimpleGraph V} {L Q : List V} (hL : IsInducedPath H L)
    (hQ : IsInducedPath H Q) (h0 : Q.head? = L.head?) :
    ∀ (i : ℕ) (x : V), Q[i]? = some x → (∀ j ≤ i, ∀ (y : V), Q[j]? = some y → y ∈ L) → L[i]? = some x := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx hall
    rcases i with _ | i
    · rw [← List.head?_eq_getElem?, ← h0, List.head?_eq_getElem?]; exact hx
    · have hxL := hall (i + 1) le_rfl x hx
      obtain ⟨k, hk, hLk⟩ := mem_getElem? hxL
      have hQi : ∃ y, Q[i]? = some y := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        exact ⟨Q[i], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy⟩ := hQi
      have hLi := ih i (by omega) y hy (fun j hj z hz => hall j (by omega) z hz)
      have hadj : H.Adj y x := (isInducedPath_adj_iff hQ hy hx).mpr (Or.inl rfl)
      rw [isInducedPath_adj_iff hL hLi hLk] at hadj
      rcases hadj with h | h
      · rw [h]; exact hLk
      · 
        rcases i with _ | i
        · omega
        have hQ' : ∃ z, Q[i]? = some z := by
          have := (List.getElem?_eq_some_iff.mp hy).1
          exact ⟨Q[i], List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨z, hz⟩ := hQ'
        have hLz := ih i (by omega) z hz (fun j hj w hw => hall j (by omega) w hw)
        have : k = i := by omega
        subst this
        rw [hLk] at hLz
        cases hLz
        have := nodup_idx hQ.2.1 hz hx
        omega
theorem lp_induce_connected {H : SimpleGraph V} {L : List V} (hL : IsInducedPath H L) :
    (H.induce {v | v ∈ L}).Connected := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL.1
  have key : ∀ i (hi : i < L.length), (H.induce {v | v ∈ L}).Reachable
      ⟨L[0], List.getElem_mem _⟩ ⟨L[i], List.getElem_mem _⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
      have := hL.2.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩
      simp only [List.get_eq_getElem] at this
      exact this.mpr (by simp)
  haveI : Nonempty {v | v ∈ L} := ⟨⟨L[0], List.getElem_mem _⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact (key i hi).symm.trans (key j hj)
theorem lp_finset_connected {H : SimpleGraph V} [DecidableEq V] {L : List V}
    (hL : IsInducedPath H L) : (H.induce ((L.toFinset : Finset V) : Set V)).Connected := by
  rw [List.coe_toFinset]
  exact lp_induce_connected hL
theorem cor21_lists {G : SimpleGraph V} (hG : IsBerge G) {X : Finset V}
    (hX : (Gᶜ.induce (X : Set V)).Connected) {P : List V} (hP : IsInducedPath G P)
    (hlen : Even P.length) (hdisj : ∀ v ∈ P, v ∉ X) {v0 vk : V} (h0 : P.head? = some v0)
    (hk : P.getLast? = some vk) (hv0 : ∀ x ∈ X, G.Adj v0 x) (hvk : ∀ x ∈ X, G.Adj vk x)
    (hno : ∀ (i : ℕ) (u w : V), P[i]? = some u → P[i + 1]? = some w → (∀ x ∈ X, G.Adj u x) →
      (∀ x ∈ X, G.Adj w x) → False)
    {v : V} (hvX : v ∉ X) (hv : ∀ x ∈ X, G.Adj v x) :
    ∃ (i : ℕ) (u : V), 0 < i ∧ i + 1 < P.length ∧ P[i]? = some u ∧ G.Adj v u := by
  have hne := hP.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hlevn := Nat.even_iff.mp hlen
  have hkodd : Odd (P.length - 1) := Nat.odd_iff.mpr (by omega)
  have hIP := SPGT.RR.IP_of_isInducedPath hP v0
  have hpX : ∀ t, t ≤ P.length - 1 → P.getD t v0 ∉ X := fun t ht => by
    rw [SPGT.RR.getD_eq_getElem' v0 (by omega)]; exact hdisj _ (List.getElem_mem _)
  have hp0 : P.getD 0 v0 = v0 := SPGT.RR.getD_of_getElem? (by rwa [← List.head?_eq_getElem?])
  have hpk : P.getD (P.length - 1) v0 = vk :=
    SPGT.RR.getD_of_getElem? (by rw [← List.getLast?_eq_getElem?]; exact hk)
  have hv0P : v0 ∈ P := List.mem_of_mem_head? h0
  have hvkP : vk ∈ P := List.mem_of_getLast? hk
  obtain ⟨t, ht0, htk, hadj⟩ := SPGT.RR.corollary_2_1 hG (SPGT.RR.AC_of_connected hX) hIP hkodd hpX
    ⟨by rw [hp0]; exact hdisj v0 hv0P, by rw [hp0]; exact hv0⟩
    ⟨by rw [hpk]; exact hdisj vk hvkP, by rw [hpk]; exact hvk⟩
    (by
      rintro ⟨i, hik, c1, c2⟩
      exact hno i _ _ (SPGT.RR.getElem?_getD_of_lt v0 (by omega))
        (SPGT.RR.getElem?_getD_of_lt v0 (by omega)) c1.2 c2.2)
    (v := v) ⟨hvX, hv⟩
  exact ⟨t, P.getD t v0, ht0, by omega, SPGT.RR.getElem?_getD_of_lt v0 (by omega), hadj⟩
theorem sg_list [Fintype V] {G : SimpleGraph V} {S : Set V} {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (hr : (SG G S).Reachable u w) :
    ∃ L, IsInducedPath G L ∧ L.head? = some u ∧ L.getLast? = some w ∧ ∀ v ∈ L, v ∈ S := by
  classical
  unfold SG at hr
  obtain ⟨ℓ, q, hq, hq0, hqℓ, hqS⟩ :=
    SPGT.RR.exists_induced_path G _ (by simpa using hu) (by simpa using hw) hr
  refine ⟨(List.range (ℓ + 1)).map q, SPGT.RR.isInducedPath_of_IP hq, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?]; simp [hq0]
  · rw [List.getLast?_eq_getElem?]; simp [hqℓ]
  · intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    have := hqS t (by omega)
    simpa using this
theorem path_reach_any [Fintype V] {G : SimpleGraph V} {L : List V} (hL : IsInducedPath G L)
    {S : Set V} (hS : ∀ v ∈ L, v ∈ S) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    (SG G S).Reachable x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have h1 := path_reach hL i hi (fun k hk => hS _ (List.getElem_mem _))
  have h2 := path_reach hL j hj (fun k hk => hS _ (List.getElem_mem _))
  exact h1.symm.trans h2
theorem step_through {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B) {v : V}
    (hv : v ∈ A ∪ B ∪ C) : ∃ R₁ R₂, IsStep G A C B R₁ R₂ ∧ v ∈ R₁ := by
  obtain ⟨r1, r2, hs, hvr⟩ := hS.2.1 v hv
  rcases hvr with h | h
  · exact ⟨r1, r2, hs, h⟩
  · exact ⟨r2, r1, step_symm hs, h⟩
theorem step_ends {G : SimpleGraph V} {A C B : Set V} {R₁ R₂ : List V}
    (h : IsStep G A C B R₁ R₂) : ∃ a₁ b₁ a₂ b₂, R₁.head? = some a₁ ∧ R₁.getLast? = some b₁ ∧
      R₂.head? = some a₂ ∧ R₂.getLast? = some b₂ ∧ a₁ ∈ A ∧ b₁ ∈ B ∧ a₂ ∈ A ∧ b₂ ∈ B := by
  obtain ⟨⟨-, a1, b1, ha1, hb1, ha1A, hb1B, -⟩, ⟨-, a2, b2, ha2, hb2, ha2A, hb2B, -⟩, -⟩ := h
  exact ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, ha1A, hb1B, ha2A, hb2B⟩
theorem step_at_A {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B) {a : V}
    (ha : a ∈ A) : ∃ R₁ R₂, IsStep G A C B R₁ R₂ ∧ R₁.head? = some a := by
  obtain ⟨R₁, R₂, hs, hv⟩ := step_through hS (v := a) (by simp [ha])
  obtain ⟨a1, b1, -, -, h1, h2, -, -, -, -, -, -⟩ := step_ends hs
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  have := (rung_head_last hAB hAC hBC hs.1 h1 h2).1 a hv
  rw [this.mp ha] at *
  exact ⟨R₁, R₂, hs, h1⟩
theorem step_split {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    (P : V → Prop) (h1 : ∃ a ∈ A, P a) (h2 : ∃ a ∈ A, ¬ P a) :
    ∃ R₁ R₂ a₁ a₂, IsStep G A C B R₁ R₂ ∧ R₁.head? = some a₁ ∧ R₂.head? = some a₂ ∧
      P a₁ ∧ ¬ P a₂ := by
  obtain ⟨-, -, hpA, -⟩ := hS
  obtain ⟨a, ha, hPa⟩ := h1
  obtain ⟨a', ha', hPa'⟩ := h2
  obtain ⟨r1, r2, hs, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ :=
    hpA {v | v ∈ A ∧ P v} {v | v ∈ A ∧ ¬ P v} ⟨a, ha, hPa⟩ ⟨a', ha', hPa'⟩
      (Set.disjoint_left.mpr fun v h1 h2 => h2.2 h1.2)
      (by ext v; by_cases h : P v <;> simp [h])
  exact ⟨r1, r2, x, y, hs, hx1, hy2, hx.2, hy.2⟩
theorem Bcomplete_notin {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {v : V} (hv : ∀ b ∈ B, G.Adj v b) : v ∉ A ∪ B ∪ C := by
  intro hvS
  obtain ⟨hAB, hAC, hBC, -⟩ := hS.1
  by_cases hvB : v ∈ B
  · exact G.loopless.irrefl v (hv v hvB)
  obtain ⟨R₁, R₂, hs, hvR⟩ := step_through hS hvS
  obtain ⟨a1, b1, a2, b2, h1, h2, h3, h4, ha1, hb1, ha2, hb2⟩ := step_ends hs
  rcases (hs.2.2.2 v hvR b2 (List.mem_of_getLast? h4)).mp (hv b2 hb2) with ⟨-, h⟩ | ⟨h, -⟩
  · rw [h3] at h; cases h; exact Set.disjoint_left.mp hAB ha2 hb2
  · rw [h2] at h; cases h; exact hvB hb1
theorem Acomplete_notin {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    {v : V} (hv : ∀ a ∈ A, G.Adj v a) : v ∉ A ∪ B ∪ C := by
  have := Bcomplete_notin (stepConnected_swap hS) hv
  rwa [union_swap] at this
theorem C_empty_adj {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    (hC : C = ∅) {a : V} (ha : a ∈ A) : ∃ b ∈ B, G.Adj a b := by
  obtain ⟨R, hR, hRa⟩ := rung_from hS ha
  have h2 := rung_len hS hR
  obtain ⟨hRi, a', b', ha', hb', ha'A, hb'B, hCm⟩ := hR
  rw [hRa] at ha'; cases ha'
  have h0 : R[0]? = some a := by rw [← List.head?_eq_getElem?]; exact hRa
  have h1 : R[1]? = some (R[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hne : R[1]'(by omega) ≠ a := by
    intro h; rw [h] at h1; have := nodup_idx hRi.2.1 h0 h1; omega
  by_cases hb : R[1]'(by omega) = b'
  · refine ⟨b', hb'B, ?_⟩
    rw [← hb, isInducedPath_adj_iff hRi h0 h1]; omega
  · have := hCm _ (List.getElem_mem _) hne hb
    rw [hC] at this; exact absurd this (Set.notMem_empty _)
theorem C_empty_adj' {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B)
    (hC : C = ∅) {b : V} (hb : b ∈ B) : ∃ a ∈ A, G.Adj a b := by
  obtain ⟨a, ha, h⟩ := C_empty_adj (stepConnected_swap hS) hC hb
  exact ⟨a, ha, h.symm⟩
theorem max_contra {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (hK : IsMaximalStaircase G A C B r) {A' C' B' : Set V} {r' : List V}
    (h : IsStaircase G A' C' B' r') (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') {x : V}
    (hx : x ∈ A' ∪ B' ∪ C') (hxn : x ∉ A ∪ B ∪ C) : False := by
  refine hK.2 ⟨A', C', B', r', h, hA, hB, hC, ?_⟩
  rw [Set.ssubset_def]
  refine ⟨Set.union_subset_union (Set.union_subset_union hA hB) hC, fun hs => hxn (hs hx)⟩
theorem compl_contra {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (hK : IsStronglyMaximalStaircase G A C B r) (hC : C = ∅) {A' C' B' : Set V} {r' : List V}
    (h : IsStaircase Gᶜ A' C' B' r') (hsub : A ∪ B ⊆ A' ∪ B' ∪ C') {x : V}
    (hx : x ∈ A' ∪ B' ∪ C') (hxn : x ∉ A ∪ B ∪ C) : False := by
  rcases hK.2 with hne | hno
  · rw [hC] at hne; exact Set.not_nonempty_empty hne
  · refine hno ⟨A', C', B', r', h, ?_⟩
    rw [Set.ssubset_def]
    refine ⟨?_, fun hs => hxn (hs hx)⟩
    rw [hC, Set.union_empty]; exact hsub
theorem compl_banister {G : SimpleGraph V} {A B : Set V} {x y : V} {L : List V}
    (hL : IsInducedPath Gᶜ L) (hout : ∀ v ∈ L, v ∉ A ∧ v ∉ B ∧ v ≠ x ∧ v ≠ y) {s t : V}
    (hs : L.head? = some s) (ht : L.getLast? = some t)
    (hsA : ∀ a ∈ A, G.Adj s a) (hsy : G.Adj s y) (hsB : ∀ b ∈ B, ¬ G.Adj s b) (hsx : ¬ G.Adj s x)
    (htB : ∀ b ∈ B, G.Adj t b) (htx : G.Adj t x) (htA : ∀ a ∈ A, ¬ G.Adj t a) (hty : ¬ G.Adj t y)
    (hint : ∀ v ∈ L, v ≠ s → v ≠ t →
      (∀ a ∈ A, G.Adj v a) ∧ (∀ b ∈ B, G.Adj v b) ∧ G.Adj v x ∧ G.Adj v y) :
    IsBanister Gᶜ (B ∪ {x}) ∅ (A ∪ {y}) L := by
  have hsL := hout s (List.mem_of_mem_head? hs)
  have htL := hout t (List.mem_of_getLast? ht)
  refine ⟨hL, fun v hv => ?_, s, t, hs, ht, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hout v hv
    simp [h1, h2, h3, h4]
  · obtain ⟨h1, h2, h3, h4⟩ := hsL; simp [h1, h2, h3, h4]
  · intro z hz
    rcases mem_pair_cases hz with hz | rfl
    · exact cadj.mpr ⟨fun h => hsL.2.1 (h ▸ hz), hsB z hz⟩
    · exact cadj.mpr ⟨hsL.2.2.1, hsx⟩
  · intro z hz hadj
    rw [cadj] at hadj
    rcases hz with hz | hz
    · rcases mem_pair_cases hz with hz | rfl
      · exact hadj.2 (hsA z hz)
      · exact hadj.2 hsy
    · exact hz
  · obtain ⟨h1, h2, h3, h4⟩ := htL; simp [h1, h2, h3, h4]
  · intro z hz
    rcases mem_pair_cases hz with hz | rfl
    · exact cadj.mpr ⟨fun h => htL.1 (h ▸ hz), htA z hz⟩
    · exact cadj.mpr ⟨htL.2.2.2, hty⟩
  · intro z hz hadj
    rw [cadj] at hadj
    rcases hz with hz | hz
    · rcases mem_pair_cases hz with hz | rfl
      · exact hadj.2 (htB z hz)
      · exact hadj.2 htx
    · exact hz
  · intro v hv hvs hvt z hz hadj
    rw [cadj] at hadj
    obtain ⟨h1, h2, h3, h4⟩ := hint v hv hvs hvt
    rcases hz with (hz | hz) | hz
    · rcases mem_pair_cases hz with hz | rfl
      · exact hadj.2 (h2 z hz)
      · exact hadj.2 h3
    · rcases mem_pair_cases hz with hz | rfl
      · exact hadj.2 (h1 z hz)
      · exact hadj.2 h4
    · exact hz
theorem earliest_le {G : SimpleGraph V} {xs : List V} {bound : ℕ} {v : V} {h : ℕ}
    (he : SPGT.IsEarliestNonnbr G xs bound v h) {h'' : ℕ} {y : V} (hy : xs[h'']? = some y)
    (hn : ¬ G.Adj v y) : h ≤ h'' := by
  by_contra hlt
  exact hn (he.2.2 h'' (by omega) y hy)
theorem earliest_lt_length {G : SimpleGraph V} {xs : List V} {v : V} {h : ℕ}
    (he : SPGT.IsEarliestNonnbr G xs xs.length v h) : h < xs.length := he.1
theorem exists_optimal {G : SimpleGraph V} {A C B : Set V} {xs : List V} {b : V} {R : List V}
    {a : V} (hR : IsBanister G A C B R) (ha : R.head? = some a) (hb : R.getLast? = some b)
    {h₀ : ℕ} {y : V} (hy : xs[h₀]? = some y) (hn : ¬ G.Adj a y) :
    ∃ R' a' h', SPGT.IsOptimalBanister G A C B xs b R' ∧ R'.head? = some a' ∧
      SPGT.IsEarliestNonnbr G xs xs.length a' h' ∧ h' ≤ h₀ := by
  classical
  have hlt : h₀ < xs.length := (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨n0, hn0⟩ := earliest_exists (G := G) (xs := xs) (bound := xs.length) (v := a)
    ⟨h₀, y, hlt, hy, hn⟩
  have hP : ∃ n, ∃ R' a', IsBanister G A C B R' ∧ R'.head? = some a' ∧ R'.getLast? = some b ∧
      SPGT.IsEarliestNonnbr G xs xs.length a' n := ⟨n0, R, a, hR, ha, hb, hn0⟩
  obtain ⟨R', a', hR', ha', hb', he⟩ := Nat.find_spec hP
  refine ⟨R', a', Nat.find hP, ⟨hR', hb', a', Nat.find hP, ha', he, ?_⟩, ha', he, ?_⟩
  · rintro ⟨R'', a'', h'', h1, h2, h3, h4, h5⟩
    exact Nat.find_min hP h5 ⟨R'', a'', h1, h2, h3, h4⟩
  · exact (Nat.find_min' hP ⟨R, a, hR, ha, hb, hn0⟩).trans (earliest_le hn0 hy hn)
theorem leftStar_ne_rightStar {G : SimpleGraph V} {A C B : Set V} (hA : A.Nonempty) {u v : V}
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v) : u ≠ v := by
  rintro rfl
  obtain ⟨a, ha⟩ := hA
  exact hv.2.2 a (Or.inl ha) (hu.2.1 a ha)
theorem banister_sep [Fintype V] {G : SimpleGraph V} {A C B : Set V} (hAne : A.Nonempty)
    {xs : List V} {b : V} {h : ℕ}
    (hopt : ¬ ∃ (R' : List V) (a' : V) (h' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
      R'.getLast? = some b ∧ SPGT.IsEarliestNonnbr G xs xs.length a' h' ∧ h' < h)
    {R₀ : List V} (hR₀ : IsBanister G A C B R₀) {a₀ : V} (ha₀ : R₀.head? = some a₀)
    (hb₀ : R₀.getLast? = some b)
    {R' : List V} (hR' : IsBanister G A C B R') {r' w : V} (hr' : R'.head? = some r')
    (hw : R'.getLast? = some w) {h'' : ℕ} {y₀ : V} (hlt : h'' < h) (hy₀ : xs[h'']? = some y₀)
    (hny : ¬ G.Adj r' y₀) :
    ∀ x ∈ R₀, x ≠ a₀ → ∀ y ∈ R', y ≠ w → x ≠ y ∧ ¬ G.Adj x y := by
  intro x hx hxa y hy hyw
  by_contra hcon
  have hxy : x = y ∨ G.Adj x y := by
    by_cases h1 : x = y
    · exact Or.inl h1
    · right; by_contra h2; exact hcon ⟨h1, h2⟩
  obtain ⟨hL0, hR0s, hI0⟩ := banister_ends hR₀ ha₀ hb₀
  obtain ⟨hL', hR's, hI'⟩ := banister_ends hR' hr' hw
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp ha₀
  obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp hw
  subst hs
  have hnd0 := hR₀.1.2.1
  have hnd' := hR'.1.2.1
  rw [List.nodup_cons] at hnd0
  rw [List.nodup_append] at hnd'
  have hxt : x ∈ t := by
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h hxa
    · exact h
  have hys : y ∈ s := by
    rcases List.mem_append.mp hy with h | h
    · exact h
    · simp at h; exact absurd h hyw
  have hbR : b ∈ a₀ :: t := List.mem_of_getLast? hb₀
  have hba : b ≠ a₀ := (leftStar_ne_rightStar hAne hL0 hR0s).symm
  have hbt : b ∈ t := by
    rcases List.mem_cons.mp hbR with h | h
    · exact absurd h hba
    · exact h
  have hr'w : r' ≠ w := leftStar_ne_rightStar hAne hL' hR's
  have hr's : r' ∈ s := by
    have hm := List.mem_of_mem_head? hr'
    rcases List.mem_append.mp hm with h | h
    · exact h
    · simp at h; exact absurd h hr'w
  have htne : t ≠ [] := List.ne_nil_of_mem hxt
  have hsne : s ≠ [] := List.ne_nil_of_mem hys
  have hti : IsInducedPath G t := by
    have := lp_drop hR₀.1 (t := 1) (by simp; exact List.length_pos_iff.mpr htne)
    simpa using this
  have hsi : IsInducedPath G s := by
    have := isInducedPath_take hR'.1 (n := s.length) (by exact List.length_pos_iff.mpr hsne)
    simpa using this
  set U : Set V := {v | (v ∈ a₀ :: t ∧ v ≠ a₀) ∨ (v ∈ s ++ [w] ∧ v ≠ w)} with hU
  have htU : ∀ v ∈ t, v ∈ U := fun v hv => Or.inl ⟨List.mem_cons_of_mem _ hv,
    fun h => hnd0.1 (h ▸ hv)⟩
  have hsU : ∀ v ∈ s, v ∈ U := fun v hv => Or.inr ⟨List.mem_append_left _ hv,
    fun h => hnd'.2.2 v hv w (by simp) h⟩
  have r1 := path_reach_any hsi hsU hr's hys
  have r2 := path_reach_any hti htU hxt hbt
  have r3 : (SG G U).Reachable y x := by
    rcases hxy with h | h
    · rw [h]
    · exact SimpleGraph.Adj.reachable (SG_adj.mpr ⟨h.symm, hsU y hys, htU x hxt⟩)
  obtain ⟨L, hL, hLh, hLl, hLU⟩ := sg_list (hsU r' hr's) (htU b hbt) (r1.trans (r3.trans r2))
  have hban : IsBanister G A C B L := by
    refine ⟨hL, fun v hv => ?_, r', b, hLh, hLl, hL', hR0s, fun v hv hv1 hv2 => ?_⟩
    · rcases hLU v hv with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hR₀.2.1 v h1
      · exact hR'.2.1 v h1
    · rcases hLU v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hI0 v h1 h2 hv2
      · exact hI' v h1 hv1 h2
  have hlen : h'' < xs.length := (List.getElem?_eq_some_iff.mp hy₀).1
  obtain ⟨h', hh'⟩ := earliest_exists (G := G) (xs := xs) (bound := xs.length) (v := r')
    ⟨h'', y₀, hlen, hy₀, hny⟩
  exact hopt ⟨L, r', h', hban, hLh, hLl, hh', lt_of_le_of_lt (earliest_le hh' hy₀ hny) hlt⟩
theorem mtraj_Acomplete {G : SimpleGraph V} {A : Set V} {xs ws : List V}
    (hm : SPGT.IsMemberTrajectory G A xs ws) {wn : V} (hwn : ws.getLast? = some wn) :
    ∀ x ∈ ws, x ≠ wn → ∀ a ∈ A, G.Adj x a := by
  intro x hx hxn
  obtain ⟨j, hj, hjx⟩ := mem_getElem? hx
  have hlast : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have hj1 : j + 1 < ws.length := by
    by_contra hc
    have : j = ws.length - 1 := by omega
    rw [this, hlast] at hjx; cases hjx; exact hxn rfl
  exact (hm.2.2.2 j x ws[j + 1] hjx (List.getElem?_eq_getElem hj1)).1
theorem traj_earlier {G : SimpleGraph V} {A : Set V} {xs ws : List V} {v : V} (hnd : xs.Nodup)
    (ht : SPGT.IsTrajectory G A xs v ws) {s : ℕ} {wn : V} (hwn : ws.getLast? = some wn)
    (hs : xs[s]? = some wn) :
    ∀ (i' : ℕ) (y : V), i' < s → xs[i']? = some y →
      G.Adj v y ∧ ∀ (j : ℕ) (w : V), ws[j]? = some w → j + 1 < ws.length → G.Adj w y := by
  obtain ⟨-, -, h, w1, he, hw1, hws1, hm⟩ := ht
  have hpos : 0 < ws.length := List.length_pos_iff.mpr hm.1
  have hlast : ws[ws.length - 1]? = some wn := by rw [← List.getLast?_eq_getElem?]; exact hwn
  have key : ∀ (j : ℕ) (u : V) (i : ℕ), ws[j]? = some u → xs[i]? = some u → s ≤ i := by
    intro j u i hj hi
    have hjl : j < ws.length := (List.getElem?_eq_some_iff.mp hj).1
    by_cases hjn : j = ws.length - 1
    · rw [hjn, hlast] at hj; cases hj
      exact le_of_eq (nodup_idx hnd hs hi)
    · have := traj_desc hnd hm (ws.length - 1 - j - 1) j u wn i s hj
        (by rw [show j + 1 + (ws.length - 1 - j - 1) = ws.length - 1 by omega]; exact hlast) hi hs
      omega
  intro i' y hi' hy
  have h0 : ws[0]? = some w1 := by rw [← List.head?_eq_getElem?]; exact hws1
  refine ⟨he.2.2 i' (by have := key 0 w1 h h0 hw1; omega) y hy, ?_⟩
  intro j w hj hj1
  obtain ⟨i, -, hi⟩ := mem_getElem? (hm.2.1 w (List.mem_of_getElem? hj))
  have hw' : ws[j + 1]? = some ws[j + 1] := List.getElem?_eq_getElem hj1
  obtain ⟨i2, -, hi2⟩ := mem_getElem? (hm.2.1 _ (List.getElem_mem hj1))
  have := (traj_step hnd hm hj hw' hi hi2).2.1
  exact this i' (by have := key (j + 1) _ i2 hw' hi2; omega) y hy
theorem traj_birth_ge {G : SimpleGraph V} {A : Set V} {xs ws : List V} {v : V} (hnd : xs.Nodup)
    (ht : SPGT.IsTrajectory G A xs v ws) {h : ℕ} (hh : SPGT.IsEarliestNonnbr G xs xs.length v h)
    {s : ℕ} {u : V} (hu : u ∈ ws) (hs : xs[s]? = some u) : s ≤ h := by
  obtain ⟨-, -, h', w1, he, hw1, hws1, hm⟩ := ht
  have hhh : h' = h := by
    have := earliest_le he (hh.2.1.choose_spec.1) hh.2.1.choose_spec.2
    have := earliest_le hh (he.2.1.choose_spec.1) he.2.1.choose_spec.2
    omega
  subst hhh
  have h0 : ws[0]? = some w1 := by rw [← List.head?_eq_getElem?]; exact hws1
  obtain ⟨j, -, hj⟩ := mem_getElem? hu
  rcases j with _ | j
  · rw [h0] at hj; cases hj; exact le_of_eq (nodup_idx hnd hs hw1)
  · have := traj_desc hnd hm j 0 w1 u h' s h0 (by rw [show 0 + 1 + j = j + 1 by omega]; exact hj)
      hw1 hs
    omega
theorem hole_even3 {G : SimpleGraph V} (hB : SPGT.RR.NoOdd G) {p q : List V}
    (hp : IsInducedPath G p) (hq : IsInducedPath G q) {p0 pk q0 ql : V} (hp0 : p.head? = some p0)
    (hpk : p.getLast? = some pk) (hq0 : q.head? = some q0) (hql : q.getLast? = some ql)
    (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (x = pk ∧ y = q0) ∨ (x = p0 ∧ y = ql))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  refine hole_even2 hB hp hq hd (fun x hx y hy => ?_) h4
  rw [hc x hx y hy, hp0, hpk, hq0, hql]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem apex_odd2 {H : SimpleGraph V} (hB : SPGT.RR.NoOdd H) {L : List V}
    (hL : IsInducedPath H L) (h3 : 3 ≤ L.length) {u w z : V} (hu : L.head? = some u)
    (hw : L.getLast? = some w) (hz : z ∉ L)
    (hzc : ∀ x ∈ L, H.Adj x z ↔ (x = u ∨ x = w)) : Odd L.length := by
  refine apex_odd hB hL h3 hz (fun x hx => ?_)
  rw [hzc x hx, hu, hw]
  simp only [Option.some.injEq]
  constructor <;> rintro (h | h) <;> simp_all
theorem mono_path_eq {H : SimpleGraph V} {L Q : List V} (hL : IsInducedPath H L)
    (hQ : IsInducedPath H Q) (h0 : Q.head? = L.head?) {z : V} (hlast : Q.getLast? = some z)
    (hz : z ∉ L) (hin : ∀ v ∈ Q, v ≠ z → v ∈ L) : Q = L.take (Q.length - 1) ++ [z] := by
  have hQne := hQ.1
  have hpos : 0 < Q.length := List.length_pos_iff.mpr hQne
  have hQl : Q[Q.length - 1]? = some z := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hpre : ∀ i (x : V), i + 1 < Q.length → Q[i]? = some x → L[i]? = some x := by
    intro i x hi hx
    refine mono_path hL hQ h0 i x hx (fun j hj y hy => hin y (List.mem_of_getElem? hy) ?_)
    intro hyz
    rw [hyz] at hy
    have := nodup_idx hQ.2.1 hy hQl
    omega
  have hQ2 : 2 ≤ Q.length := by
    by_contra hc
    have h1 : Q.length = 1 := by omega
    have hQ0 : Q[0]? = some z := by rw [h1] at hQl; simpa using hQl
    have : L[0]? = some z := by
      rw [← List.head?_eq_getElem?, ← h0, List.head?_eq_getElem?]; exact hQ0
    exact hz (List.mem_of_getElem? this)
  have hlen : Q.length - 1 ≤ L.length := by
    have hx : Q[Q.length - 2]? = some Q[Q.length - 2] := List.getElem?_eq_getElem (by omega)
    have := hpre _ _ (by omega) hx
    have := (List.getElem?_eq_some_iff.mp this).1
    omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i + 1 < Q.length
  · have hx : Q[i]? = some Q[i] := List.getElem?_eq_getElem (by omega)
    rw [hx, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
    exact (hpre i _ hi hx).symm
  · by_cases hi2 : i + 1 = Q.length
    · rw [List.getElem?_append_right (by simp; omega)]
      have : i - (List.take (Q.length - 1) L).length = 0 := by simp; omega
      rw [this, show i = Q.length - 1 by omega, hQl]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem exists_first {L : List V} (P : V → Prop) (h : ∃ x ∈ L, P x) :
    ∃ (i : ℕ) (x : V), L[i]? = some x ∧ P x ∧ ∀ j < i, ∀ (y : V), L[j]? = some y → ¬ P y := by
  classical
  have hex : ∃ i : ℕ, ∃ x : V, L[i]? = some x ∧ P x := by
    obtain ⟨x, hx, hPx⟩ := h
    obtain ⟨i, -, hi⟩ := mem_getElem? hx
    exact ⟨i, x, hi, hPx⟩
  obtain ⟨x, hx, hPx⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, x, hx, hPx, fun j hj y hy hPy => Nat.find_min hex hj ⟨y, hy, hPy⟩⟩
theorem mem_take_idx {L : List V} {n : ℕ} {x : V} (hx : x ∈ L.take n) :
    ∃ j, j < n ∧ L[j]? = some x := by
  obtain ⟨j, hj, hjx⟩ := mem_getElem? hx
  rw [List.getElem?_take] at hjx
  split_ifs at hjx with h
  · exact ⟨j, h, hjx⟩
theorem isConnectedSet_of_path {H : SimpleGraph V} {L : List V} (hL : IsInducedPath H L) :
    StrongPerfectGraph.Main.IsConnectedSet H {v | v ∈ L} := by
  intro u hu w hw
  exact (lp_induce_connected hL).preconnected _ _
theorem first_prefix {L : List V} (P : V → Prop) (hnd : L.Nodup) {i : ℕ} {p : V}
    (hi : L[i]? = some p) (hPp : P p) (hmin : ∀ j < i, ∀ (y : V), L[j]? = some y → ¬ P y) :
    ∀ x ∈ L.take (i + 1), (P x ↔ x = p) := by
  intro x hx
  obtain ⟨j, hj, hjx⟩ := mem_take_idx hx
  constructor
  · intro hPx
    by_cases hji : j = i
    · subst hji; rw [hi] at hjx; exact (Option.some.inj hjx).symm
    · exact absurd hPx (hmin j (by omega) x hjx)
  · rintro rfl; exact hPp
theorem take_head {L : List V} {i : ℕ} {a : V} (ha : L.head? = some a) :
    (L.take (i + 1)).head? = some a := by
  rw [List.head?_take]; simp [ha]
theorem take_last {L : List V} {i : ℕ} {p : V} (hi : L[i]? = some p) :
    (L.take (i + 1)).getLast? = some p := by
  have hil : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_take]
  rw [show min (i + 1) L.length - 1 = i by omega, List.getElem?_take_of_lt (by omega), hi]
theorem take_len {L : List V} {i : ℕ} {p : V} (hi : L[i]? = some p) :
    (L.take (i + 1)).length = i + 1 := by
  have hil : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_take]; omega
theorem ban_S {G : SimpleGraph V} {A C B : Set V} (hA : A.Nonempty) {R : List V}
    (hR : IsBanister G A C B R) {a b : V} (ha : R.head? = some a) (hb : R.getLast? = some b) :
    ∀ x ∈ R, ∀ s ∈ A ∪ B ∪ C, G.Adj x s ↔ (x = a ∧ s ∈ A) ∨ (x = b ∧ s ∈ B) := by
  obtain ⟨hL, hRs, hI⟩ := banister_ends hR ha hb
  have hab := leftStar_ne_rightStar hA hL hRs
  intro x hx s hs
  by_cases hxa : x = a
  · subst hxa
    constructor
    · intro hadj
      left; refine ⟨rfl, ?_⟩
      by_contra hsA
      have : s ∈ B ∪ C := by
        rcases hs with (h1 | h1) | h1
        · exact absurd h1 hsA
        · exact Or.inl h1
        · exact Or.inr h1
      exact hL.2.2 s this hadj
    · rintro (⟨-, h⟩ | ⟨h1, -⟩)
      · exact hL.2.1 s h
      · exact absurd h1 hab
  · by_cases hxb : x = b
    · subst hxb
      constructor
      · intro hadj
        right; refine ⟨rfl, ?_⟩
        by_contra hsB
        have : s ∈ A ∪ C := by
          rcases hs with (h1 | h1) | h1
          · exact Or.inl h1
          · exact absurd h1 hsB
          · exact Or.inr h1
        exact hRs.2.2 s this hadj
      · rintro (⟨h1, -⟩ | ⟨-, h⟩)
        · exact absurd h1 hxa
        · exact hRs.2.1 s h
    · refine iff_of_false (hI x hx hxa hxb s hs) ?_
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hxa h1
      · exact hxb h1
theorem ban_len {G : SimpleGraph V} {A C B : Set V} (hA : A.Nonempty) {R : List V}
    (hR : IsBanister G A C B R) {a b : V} (ha : R.head? = some a) (hb : R.getLast? = some b) :
    2 ≤ R.length := by
  obtain ⟨hL, hRs, -⟩ := banister_ends hR ha hb
  have hab := leftStar_ne_rightStar hA hL hRs
  have hR0 : R[0]? = some a := by rw [← List.head?_eq_getElem?]; exact ha
  have hRl : R[R.length - 1]? = some b := by rw [← List.getLast?_eq_getElem?]; exact hb
  by_contra hc
  have hpos : 0 < R.length := List.length_pos_iff.mpr hR.1.1
  rw [show R.length - 1 = 0 by omega, hR0] at hRl
  exact hab (Option.some.inj hRl)
theorem exists_last {L : List V} (P : V → Prop) (h : ∃ x ∈ L, P x) :
    ∃ (i : ℕ) (x : V), L[i]? = some x ∧ P x ∧ ∀ j, i < j → ∀ (y : V), L[j]? = some y → ¬ P y := by
  classical
  set Q : ℕ → Prop := fun i => ∃ x, L[i]? = some x ∧ P x with hQ
  obtain ⟨x0, hx0, hPx0⟩ := h
  obtain ⟨i0, hi0, hix0⟩ := mem_getElem? hx0
  have hQi0 : Q i0 := ⟨x0, hix0, hPx0⟩
  have hspec := Nat.findGreatest_spec (P := Q) (n := L.length) (by omega) hQi0
  obtain ⟨x, hx, hPx⟩ := hspec
  refine ⟨Nat.findGreatest Q L.length, x, hx, hPx, fun j hj y hy hPy => ?_⟩
  have hjl : j < L.length := (List.getElem?_eq_some_iff.mp hy).1
  exact Nat.findGreatest_is_greatest hj (by omega) ⟨y, hy, hPy⟩
theorem mem_drop_idx {L : List V} {n : ℕ} {x : V} (hx : x ∈ L.drop n) :
    ∃ j, n ≤ j ∧ L[j]? = some x := by
  obtain ⟨j, hj, hjx⟩ := mem_getElem? hx
  rw [List.getElem?_drop] at hjx
  exact ⟨n + j, by omega, hjx⟩
theorem drop_head {L : List V} {i : ℕ} {p : V} (hi : L[i]? = some p) :
    (L.drop i).head? = some p := by
  rw [List.head?_drop]; exact hi
theorem drop_last {L : List V} {i : ℕ} {b : V} (hi : i < L.length) (hb : L.getLast? = some b) :
    (L.drop i).getLast? = some b := by
  rw [List.getLast?_drop]; simp [hb]; omega
end SPGT.S13E


