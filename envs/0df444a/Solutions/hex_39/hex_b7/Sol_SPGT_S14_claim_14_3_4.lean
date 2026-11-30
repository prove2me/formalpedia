-- Prove2me | solution 1 for SPGT.S14.claim_14_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:22.714548+00:00
-- url     : https://prove2.me/submissions/22a03433-9227-4945-b70d-e94aca296276

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_61.hex_92.Thm_SPGT_S14_crst_14_1
import Theorems.hex_9d.hex_f8.Thm_SPGT_S14_crst_14_2
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_d0.hex_fd.Thm_SPGT_Tools_bsp_compl
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14N
variable {V : Type*}
theorem berge_compl {G : SimpleGraph V} (hB : IsBerge G) : IsBerge Gᶜ :=
  ⟨hB.2, by simpa [compl_compl] using hB.1⟩
theorem nadj_of_cadj {G : SimpleGraph V} {x y : V} (h : Gᶜ.Adj x y) : ¬ G.Adj x y :=
  ((SimpleGraph.compl_adj G x y).1 h).2
theorem ncadj_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : ¬ Gᶜ.Adj x y :=
  fun h' => ((SimpleGraph.compl_adj G x y).1 h').2 h
theorem cadj_of {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : Gᶜ.Adj x y :=
  (SimpleGraph.compl_adj G x y).2 ⟨hne, h⟩
theorem adj_of_ncadj {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (h : ¬ Gᶜ.Adj x y) :
    G.Adj x y := by
  by_contra h'; exact h (cadj_of hne h')
theorem ne_of_disj {A B : Set V} (h : Disjoint A B) {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    x ≠ y := fun e => Set.disjoint_left.1 h hx (e ▸ hy)
theorem square_swap {G : SimpleGraph V} {A B : Set V} {a1 b1 b2 a2 : V}
    (h : IsSquare G A B a1 b1 b2 a2) : IsSquare G B A b1 a1 a2 b2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h3, h4, h1, h2, h5.symm, h8.symm, h7.symm, h6.symm, h10, h9⟩
theorem square_mono {G : SimpleGraph V} {A B A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B')
    {a1 b1 b2 a2 : V} (h : IsSquare G A B a1 b1 b2 a2) : IsSquare G A' B' a1 b1 b2 a2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨hA h1, hA h2, hB h3, hB h4, h5⟩
theorem sqconn_swap {G : SimpleGraph V} {A B : Set V} (h : IsSquareConnected G A B) :
    IsSquareConnected G B A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, ?_, ?_⟩
  · intro X hX hne hc
    obtain ⟨a1, b1, b2, a2, hs, hb1, hb2⟩ := h4 X hX hne hc
    exact ⟨b1, a1, a2, b2, square_swap hs, hb1, hb2⟩
  · intro X hX hne hc
    obtain ⟨a1, b1, b2, a2, hs, ha1, ha2⟩ := h3 X hX hne hc
    exact ⟨b1, a1, a2, b2, square_swap hs, ha1, ha2⟩
theorem cube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube G B A D C := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := h
  exact ⟨nB, nA, nD, nC, dAB.symm, dBD, dBC, dAD, dAC, dCD.symm, cBD, cAC, aBC, aAD,
    sqconn_swap sAB, sqconn_swap sCD⟩
theorem cube_compl {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube Gᶜ C D B A := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := h
  refine ⟨nC, nD, nB, nA, dCD, dBC.symm, dAC.symm, dBD.symm, dAD.symm, dAB.symm, ?_, ?_, ?_, ?_,
    sCD, by rw [compl_compl]; exact sqconn_swap sAB⟩
  · intro c hc b hb
    exact cadj_of (ne_of_disj dBC.symm hc hb) (fun e => aBC b hb c hc e.symm)
  · intro d hd a ha
    exact cadj_of (ne_of_disj dAD.symm hd ha) (fun e => aAD a ha d hd e.symm)
  · intro c hc a ha
    exact ncadj_of_adj (cAC a ha c hc).symm
  · intro d hd b hb
    exact ncadj_of_adj (cBD b hb d hd).symm
theorem maxcube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsMaximalCube G A B C D) :
    IsMaximalCube G B A D C := by
  refine ⟨cube_swap h.1, fun P Q R S hc h1 h2 h3 h4 => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 Q P S R (cube_swap hc) h2 h1 h4 h3
  exact ⟨e2, e1, e4, e3⟩
theorem maxcube_compl {G : SimpleGraph V} {A B C D : Set V} (h : IsMaximalCube G A B C D) :
    IsMaximalCube Gᶜ C D B A := by
  refine ⟨cube_compl h.1, fun P Q R S hc h1 h2 h3 h4 => ?_⟩
  have hc' := cube_compl hc
  rw [compl_compl] at hc'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 S R P Q (cube_swap hc') h4 h3 h1 h2
  exact ⟨e3, e4, e2, e1⟩
theorem sq_exists {G : SimpleGraph V} {A B : Set V} (h : IsSquareConnected G A B) :
    ∃ a1 b1 b2 a2, IsSquare G A B a1 b1 b2 a2 := by
  obtain ⟨⟨x, hx, y, hy, hxy⟩, -, h3, -⟩ := h
  obtain ⟨a1, b1, b2, a2, hs, -⟩ := h3 {x} (by simpa using hx) (by simp)
    ⟨y, hy, by simpa using hxy.symm⟩
  exact ⟨a1, b1, b2, a2, hs⟩
theorem adj_AB {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨a1, hs.1, b1, hs.2.2.1, hs.2.2.2.2.1⟩
theorem adj_CD {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    ∃ c ∈ C, ∃ d ∈ D, G.Adj c d := by
  obtain ⟨c1, d1, d2, c2, hs⟩ := sq_exists h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨c1, hs.1, d2, hs.2.2.2.1,
    adj_of_ncadj (ne_of_disj h.2.2.2.2.2.2.2.2.2.1 hs.1 hs.2.2.2.1) hs.2.2.2.2.2.2.2.2.1⟩
theorem disj6 {G : SimpleGraph V} {A B C D : Set V} (hK : IsCube G A B C D) (x : V) :
    (x ∈ A → x ∉ B) ∧ (x ∈ A → x ∉ C) ∧ (x ∈ A → x ∉ D) ∧ (x ∈ B → x ∉ C) ∧
      (x ∈ B → x ∉ D) ∧ (x ∈ C → x ∉ D) := by
  obtain ⟨-, -, -, -, dAB, dAC, dAD, dBC, dBD, dCD, -⟩ := hK
  exact ⟨fun h => Set.disjoint_left.1 dAB h, fun h => Set.disjoint_left.1 dAC h,
    fun h => Set.disjoint_left.1 dAD h, fun h => Set.disjoint_left.1 dBC h,
    fun h => Set.disjoint_left.1 dBD h, fun h => Set.disjoint_left.1 dCD h⟩
theorem f5_compl {G : SimpleGraph V} (h : F5 G) : F5 Gᶜ :=
  ⟨⟨berge_compl h.1.1, h.1.2.2, by rw [compl_compl]; exact h.1.2.1⟩, h.2.2,
    by rw [compl_compl]; exact h.2.1⟩
section transfer
variable {G : SimpleGraph V} {A B C D : Set V}
theorem minC_maj (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX' : ∀ x ∈ X', x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MinorShape Gᶜ C D B A X') : MajorShape G A B C D X := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ S → x ∈ T → False) →
      (∀ x ∈ S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → X' ⊆ T → S ⊆ X := by
    intro S T hST hSK hT x hx
    by_contra hn
    exact hST x hx (hT ((hc x (hSK x hx)).2 hn))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
  · rintro x ⟨hxAD, hxX⟩ y ⟨hyBC, hyX⟩ hxy
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hxAD with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    have hyK : y ∈ A ∨ y ∈ B ∨ y ∈ C ∨ y ∈ D := by
      rcases hyBC with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have hx' := (hc x hxK).2 hxX
    have hy' := (hc y hyK).2 hyX
    have hyCB : y ∈ C ∪ B := by
      rcases hyBC with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hxDA : x ∈ D ∪ A := by
      rcases hxAD with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact nadj_of_cadj (h2 y ⟨hy', hyCB⟩ x ⟨hx', hxDA⟩) hxy.symm
theorem maj_minC (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX' : ∀ x ∈ X', x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MajorShape G A B C D X) : MinorShape Gᶜ C D B A X' := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ X' → x ∉ S → x ∈ T) → S ⊆ X → X' ⊆ T := by
    intro S T hST hS x hx
    exact hST x hx (fun h => ((hc x (hX' x hx)).1 hx) (hS h))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
  · rintro x ⟨hx, hxCB⟩ y ⟨hy, hyDA⟩
    have hxX := (hc x (hX' x hx)).1 hx
    have hyX := (hc y (hX' y hy)).1 hy
    have hxBC : x ∈ B ∪ C := by
      rcases hxCB with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyAD : y ∈ A ∪ D := by
      rcases hyDA with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hne : x ≠ y := by
      rintro rfl
      have := disj6 hK x
      simp only [Set.mem_union] at hxBC hyAD
      tauto
    exact cadj_of hne (fun e => h2 y ⟨hyAD, hyX⟩ x ⟨hxBC, hxX⟩ e.symm)
theorem min_majC (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX : ∀ x ∈ X, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MinorShape G A B C D X) : MajorShape Gᶜ C D B A X' := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ S → x ∈ T → False) →
      (∀ x ∈ S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → X ⊆ T → S ⊆ X' := by
    intro S T hST hSK hT x hx
    exact (hc x (hSK x hx)).2 (fun h => hST x hx (hT h))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
  · rintro x ⟨hxCA, hxX'⟩ y ⟨hyDB, hyX'⟩ hxy
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hxCA with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
    have hyK : y ∈ A ∨ y ∈ B ∨ y ∈ C ∨ y ∈ D := by
      rcases hyDB with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
    have hxX : x ∈ X := by by_contra h; exact hxX' ((hc x hxK).2 h)
    have hyX : y ∈ X := by by_contra h; exact hyX' ((hc y hyK).2 h)
    have hxAC : x ∈ A ∪ C := by
      rcases hxCA with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyBD : y ∈ B ∪ D := by
      rcases hyDB with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact nadj_of_cadj hxy (h2 x ⟨hxX, hxAC⟩ y ⟨hyX, hyBD⟩)
theorem majC_min (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX : ∀ x ∈ X, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MajorShape Gᶜ C D B A X') : MinorShape G A B C D X := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ X → x ∉ S → x ∈ T) → S ⊆ X' → X ⊆ T := by
    intro S T hST hS x hx
    exact hST x hx (fun h => ((hc x (hX x hx)).1 (hS h)) hx)
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    have hx' : x ∉ X' := fun h => (hc x (hX x hx)).1 h hx
    have hy' : y ∉ X' := fun h => (hc y (hX y hy)).1 h hy
    have hxCA : x ∈ C ∪ A := by
      rcases hxAC with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyDB : y ∈ D ∪ B := by
      rcases hyBD with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hne : x ≠ y := by
      rintro rfl
      have := disj6 hK x
      simp only [Set.mem_union] at hxAC hyBD
      tauto
    exact adj_of_ncadj hne (h2 x ⟨hxCA, hx'⟩ y ⟨hyDB, hy'⟩)
end transfer
section sets
variable (G : SimpleGraph V) (A B C D : Set V)
def Fs : Set V :=
  {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {v})}
def Ys : Set V :=
  {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})}
end sets
section setlemmas
variable {G : SimpleGraph V} {A B C D : Set V}
theorem attachK {S : Set V} : ∀ x ∈ Attach G A B C D S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D :=
  fun _ hx => hx.1
theorem attachKC {S : Set V} :
    ∀ x ∈ Attach Gᶜ C D B A S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
  intro x hx
  have := hx.1
  tauto
theorem hc_single {v : V} (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      (x ∈ Attach Gᶜ C D B A {v} ↔ x ∉ Attach G A B C D {v}) := by
  intro x hx
  have hne : v ≠ x := by
    rintro rfl
    tauto
  constructor
  · rintro ⟨-, f, hf, h⟩ ⟨-, f', hf', h'⟩
    rw [Set.mem_singleton_iff] at hf hf'
    subst hf hf'
    exact nadj_of_cadj h h'
  · intro h
    refine ⟨by tauto, v, rfl, cadj_of hne (fun h' => h ⟨hx, v, rfl, h'⟩)⟩
theorem hc_set {S : Set V} (hS : ∀ v ∈ S, v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      (x ∈ Attach Gᶜ C D B A S ↔
        x ∉ {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ ∀ y ∈ S, G.Adj y z}) := by
  intro x hx
  constructor
  · rintro ⟨-, f, hf, h⟩ ⟨-, h'⟩
    exact nadj_of_cadj h (h' f hf)
  · intro h
    have : ∃ y ∈ S, ¬ G.Adj y x := by
      by_contra hc
      push Not at hc
      exact h ⟨hx, hc⟩
    obtain ⟨y, hy, hyx⟩ := this
    have hne : y ≠ x := by
      rintro rfl
      have := hS y hy
      tauto
    exact ⟨by tauto, y, hy, cadj_of hne hyx⟩
theorem Ys_eq (hK : IsCube G A B C D) : Ys G A B C D = Fs Gᶜ C D B A := by
  ext v
  constructor
  · rintro ⟨hv, hmaj⟩
    exact ⟨by tauto, maj_minC hK _ _ (hc_single hv) attachKC hmaj⟩
  · rintro ⟨hv, hmin⟩
    have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
    exact ⟨hv', minC_maj hK _ _ (hc_single hv') attachKC hmin⟩
theorem Fs_eq (hK : IsCube G A B C D) : Fs G A B C D = Ys Gᶜ C D B A := by
  ext v
  constructor
  · rintro ⟨hv, hmin⟩
    exact ⟨by tauto, min_majC hK _ _ (hc_single hv) attachK hmin⟩
  · rintro ⟨hv, hmaj⟩
    have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
    exact ⟨hv', majC_min hK _ _ (hc_single hv') attachK hmaj⟩
theorem attach_swap (S : Set V) : Attach G B A D C S = Attach G A B C D S := by
  ext x
  simp only [Attach, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by tauto, h2⟩
theorem minor_swap {X : Set V} (h : MinorShape G A B C D X) : MinorShape G B A D C X := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx y hy => (h2 y hy x hx).symm⟩
  rcases h1 with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem major_swap {X : Set V} (h : MajorShape G A B C D X) : MajorShape G B A D C X := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx y hy hxy => h2 y hy x hx hxy.symm⟩
  rcases h1 with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem Fs_swap : Fs G B A D C = Fs G A B C D := by
  ext v
  simp only [Fs, Set.mem_setOf_eq, attach_swap]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨by tauto, by simpa using minor_swap h⟩
  · rintro ⟨hv, h⟩; exact ⟨by tauto, minor_swap h⟩
theorem Ys_swap : Ys G B A D C = Ys G A B C D := by
  ext v
  simp only [Ys, Set.mem_setOf_eq, attach_swap]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨by tauto, by simpa using major_swap h⟩
  · rintro ⟨hv, h⟩; exact ⟨by tauto, major_swap h⟩
theorem not_minor_major (hK : IsCube G A B C D) {X : Set V} (hmin : MinorShape G A B C D X)
    (hmaj : MajorShape G A B C D X) : False := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK
  obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists sAB
  obtain ⟨c1, d1, d2, c2, hs'⟩ := sq_exists sCD
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := And.intro nA (And.intro nB (And.intro nC nD))
  have nb : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => Set.disjoint_left.1 dAB h1 h2
  have nc' : ∀ x, x ∈ A → x ∈ C → False := fun x h1 h2 => Set.disjoint_left.1 dAC h1 h2
  have nd : ∀ x, x ∈ A → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dAD h1 h2
  have nbc : ∀ x, x ∈ B → x ∈ C → False := fun x h1 h2 => Set.disjoint_left.1 dBC h1 h2
  have nbd : ∀ x, x ∈ B → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dBD h1 h2
  have ncd : ∀ x, x ∈ C → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dCD h1 h2
  obtain ⟨m1, m2⟩ := hmin
  obtain ⟨M1, -⟩ := hmaj
  rcases m1 with h | h | h | h <;> rcases M1 with H | H | H | H
  · 
    exact hs.2.2.2.2.2.2.2.2.1 (m2 a1 ⟨H (Or.inl hs.1), Or.inl hs.1⟩ b2
      ⟨H (Or.inr hs.2.2.2.1), Or.inl hs.2.2.2.1⟩)
  · rcases h (H (Or.inl hc)) with h' | h'
    · exact nc' c h' hc
    · exact nbc c h' hc
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact nbd d h' hd
  · rcases h (H (Or.inr hc)) with h' | h'
    · exact nc' c h' hc
    · exact nbc c h' hc
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nc' a ha h'
    · exact nd a ha h'
  · exact nadj_of_cadj hs'.2.2.2.2.1 (m2 c1 ⟨H (Or.inl hs'.1), Or.inr hs'.1⟩ d1
      ⟨H (Or.inr hs'.2.2.1), Or.inr hs'.2.2.1⟩)
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nc' a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inl hb)) with h' | h'
    · exact nbc b hb h'
    · exact nbd b hb h'
  · rcases h (H (Or.inr hb)) with h' | h'
    · exact nb b h' hb
    · exact nbc b hb h'
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact ncd d h' hd
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact ncd d h' hd
  · rcases h (H (Or.inl hb)) with h' | h'
    · exact nb b h' hb
    · exact nbc b hb h'
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nb a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inl hc)) with h' | h'
    · exact nbc c h' hc
    · exact ncd c hc h'
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nb a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inr hc)) with h' | h'
    · exact nbc c h' hc
    · exact ncd c hc h'
end setlemmas
section comp
variable {G : SimpleGraph V}
theorem reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section main
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C D : Set V}
theorem notK_of_Fs {v : V} (hv : v ∈ Fs G A B C D) : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D) := by
  have := hv.1; tauto
theorem notK_of_Ys {v : V} (hv : v ∈ Ys G A B C D) : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D) := by
  have := hv.1; tauto
theorem total (hG : F5 G) (hK : IsMaximalCube G A B C D) {v : V}
    (hv : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D)) : v ∈ Fs G A B C D ∨ v ∈ Ys G A B C D := by
  have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
  rcases crst_14_1 G hG.1.1 A B C D hK v hv' with h | h
  · exact Or.inl ⟨hv', h⟩
  · exact Or.inr ⟨hv', h⟩
theorem excl (hK : IsCube G A B C D) {v : V} (h1 : v ∈ Fs G A B C D) (h2 : v ∈ Ys G A B C D) :
    False := not_minor_major hK h1.2 h2.2
theorem claim1 (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) :
    MajorShape G A B C D {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ ∀ y ∈ Y1, G.Adj y z} := by
  have hsub : Y1 ⊆ Fs Gᶜ C D B A := by rw [← Ys_eq hK.1]; exact hY1.2.1
  have h142 := crst_14_2 Gᶜ (f5_compl hG) C D B A (maxcube_compl hK) Y1 hY1.2.2.1
    (fun f hf => hsub hf)
  refine minC_maj hK.1 _ _ (hc_set (fun v hv => (hY1.2.1 hv).1)) attachKC h142
theorem bsp_of_compl (h : AdmitsBalancedSkewPartition Gᶜ) : AdmitsBalancedSkewPartition G :=
  (SPGT.Tools.bsp_compl G).1 h
theorem cadj_out {v x : V} (hv : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D))
    (hx : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) (h : ¬ G.Adj v x) : Gᶜ.Adj v x :=
  cadj_of (fun e => hv (e ▸ hx)) h
theorem claim4_gen (hG : F5 G) (hK : IsMaximalCube G A B C D) (F1 Y1 : Set V)
    (hF1 : IsComponentOf G (Fs G A B C D) F1) (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1)
    (S1 S2 : Set V) (hS1 : S1 ⊆ A ∪ C) (hS2 : S2 ⊆ B ∪ D)
    (hpair : ∃ x ∈ S1, ∃ y ∈ S2, ¬ G.Adj x y)
    (hother : ∃ z, (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ z ∉ S1 ∪ S2)
    (hF1a : Attach G A B C D F1 ⊆ S1 ∪ S2) (hc : ∀ y ∈ Y1, ∀ x ∈ S1 ∪ S2, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by
  have hK1 := hK.1
  have hnotK := fun {v : V} (h : v ∈ Fs G A B C D) => notK_of_Fs h
  have hKS : ∀ x, x ∈ S1 ∪ S2 → (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) := by
    intro x hx
    rcases hx with h | h
    · rcases hS1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases hS2 h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
  set M : Set V := {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ z ∉ S1 ∪ S2} ∪
    {f | f ∈ Fs G A B C D ∧ f ∉ F1} with hM
  set S : Set V := F1 ∪ M with hS
  have noFM : ∀ p ∈ F1, ∀ q ∈ M, ¬ G.Adj p q := by
    rintro p hp q (⟨hqK, hqS⟩ | ⟨hqF, hqF1⟩) h
    · exact hqS (hF1a ⟨hqK, p, hp, h⟩)
    · exact hqF1 (comp_adj hF1 hp hqF h)
  have hdisjFM : Disjoint F1 M := by
    rw [Set.disjoint_left]
    rintro v hv (⟨hvK, -⟩ | ⟨-, hvF1⟩)
    · exact hnotK (hF1.2.1 hv) hvK
    · exact hvF1 hv
  obtain ⟨z, hzK, hzS⟩ := hother
  have hzM : z ∈ M := Or.inl ⟨hzK, hzS⟩
  obtain ⟨f0, hf0⟩ := hF1.1
  have hY1T : Y1 ⊆ Sᶜ := by
    intro y hy hyS
    have hyY := hY1.2.1 hy
    rcases hyS with h | ⟨hyK, -⟩ | ⟨hyF, -⟩
    · exact excl hK1 (hF1.2.1 h) hyY
    · exact notK_of_Ys hyY hyK
    · exact excl hK1 hyF hyY
  obtain ⟨x, hxS1, y, hyS2, hxy⟩ := hpair
  have hskew : IsSkewPartition G S Sᶜ := by
    refine ⟨disjoint_compl_right, Set.union_compl_self _, ?_, ?_⟩
    · exact not_conn_split rfl hdisjFM ⟨f0, hf0⟩ ⟨z, hzM⟩ noFM
    · obtain ⟨y0, hy0⟩ := hY1.1
      have hxT : x ∈ Sᶜ := by
        rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact hnotK (hF1.2.1 h) (hKS x (Or.inl hxS1))
        · exact h (Or.inl hxS1)
        · exact hnotK h (hKS x (Or.inl hxS1))
      refine not_conn_split (P := Y1) (Q := Sᶜ \ Y1) (Set.union_diff_cancel hY1T).symm
        Set.disjoint_sdiff_right ⟨y0, hy0⟩
        ⟨x, hxT, fun h => notK_of_Ys (hY1.2.1 h) (hKS x (Or.inl hxS1))⟩ ?_
      rintro p hp q ⟨hqT, hqY1⟩ h
      by_cases hqK : q ∈ A ∨ q ∈ B ∨ q ∈ C ∨ q ∈ D
      · by_cases hqS : q ∈ S1 ∪ S2
        · exact nadj_of_cadj h (hc p hp q hqS)
        · exact hqT (Or.inr (Or.inl ⟨hqK, hqS⟩))
      · rcases total hG hK hqK with hqF | hqY
        · by_cases hq1 : q ∈ F1
          · exact hqT (Or.inl hq1)
          · exact hqT (Or.inr (Or.inr ⟨hqF, hq1⟩))
        · exact hqY1 (comp_adj hY1 hp hqY h)
  have hmin := crst_14_2 G hG A B C D hK F1 hF1.2.2.1 (fun g hg => (hF1.2.1 hg : g ∈ Fs G A B C D))
  have hnot : x ∉ Attach G A B C D F1 ∨ y ∉ Attach G A B C D F1 := by
    by_contra h
    push Not at h
    exact hxy (hmin.2 x ⟨h.1, hS1 hxS1⟩ y ⟨h.2, hS2 hyS2⟩)
  have hf0S : f0 ∈ S := Or.inl hf0
  have hcomp := rset_comp (G := G) hf0S
  have hsub : RSet G S f0 ⊆ F1 := comp_sub_part rfl noFM hcomp (self_mem_rset hf0S) hf0
  have hloose : IsLoose G S Sᶜ := by
    rcases hnot with hn | hn
    · have hxT : x ∈ Sᶜ := by
        rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact hnotK (hF1.2.1 h) (hKS x (Or.inl hxS1))
        · exact h (Or.inl hxS1)
        · exact hnotK h (hKS x (Or.inl hxS1))
      refine Or.inl ⟨x, hxT, RSet G S f0, hcomp, fun c hc' h => ?_⟩
      exact hn ⟨hKS x (Or.inl hxS1), c, hsub hc', h.symm⟩
    · have hyT : y ∈ Sᶜ := by
        rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact hnotK (hF1.2.1 h) (hKS y (Or.inr hyS2))
        · exact h (Or.inr hyS2)
        · exact hnotK h (hKS y (Or.inr hyS2))
      refine Or.inl ⟨y, hyT, RSet G S f0, hcomp, fun c hc' h => ?_⟩
      exact hn ⟨hKS y (Or.inr hyS2), c, hsub hc', h.symm⟩
  exact SPGT.Tools.lemma_4_2 G hG.1.1 _ _ hskew hloose
end main
end S14N
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (F1 Y1 : Set V)
    (hF1 : IsComponentOf G
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {v})} F1)
    (hF1a : Attach G A B C D F1 ⊆ A ∪ B)
    (hY1 : IsComponentOf Gᶜ
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})} Y1)
    (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ B, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨a1, b1, b2, a2, hs⟩ := S14N.sq_exists hK.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c, hc'⟩ := hK.1.2.2.1
  refine S14N.claim4_gen hG hK F1 Y1 hF1 hY1 A B Set.subset_union_left Set.subset_union_left
    ⟨a1, hs.1, b2, hs.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩ ⟨c, Or.inr (Or.inr (Or.inl hc')), ?_⟩ hF1a hc
  rintro (h | h)
  · exact Set.disjoint_left.1 hK.1.2.2.2.2.2.1 h hc'
  · exact Set.disjoint_left.1 hK.1.2.2.2.2.2.2.2.1 h hc'
