-- Prove2me | solution 1 for PvsNP.OldAnchorShortSuffix.short_suffix_unique
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T08:05:20.555581+00:00
-- url     : https://prove2.me/submissions/680ceb9e-5dca-4a21-9ad9-685b07e34204

import Mathlib

set_option autoImplicit false

namespace CapacityProof

variable {Bit : Type} [Fintype Bit] [DecidableEq Bit]

/-- Two words agree on a prescribed set of coordinates. -/
def Agrees (sites : Finset Bit) (x y : Bit → Bool) : Prop :=
  ∀ i ∈ sites, x i = y i

/-- A Boolean function uses only the prescribed coordinates. -/
def DependsOn (sites : Finset Bit) (f : (Bit → Bool) → Bool) : Prop :=
  ∀ x y, Agrees sites x y → f x = f y

private abbrev Free (sites : Finset Bit) := ↥((Finset.univ : Finset Bit) \ sites)

private def project (sites : Finset Bit) (word : Bit → Bool) : Free sites → Bool :=
  fun i => word i.val

private def fill (sites : Finset Bit) (base : Bit → Bool) (rest : Free sites → Bool) : Bit → Bool :=
  fun i => if fixed : i ∈ sites then base i else rest ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fixed⟩⟩

private theorem fill_agrees (sites : Finset Bit) (base : Bit → Bool) (rest : Free sites → Bool) :
    Agrees sites (fill sites base rest) base := by
  intro i fixed
  simp [fill, fixed]

private theorem project_fill (sites : Finset Bit) (base : Bit → Bool) (rest : Free sites → Bool) :
    project sites (fill sites base rest) = rest := by
  funext i
  have free : i.val ∉ sites := (Finset.mem_sdiff.mp i.property).2
  simp [project, fill, free]

private theorem disagreement_from_section (sites : Finset Bit) (d : ℕ) (small : sites.card ≤ d)
    (f g : (Bit → Bool) → Bool) (result : (Free sites → Bool) → (Bit → Bool))
    (restores : ∀ word, project sites (result word) = word)
    (differs : ∀ word, f (result word) ≠ g (result word)) :
    (2 : ℕ) ^ (Fintype.card Bit - d) ≤ (Finset.univ.filter fun word => f word ≠ g word).card := by
  classical
  let disagreements := Finset.univ.filter fun word => f word ≠ g word
  let put (word : Free sites → Bool) : ↥disagreements :=
    ⟨result word, Finset.mem_filter.mpr ⟨Finset.mem_univ _, differs word⟩⟩
  have noCollision : Function.Injective put := by
    intro x y same
    have atFree := congrArg (fun word : ↥disagreements => project sites word.val) same
    change project sites (result x) = project sites (result y) at atFree
    simpa only [restores] using atFree
  have count := Fintype.card_le_of_injective put noCollision
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at count
  have expLe : Fintype.card Bit - d ≤ Fintype.card Bit - sites.card := Nat.sub_le_sub_left small _
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) expLe).trans count

/-- Two distinct Boolean functions, each depending on at most `d` bits,
differ on at least a `2^(-d)` fraction of the cube. Their dependency sets
may differ. The proof selects a disagreement address for each assignment
of the coordinates outside one dependency set. -/
theorem disagreement_floor (A B : Finset Bit) (d : ℕ) (smallA : A.card ≤ d) (smallB : B.card ≤ d)
    (f g : (Bit → Bool) → Bool) (knownF : DependsOn A f) (knownG : DependsOn B g)
    (witness : ∃ a, f a ≠ g a) :
    (2 : ℕ) ^ (Fintype.card Bit - d) ≤ (Finset.univ.filter fun word => f word ≠ g word).card := by
  classical
  obtain ⟨base, differs⟩ := witness
  by_cases varied : ∃ alt, Agrees (A ∩ B) base alt ∧ f base ≠ f alt
  · obtain ⟨alt, common, fDifferent⟩ := varied
    let choose (rest : Free A → Bool) :=
      if f (fill A base rest) = g (fill A base rest) then fill A alt rest else fill A base rest
    apply disagreement_from_section A d smallA f g choose
    · intro rest
      by_cases firstEqual : f (fill A base rest) = g (fill A base rest)
      · simpa only [choose, if_pos firstEqual] using project_fill A alt rest
      · simpa only [choose, if_neg firstEqual] using project_fill A base rest
    · intro rest
      by_cases firstEqual : f (fill A base rest) = g (fill A base rest)
      · have gSame : g (fill A base rest) = g (fill A alt rest) := by
          apply knownG
          intro i seen
          by_cases fixed : i ∈ A
          · simpa [fill, fixed] using common i (Finset.mem_inter.mpr ⟨fixed, seen⟩)
          · simp [fill, fixed]
        have fBase := knownF (fill A base rest) base (fill_agrees A base rest)
        have fAlt := knownF (fill A alt rest) alt (fill_agrees A alt rest)
        simp only [choose, if_pos firstEqual]
        intro same
        exact fDifferent (fBase.symm.trans (firstEqual.trans (gSame.trans (same.symm.trans fAlt))))
      · simp only [choose, if_neg firstEqual]
        exact firstEqual
  · apply disagreement_from_section B d smallB f g (fill B base)
    · exact project_fill B base
    · intro rest
      have agrees : Agrees (A ∩ B) base (fill B base rest) := by
        intro i seen
        exact (fill_agrees B base rest i (Finset.mem_inter.mp seen).2).symm
      have fSame : f base = f (fill B base rest) := by
        by_contra different
        exact varied ⟨fill B base rest, agrees, different⟩
      have gSame := knownG (fill B base rest) base (fill_agrees B base rest)
      intro same
      exact differs (fSame.trans (same.trans gSame))

/-- Row-wise uniqueness of a completion when each selector fiber of the
unread set is smaller than the distance between distinct `d`-juntas. -/
theorem short_suffix_unique {Payload : Type} (F G : (Bit → Bool) → Payload → Bool)
    (d : ℕ) (unread : Payload → Finset (Bit → Bool))
    (small : ∀ u, (unread u).card < (2 : ℕ) ^ (Fintype.card Bit - d))
    (boundedF : ∀ u, ∃ sites, sites.card ≤ d ∧ DependsOn sites (fun a => F a u))
    (boundedG : ∀ u, ∃ sites, sites.card ≤ d ∧ DependsOn sites (fun a => G a u))
    (agreeOutside : ∀ a u, a ∉ unread u → F a u = G a u) : F = G := by
  classical
  funext a u
  by_contra differs
  obtain ⟨A, smallA, knownF⟩ := boundedF u
  obtain ⟨B, smallB, knownG⟩ := boundedG u
  have lower := disagreement_floor A B d smallA smallB (fun word => F word u)
    (fun word => G word u) knownF knownG ⟨a, differs⟩
  have inside : (Finset.univ.filter fun word => F word u ≠ G word u) ⊆ unread u := by
    intro word appears
    by_contra absent
    exact (Finset.mem_filter.mp appears).2 (agreeOutside word u absent)
  exact (not_le_of_gt (small u)) (lower.trans (Finset.card_le_card inside))

end CapacityProof

theorem solution {Bit : Type} [Fintype Bit] [DecidableEq Bit] {Payload : Type} (F G : (Bit → Bool) → Payload → Bool)
    (d : ℕ) (unread : Payload → Finset (Bit → Bool))
    (small : ∀ u, (unread u).card < (2 : ℕ) ^ (Fintype.card Bit - d))
    (boundedF : ∀ u, ∃ sites : Finset Bit, sites.card ≤ d ∧
      ∀ x y : Bit → Bool, (∀ i ∈ sites, x i = y i) → F x u = F y u)
    (boundedG : ∀ u, ∃ sites : Finset Bit, sites.card ≤ d ∧
      ∀ x y : Bit → Bool, (∀ i ∈ sites, x i = y i) → G x u = G y u)
    (agreeOutside : ∀ a u, a ∉ unread u → F a u = G a u) : F = G := by
  exact CapacityProof.short_suffix_unique F G d unread small boundedF boundedG agreeOutside
