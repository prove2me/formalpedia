-- Prove2me | solution 1 for OddTotientCount.twice_card_unordered_coprime_odd_sum
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:08:27.723968+00:00
-- url     : https://prove2.me/submissions/91049f3c-b179-40a3-b8ac-fb07500c93f1

import Mathlib

open scoped BigOperators

namespace OddTotientCount

private abbrev Reduced (s : ℕ) := {a : ℕ // a < s ∧ s.Coprime a}

private abbrev Lower (s : ℕ) := {a : Reduced s // a.val < s - a.val}

private instance (s : ℕ) : Finite (Reduced s) :=
  Finite.of_injective (fun a : Reduced s => (⟨a.val, a.property.1⟩ : Fin s))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

private theorem reduced_pos {s : ℕ} (hs : 3 ≤ s) (a : Reduced s) : 0 < a.val := by
  by_contra! h
  have hzero : a.val = 0 := by omega
  have hcop := a.property.2
  rw [hzero, Nat.coprime_zero_right] at hcop
  omega

private def reflect {s : ℕ} (hs : 3 ≤ s) (a : Reduced s) : Reduced s := by
  refine ⟨s - a.val, ?_, ?_⟩
  · have := reduced_pos hs a
    omega
  · have ha := a.property.1.le
    have hsub : s - (s - a.val) = a.val := by omega
    apply (Nat.coprime_sub_self_left (Nat.sub_le s a.val)).mp
    rw [hsub]
    exact ((Nat.coprime_sub_self_left ha).mpr a.property.2).symm

private theorem reflect_twice {s : ℕ} (hs : 3 ≤ s) (a : Reduced s) :
    reflect hs (reflect hs a) = a := by
  apply Subtype.ext
  change s - (s - a.val) = a.val
  have := a.property.1
  omega

private def splitEquiv {s : ℕ} (hs : 3 ≤ s) (ho : Odd s) :
    Lower s ≃ {a : Reduced s // ¬ a.val < s - a.val} where
  toFun a := ⟨reflect hs a.val, by
    change ¬ s - a.val.val < s - (s - a.val.val)
    have := a.property
    have := a.val.property.1
    omega⟩
  invFun a := ⟨reflect hs a.val, by
    change s - a.val.val < s - (s - a.val.val)
    have := a.property
    have := a.val.property.1
    obtain ⟨k, hk⟩ := ho
    omega⟩
  left_inv a := Subtype.ext (reflect_twice hs a.val)
  right_inv a := Subtype.ext (reflect_twice hs a.val)

private theorem lower_card {s : ℕ} (hs : 3 ≤ s) (ho : Odd s) :
    2 * Nat.card (Lower s) = s.totient := by
  have h1 := Nat.card_congr (Equiv.sumCompl (fun a : Reduced s => a.val < s - a.val))
  have h2 := Nat.card_congr (splitEquiv hs ho)
  rw [Nat.card_sum, ← h2, ← two_mul] at h1
  exact h1.trans (Nat.totient_eq_card_lt_and_coprime s).symm

private abbrev OddSums (H : ℕ) :=
  (Finset.Icc 3 H).filter fun s => Odd s

private theorem lower_heq {s t : ℕ} (hst : s = t) (x : Lower s) (y : Lower t)
    (hxy : x.val.val = y.val.val) : HEq x y := by
  subst t
  exact heq_of_eq (Subtype.ext (Subtype.ext hxy))

private def pairsEquiv (H : ℕ) :
    {ab : ℕ × ℕ // 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1.Coprime ab.2 ∧
      Odd (ab.1 + ab.2) ∧ ab.1 + ab.2 ≤ H} ≃
      Σ s : ↑(OddSums H), Lower s.val where
  toFun p := by
    let a := p.val.1
    let b := p.val.2
    have ha : 0 < a := p.property.1
    have hab : a < b := p.property.2.1
    have hc : a.Coprime b := p.property.2.2.1
    have ho : Odd (a + b) := p.property.2.2.2.1
    have hH : a + b ≤ H := p.property.2.2.2.2
    refine ⟨⟨a + b, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hH⟩, ho⟩⟩, ?_⟩
    change Lower (a + b)
    let ra : Reduced (a + b) := ⟨a, by omega, (Nat.coprime_self_add_left).2 hc.symm⟩
    refine ⟨ra, ?_⟩
    change a < a + b - a
    rwa [Nat.add_sub_cancel_left]
  invFun p := by
    let s := p.1.val
    let a := p.2.val.val
    have hm := Finset.mem_filter.mp p.1.property
    have hs₁ : 3 ≤ s := (Finset.mem_Icc.mp hm.1).1
    have hs₂ : s ≤ H := (Finset.mem_Icc.mp hm.1).2
    have ho : Odd s := hm.2
    have has : a < s := p.2.val.property.1
    have hc : s.Coprime a := p.2.val.property.2
    have hlt : a < s - a := p.2.property
    refine ⟨(a, s - a), reduced_pos hs₁ ⟨a, has, hc⟩, hlt, ?_, ?_, ?_⟩
    · exact ((Nat.coprime_sub_self_left has.le).2 hc).symm
    · change Odd (a + (s - a))
      rwa [Nat.add_sub_of_le has.le]
    · change a + (s - a) ≤ H
      rwa [Nat.add_sub_of_le has.le]
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    apply Subtype.ext
    change (a, a + b - a) = (a, b)
    rw [Nat.add_sub_cancel_left]
  right_inv p := by
    rcases p with ⟨⟨s, hs⟩, ⟨⟨a, has, hc⟩, hlt⟩⟩
    have heq : a + (s - a) = s := Nat.add_sub_of_le has.le
    apply Sigma.ext (Subtype.ext heq)
    exact lower_heq heq _ _ rfl

/-- Counting the representatives a < b of positive coprime pairs of odd sum gives half
the sum of the totients over the odd possible sums. -/
theorem twice_card_unordered_coprime_odd_sum (H : ℕ) :
    2 * Nat.card {ab : ℕ × ℕ // 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1.Coprime ab.2 ∧
      Odd (ab.1 + ab.2) ∧ ab.1 + ab.2 ≤ H} =
      ∑ s ∈ (Finset.Icc 3 H).filter Odd, s.totient := by
  rw [Nat.card_congr (pairsEquiv H), Nat.card_sigma, Finset.mul_sum]
  calc
    ∑ s : ↑(OddSums H), 2 * Nat.card (Lower s.val) =
        ∑ s : ↑(OddSums H), s.val.totient := by
      apply Finset.sum_congr rfl
      intro s _
      have hs := Finset.mem_filter.mp s.property
      exact lower_card (Finset.mem_Icc.mp hs.1).1 hs.2
    _ = _ := Finset.sum_coe_sort (OddSums H) Nat.totient

end OddTotientCount

theorem solution (H : ℕ) :
    2 * Nat.card {ab : ℕ × ℕ // 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1.Coprime ab.2 ∧
      Odd (ab.1 + ab.2) ∧ ab.1 + ab.2 ≤ H} =
      ∑ s ∈ (Finset.Icc 3 H).filter Odd, s.totient := by
  exact OddTotientCount.twice_card_unordered_coprime_odd_sum H
