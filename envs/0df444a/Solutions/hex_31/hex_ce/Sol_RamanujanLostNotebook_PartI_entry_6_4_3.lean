-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:15:52.884918+00:00
-- url     : https://prove2.me/submissions/8e077d8c-4fa9-45ff-9297-60398d444c31

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_4_3`

Title: Finite odd contraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.3, p. 162, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b q : ℂ) (n : ℕ) (hn : 0 < n) (hq : q ≠ 0)
    (hL : (ch6Continuants (fun j => if j % 2 = 1 then a else b)
      (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).2.2 ≠ 0)
    (hR : (ch6Continuants (fun _ => -a * b)
      (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).2.2 ≠ 0) :
    (ch6Continuants (fun j => if j % 2 = 1 then a else b)
      (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).1.2 /
      (ch6Continuants (fun j => if j % 2 = 1 then a else b)
        (fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)) (2 * n + 1)).2.2 =
    (ch6Continuants (fun _ => -a * b)
      (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).1.2 /
      (ch6Continuants (fun _ => -a * b)
        (fun j => if j = 0 then 1 + a else a + b + q ^ j) n).2.2 := by
  let u : ℕ → ℂ := fun j => if j % 2 = 1 then a else b
  let d : ℕ → ℂ := fun j => if j = 0 ∨ j % 2 = 1 then 1 else q ^ (j / 2)
  let v : ℕ → ℂ := fun _ => -a * b
  let e : ℕ → ℂ := fun j => if j = 0 then 1 + a else a + b + q ^ j
  let L := ch6Continuants u d
  let R := ch6Continuants v e
  have h (k : ℕ) :
      (L (2*k+1)).1.2 = (R k).1.2 ∧
      (L (2*k+1)).2.2 = (R k).2.2 ∧
      (L (2*k+1)).1.1 = (R k).1.2 - a*(R k).1.1 ∧
      (L (2*k+1)).2.1 = (R k).2.2 - a*(R k).2.1 := by
    induction k with
    | zero =>
      simp [L, R, u, d, v, e, ch6Continuants]
      <;> ring
    | succ k ih =>
      have heven : (2*k+1+1) % 2 ≠ 1 := by omega
      have hodd : (2*k+1+1+1) % 2 = 1 := by omega
      have hpos : 2*k+1+1 ≠ 0 := by omega
      have hhalf : (2*k+1+1)/2 = k+1 := by omega
      have hidx : 2*(k+1)+1 = 2*k+1+1+1 := by omega
      rcases ih with ⟨hA, hB, hAp, hBp⟩
      rw [hidx]
      have hLstep : L (2*k+1+1+1) =
          (((L (2*k+1)).1.2*q^(k+1) + b*(L (2*k+1)).1.1,
            ((L (2*k+1)).1.2*q^(k+1) + b*(L (2*k+1)).1.1) + a*(L (2*k+1)).1.2),
           ((L (2*k+1)).2.2*q^(k+1) + b*(L (2*k+1)).2.1,
            ((L (2*k+1)).2.2*q^(k+1) + b*(L (2*k+1)).2.1) + a*(L (2*k+1)).2.2)) := by
        change ch6Continuants u d (2*k+1+1+1) = _
        have huE : u (2*k+1+1) = b := by
          change (if (2*k+1+1) % 2 = 1 then a else b) = b
          rw [if_neg heven]
        have huO : u (2*k+1+1+1) = a := by
          change (if (2*k+1+1+1) % 2 = 1 then a else b) = a
          rw [if_pos hodd]
        have hdE : d (2*k+1+1) = q^(k+1) := by
          change (if 2*k+1+1 = 0 ∨ (2*k+1+1) % 2 = 1 then 1 else q^((2*k+1+1)/2)) = _
          rw [if_neg (fun h => h.elim hpos heven), hhalf]
        have hdO : d (2*k+1+1+1) = 1 := by
          change (if 2*k+1+1+1 = 0 ∨ (2*k+1+1+1) % 2 = 1 then 1 else q^((2*k+1+1+1)/2)) = _
          rw [if_pos (Or.inr hodd)]
        rw [ch6Continuants, ch6Continuants]
        simp only [huE, huO, hdE, hdO, Prod.mk.injEq, one_mul, L]
        <;> (repeat' apply And.intro) <;> ring
      have hRstep : R (k+1) =
          (((R k).1.2, (a+b+q^(k+1))*(R k).1.2 + (-a*b)*(R k).1.1),
           ((R k).2.2, (a+b+q^(k+1))*(R k).2.2 + (-a*b)*(R k).2.1)) := by
        change ch6Continuants v e (k+1) = _
        rw [ch6Continuants]
        simp [v, e, R]
      rw [hLstep, hRstep]
      simp only [hA, hB, hAp, hBp]
      constructor
      · ring
      constructor
      · ring
      constructor <;> ring
  change (L (2*n+1)).1.2 / (L (2*n+1)).2.2 =
    (R n).1.2 / (R n).2.2
  rw [(h n).1, (h n).2.1]
