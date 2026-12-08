-- Prove2me | Definitions.hex_9c.hex_9b.Def_Prove2MeBursteinA218225
-- name    : Prove2MeBursteinA218225
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:06:40.803214+00:00
-- url     : https://prove2.me/theorems/9c9b293c-7db3-58e5-83ef-8686573d72d1
-- title:
--   The two outstanding Burstein A218225 permutation classes — definitions
-- statement:
--   A pattern occurrence is an increasing choice of positions whose values have the same pairwise order as the pattern. The two class counts exclude the specified occurrences. The series sets the degree-zero coefficient to zero and keeps the ordinary counts at positive degrees.
-- source:
--   Burstein’s A218225 conjecture, as stated in Chern, Fu and Lin, Conjecture 1.1(ii)–(iii) and §6, https://arxiv.org/html/2209.12137#S1

import Mathlib

namespace Prove2MeBursteinA218225

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {m n : ℕ} (pattern : Fin m → ℕ) (p : Perm n) : Prop :=
  ∃ σ : Fin m → Fin n, StrictMono σ ∧
    ∀ i j, (p (σ i)).val < (p (σ j)).val ↔ pattern i < pattern j

noncomputable def countX (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ Contains ![2,1,3,4] p ∧ ¬ Contains ![4,2,1,5,3] p ∧
      ¬ Contains ![2,4,1,5,3] p)).card

noncomputable def countY (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ Contains ![2,1,4,3] p ∧ ¬ Contains ![4,2,1,3,5] p ∧
      ¬ Contains ![2,4,1,3,5] p)).card

def nonemptySeries (a : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n=0 then 0 else (a n : ℤ))

def Cubic (F : PowerSeries ℤ) : Prop :=
  PowerSeries.constantCoeff F=0 ∧
    F=(1+F)*(PowerSeries.X+(1-PowerSeries.X)*F^2)

end Prove2MeBursteinA218225


