-- Prove2me | Definitions.hex_8e.hex_dd.Def_Prove2MeDistanceGraphGap7
-- name    : Prove2MeDistanceGraphGap7
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:23:20.690392+00:00
-- url     : https://prove2.me/theorems/8eddd3f3-221a-5dca-9dda-d1d33c3447c1
-- title:
--   Exact independence densities for integer distance graphs of gap 7 — definitions
-- statement:
--   The integer density counts points in symmetric integral intervals and takes the limit superior. The circle value maximizes the least of the listed distances to the nearest integer over one period. The rational table uses the stated small cases and otherwise selects by the residue of k.
-- source:
--   Carraher, Galvin, Hartke, Radcliffe and Stolee, Conjecture 39 in the arXiv preprint, https://arxiv.org/pdf/1401.7183#page=34

import Mathlib

namespace Prove2MeDistanceGraphGap7

noncomputable def upperDensity (A : Set ℤ) : ℝ := by
  classical
  exact Filter.limsup (fun n : ℕ =>
    (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (· ∈ A)).card : ℝ) / (2*(n : ℝ)+1))
    Filter.atTop

def Avoids (k s : ℕ) (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ d ∈ ({1,k,k+s} : Finset ℕ), x+(d : ℤ) ∉ A

noncomputable def packing (k s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ A : Set ℤ, Avoids k s A ∧ upperDensity A = r}

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

noncomputable def circle (k s : ℕ) : ℝ :=
  sSup ((fun t : ℝ => min (phaseDistance t)
    (min (phaseDistance ((k : ℝ)*t)) (phaseDistance (((k+s : ℕ) : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)
noncomputable def densityFormula (k : ℕ) : ℝ :=
  match k with
  | 2 => 3/10
  | 3 => 5/13
  | 4 => 2/5
  | 5 => 6/17
  | 6 => 3/7
  | 7 => 1/3
  | 9 => 2/5
  | 11 => 5/12
  | 14 => 2/5
  | 16 => 7/17
  | 18 => 8/19
  | 23 => 5/12
  | 25 => 11/26
  | 32 => 14/33
  | _ => match k % 9 with
    | 0 => let p : ℝ := ((k : ℝ)+8); (4*p-5)/(9*p)
    | 1 => 4/9
    | 2 => let p : ℝ := ((k : ℝ)+8); (4*p-4)/(9*p)
    | 3 => let p : ℝ := (2*(k : ℝ)+7); (4*p-7)/(9*p)
    | 4 => let p : ℝ := ((k : ℝ)+8); (4*p-3)/(9*p)
    | 5 => let p : ℝ := ((k : ℝ)+8); (4*p-7)/(9*p)
    | 6 => let p : ℝ := ((k : ℝ)+8); (4*p-2)/(9*p)
    | 7 => let p : ℝ := ((k : ℝ)+8); (4*p-6)/(9*p)
    | _ => let p : ℝ := ((k : ℝ)+8); (4*p-1)/(9*p)

end Prove2MeDistanceGraphGap7


