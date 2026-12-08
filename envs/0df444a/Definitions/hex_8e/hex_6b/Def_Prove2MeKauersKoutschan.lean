-- Prove2me | Definitions.hex_8e.hex_6b.Def_Prove2MeKauersKoutschan
-- name    : Prove2MeKauersKoutschan
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:14.574175+00:00
-- url     : https://prove2.me/theorems/8e6b451b-e226-5212-ae42-858c35f33dc9
-- title:
--   Both recurrences for permutations avoiding a two-position rise of two — definitions
-- statement:
--   A rise uses the entries in increasing position order and compares their actual numerical values. Each row of the original table lists coefficients in ascending polynomial degree. The two rational recurrences encode the published factorization.
-- source:
--   Kauers and Koutschan, Conjecture 10 in §6, and Spahn–Zeilberger Challenge 1, https://arxiv.org/abs/2202.07966

import Mathlib

namespace Prove2MeKauersKoutschan

open scoped BigOperators

def Allowed {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val=i.val+2 → (p j).val ≠ (p i).val+2

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => Allowed p)).card

def coefficients : List (List ℤ) := [
  [0, 262711, 1387742, -824875, -1855253, -111530, 680983, 364242, 84992, 10332, 640, 16],
  [0, -1050844, -9705192, -7414683, 3536494, 6459004, 3326393, 903534, 144684, 13756, 720, 16],
  [3492344, -2212342, -8507169, -11544227, -12034116, -8216995, -3442049, -890050, -142300, -13660, -720, -16],
  [19817984, 45323852, 825228, -57004661, -57059306, -28077270, -8398637, -1631510, -207980, -16828, -784, -16],
  [9586160, 6680237, -13772613, -27689586, -22162455, -9855085, -2629562, -427656, -41332, -2176, -48],
  [22192864, 44710768, -2924668, -52385912, -45161616, -18784740, -4549208, -674256, -60400, -3008, -64],
  [557152, -2032472, -2937392, -1594200, -517688, -122032, -19856, -1792, -64],
  [3786960, 7105324, -1191064, -8059160, -5938996, -2073752, -402736, -44528, -2624, -64],
  [-598208, -943004, 414196, 1213772, 728648, 203584, 29616, 2176, 64]]

def coefficient (i : Fin 9) (n : ℤ) : ℤ :=
  (coefficients.getD i.val []).foldr (fun a value => a+n*value) 0

noncomputable def b (n : ℕ) : ℚ :=
  (count (n+3) : ℚ)+count (n+2)+
    ((n+4 : ℕ)*(count (n+1) : ℚ)+((n : ℚ)-1)*count n)/2

noncomputable def c (n : ℕ) : ℚ :=
  b (n+4)+(((n : ℚ)+4)*b (n+2)-b (n+1)+(1-(n : ℚ))*b n)/2

end Prove2MeKauersKoutschan


