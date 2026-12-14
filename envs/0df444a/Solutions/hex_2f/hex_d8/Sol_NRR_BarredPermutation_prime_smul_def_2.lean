-- Prove2me | solution 2 for NRR.BarredPermutation.prime_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:23:00.684513+00:00
-- url     : https://prove2.me/submissions/3ba20731-ee35-475d-a9e9-7087cff10511

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
theorem solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (c : BarredPermutation p) :
    g • c = c.relabel (PrimeSymmetry.toPerm hp g) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold c.relabel; try unfold PrimeSymmetry.toPerm; first | rfl | simp_all | ring | omega | grind | aesop)
