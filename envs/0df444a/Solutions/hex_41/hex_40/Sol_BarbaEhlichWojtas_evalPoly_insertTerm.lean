-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_insertTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:49:53.555871+00:00
-- url     : https://prove2.me/submissions/adbce5f1-aa55-4d3c-aca5-a6713fbce6bd

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_4c.hex_b3.Thm_BarbaEhlichWojtas_cmpMon_eq
import Theorems.hex_25.hex_17.Thm_BarbaEhlichWojtas_zEval_of_zIsZero
import Theorems.hex_e0.hex_5a.Thm_BarbaEhlichWojtas_zEval_zAdd
import Theorems.hex_c0.hex_8a.Thm_BarbaEhlichWojtas_zEval_zNorm

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (m : Mon) (c : ZPair) (q : Poly) :
    evalPoly env (insertTerm m c q) = zEval c * evalMon env m + evalPoly env q := by
  induction q with
  | nil =>
    simp only [insertTerm]
    split
    · rename_i hz
      simp [evalPoly, zEval_of_zIsZero hz]
    · simp [evalPoly, zEval_zNorm]
  | cons hd qs ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [insertTerm]
    cases hcmp : cmpMon m m2 <;> simp only []
    · split
      · rename_i hz
        simp [evalPoly, zEval_of_zIsZero hz]
      · simp [evalPoly, zEval_zNorm]
    · have hm : m = m2 := cmpMon_eq hcmp
      rw [hm]
      split
      · rename_i hz
        have hs0 : zEval c + zEval c2 = 0 := by
          have h1 := zEval_of_zIsZero hz
          rw [zEval_zNorm, zEval_zAdd] at h1
          exact h1
        have hpair : zEval c * evalMon env m2 + zEval c2 * evalMon env m2 = 0 := by
          rw [← Int.add_mul, hs0, Int.zero_mul]
        simp only [evalPoly]
        omega
      · simp only [evalPoly, zEval_zNorm, zEval_zAdd, Int.add_mul]
        omega
    · simp only [evalPoly, ih]
      omega
