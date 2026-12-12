-- Prove2me | solution 1 for OV99.evalPoly_addTerm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:55:11.184765+00:00
-- url     : https://prove2.me/submissions/5617dc91-411e-4b15-aada-daa4a0e28ee4

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_46.hex_76.Thm_OV99_cmpMono_eq

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (c : Int) (m : Mono) (p : Poly) :
    evalPoly env (addTerm c m p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
    unfold addTerm
    split
    · rename_i hc; subst hc; simp [evalPoly]
    · simp [evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    unfold addTerm
    split
    · rename_i hc; subst hc; simp [evalPoly]
    · dsimp only
      cases hcmp : cmpMono m m' with
      | lt => simp [evalPoly]
      | gt =>
        simp only [evalPoly, ih]; omega
      | eq =>
        have hmeq : m = m' := cmpMono_eq hcmp
        subst hmeq
        dsimp only
        split
        · rename_i hs0
          simp only [evalPoly]
          have hmul : (c + c') * evalMono env m = 0 := by rw [hs0, Int.zero_mul]
          rw [Int.add_mul] at hmul
          omega
        · simp only [evalPoly, Int.add_mul]
          omega
