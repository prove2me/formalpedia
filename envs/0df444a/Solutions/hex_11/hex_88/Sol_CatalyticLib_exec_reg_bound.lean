-- Prove2me | solution 1 for CatalyticLib.exec_reg_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:16:42.899106+00:00
-- url     : https://prove2.me/submissions/8875ff62-6504-4d0c-969e-b49fedf8a35d

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

open CatalyticLib CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticLibSol
variable {R : ℕ} {x : List Bool} {w : ℕ}
theorem setReg_bound (s : St R) (r0 : Fin R) (v : ℕ) (hv : v < 2 ^ w)
    (hs : ∀ r, s.reg r < 2 ^ w) : ∀ r, (setReg s r0 v).reg r < 2 ^ w := by
  intro r
  simp only [setReg, Function.update_apply]
  split
  · exact hv
  · exact hs r

/-- Every operation keeps all registers below `2 ^ w`. -/
theorem opBound (o : Op R) {s : St R} (hs : ∀ r, s.reg r < 2 ^ w) :
    ∀ r, (Op.sem x w o s).reg r < 2 ^ w := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  cases o with
  | inc r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | dec r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | clr r => exact setReg_bound _ _ _ hp hs
  | mov r t => exact setReg_bound _ _ _ (hs t) hs
  | add r t => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | sub r t => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | shl r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | shr r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hs r)) hs
  | inL => exact hs
  | inR => exact hs
  | catL => exact hs
  | catR => exact hs
  | catW b => exact hs
  | emit b => exact hs

end CatalyticLibSol

open CatalyticLibSol in
theorem solution {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    (∀ r, s.reg r < 2 ^ w) → ∀ r, s'.reg r < 2 ^ w := by
  induction h with
  | skip s => exact id
  | op o s => exact fun hs => opBound o hs
  | seq _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => exact id
  | loopT _ _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
