-- Prove2me | Definitions.hex_58.hex_46.Def_SscFrameUpdates
-- name    : SscFrameUpdates
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:10.523116+00:00
-- url     : https://prove2.me/theorems/58468a04-1b2c-5b87-a5f2-f6776ab3e2a0
-- title:
--   Frame changes at phase boundaries
-- statement:
--   Prove that the physical field edits realize all of the traversal's typed phase transitions.

import Definitions.hex_0f.hex_ae.Def_SscNodeFrame

namespace Ssc.D1.FrameUpdates

open WordCode WordFunction NodeStore NodeFrame
variable (N : Node) (t j g : ℕ) (rows pairs total q xs prod : Word)

theorem beginRows : update (initial N) [(0,natWord 1)]=
    row N 0 [] := by
  funext i; fin_cases i <;> rfl

theorem beginSamples : update (row N t rows) [(0,natWord 2),(5,natWord 0),(7,[])]=
    sample N t 0 rows [] := by
  funext i; fin_cases i <;> rfl

theorem recordRow (rows' : Word) : update (sample N t j rows pairs) [(0,natWord 1),(4,natWord (t+1)),(5,natWord 0),(6,rows'),(7,[])]=
    row N (t+1) rows' := by
  funext i; fin_cases i <;> rfl

theorem beginModes (base tasks : Word) : update (sample N t j rows pairs) [(0,natWord 3),(8,base),(9,tasks)]=
    modes N t j rows pairs base tasks := by
  funext i; fin_cases i <;> rfl

theorem skipSample (pairs' : Word) : update (sample N t j rows pairs) [(0,natWord 2),(5,natWord (j+1)),(7,pairs')]=
    sample N t (j+1) rows pairs' := by
  funext i; fin_cases i <;> rfl

theorem recordSample (pairs' : Word) : update (modes N t j rows pairs total q) [(0,natWord 2),(5,natWord (j+1)),(7,pairs'),(8,[]),(9,[])]=
    sample N t (j+1) rows pairs' := by
  funext i; fin_cases i <;> rfl

theorem extendMode (rest : Word) : update (modes N t j rows pairs total q) [(0,natWord 3),(9,rest)]=
    modes N t j rows pairs total rest := by
  funext i; fin_cases i <;> rfl

theorem beginGroups (rest digits seed : Word) : update (modes N t j rows pairs total q) [(0,natWord 4),(9,rest),(10,digits),(11,natWord 0),(12,seed)]=
    groups N t j rows pairs total rest digits 0 seed := by
  funext i; fin_cases i <;> rfl

theorem nextGroup : update (groups N t j rows pairs total q xs g prod) [(0,natWord 4),(11,natWord (g+1))]=
    groups N t j rows pairs total q xs (g+1) prod := by
  funext i; fin_cases i <;> rfl

theorem received (prod' : Word) : update (groups N t j rows pairs total q xs g prod) [(12,prod')]=
    groups N t j rows pairs total q xs g prod' := by
  funext i; fin_cases i <;> rfl

theorem recordMode (sum : Word) : update (groups N t j rows pairs total q xs g prod) [(0,natWord 3),(8,sum),(10,[]),(11,natWord 0),(12,[])]=
    modes N t j rows pairs sum q := by
  funext i; fin_cases i <;> rfl

end Ssc.D1.FrameUpdates


