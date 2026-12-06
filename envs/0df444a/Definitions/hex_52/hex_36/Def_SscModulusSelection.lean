-- Prove2me | Definitions.hex_52.hex_36.Def_SscModulusSelection
-- name    : SscModulusSelection
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:48.043968+00:00
-- url     : https://prove2.me/theorems/52369f64-2c73-5118-9f87-4a478d2ef756
-- title:
--   Nested factor and modulus search
-- statement:
--   A finite predicate searches for a factor pair, and an outer search selects the first modulus for which the predicate finds none.

import Definitions.hex_1e.hex_12.Def_SscSplitSearch
import Definitions.hex_40.hex_18.Def_SscWordSearch

namespace Ssc.D1.ModulusSelection

open WordCode WordCode.WordProcedure WordCode.WordSearch

def pairTest : Test 24 where
  op := SplitSearch.predicate
  truth := SplitSearch.existsSplit
  correct _ := rfl

def irreducible (x fuel : List Bool) := !((scan pairTest.truth x fuel.length (List.replicate x.length false) []).headD false)

def accepts : Command 3 39 := sequence [
  call (findWord pairTest) 2 ![0,1,0],branchOn 2 (bitAt 2 true) (bitAt 2 false)]

def irreducibleTest : Test 42 where
  op := operation accepts (Fin.castAddEmb 1) 2 (fun s=>[irreducible (s 0) (s 1)]) (by
    intro s
    let b := (scan pairTest.truth (s 0) (s 1).length (List.replicate (s 0).length false) []).headD false
    change (accepts.eval s) 2=[!b]
    simp only [accepts,seq_cons,seq_nil,branch_eval,call_eval,bitAt_eval,Function.update_self]
    change ((if b then _ else _) : Store 3) 2=[!b]
    cases b <;> simp)
  truth := irreducible
  correct _ := rfl

def selectWord (width fuel : List Bool) := (scan irreducible fuel fuel.length (List.replicate width.length false) []).tail

def selectProgram : Command 3 57 := sequence [call (findWord irreducibleTest) 2 ![0,1,1],tailAt 2]

def selector : Operation 60 2 := operation selectProgram (Fin.castAddEmb 1) 2 (fun s=>selectWord (s 0) (s 1)) (by
  intro s; rfl)

end Ssc.D1.ModulusSelection


