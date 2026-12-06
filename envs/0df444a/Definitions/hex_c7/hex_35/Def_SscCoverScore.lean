-- Prove2me | Definitions.hex_c7.hex_35.Def_SscCoverScore
-- name    : SscCoverScore
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:20.154781+00:00
-- url     : https://prove2.me/theorems/c735d5e5-49e1-573f-a2f0-8c278fffbcc1
-- title:
--   Feasibility and cost of a guess
-- statement:
--   Read the number of used sets and the contraction count for the guessed quotas.

import Definitions.hex_ec.hex_cc.Def_SscCoverGuess
import Definitions.hex_de.hex_b3.Def_SscCoverValidity

namespace Ssc.CoverScore

open D1 CoverGrid CoverFields

def key {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z : ℕ) (w : List Bool) := CoverBuild.key sets z (CoverGuess.table n z w)
def input {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :=
  network (CoverBuild.data sets hz (CoverGuess.table n z w)) (CoverValidity.networkScale (key sets z w))
def amount (k : List Bool) := Segments.offset (cap k) (groups k)
def accepted {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :=
  CoverValidity.valid (key sets z w)=true ∧ 0<PredicateNetwork.count CoverGate.gate (input sets hz w)

theorem amountEq {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :
    amount (key sets z w)=Finset.univ.sum (CoverBuild.data sets hz (CoverGuess.table n z w)).rowQuota := by
  rw [amount,key,CoverBuild.zkey]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

noncomputable def amountCode {b : ℕ} {x : WordCode.Store b→List Bool} (X : WordCode.WordFunction.Routine x) :
    WordCode.WordFunction.Number (fun a=>amount (x a)) :=
  GridWireWord.sumCode (f:=fun a i=>cap (x a) i) (groupCode X) (capCode (WordCode.WordFunction.lift X) (SetMask.headIndex b))

end Ssc.CoverScore


