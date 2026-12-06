-- Prove2me | Definitions.hex_d6.hex_be.Def_SscCoverStream
-- name    : SscCoverStream
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:45.174966+00:00
-- url     : https://prove2.me/theorems/d6be1fa0-cdc8-5a5e-b6e9-cbea7073416f
-- title:
--   Canonical sparse Set Cover instances
-- statement:
--   Define the input, canonical family, and the stream of retained subfamilies.

import Definitions.hex_39.hex_db.Def_SscCanonicalRun
import Definitions.hex_ae.hex_4e.Def_SscSparseRun

namespace Ssc.CoverStream

open D1 WordCode WordFunction WordRecords TapeTask CoverQueryTask

def family {n m : ℕ} (sets : Fin m→Finset (Fin n)) : Family m := Finset.univ.filter (fun S=>CoverOracle.member sets S)

theorem passes {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) :
    decide (S∈family sets)=CoverOracle.member sets S := by
  apply Bool.eq_iff_iff.mpr
  simp [family]

def instances {n m : ℕ} (sets : Fin m→Finset (Fin n)) (ell q : ℕ) :=
  let G := small (family sets) ell
  (FamilyCursor.stream G).map (Shrink.output G q)

def config {n m : ℕ} (sets : Fin m→Finset (Fin n)) (ell q : ℕ) (env : List Bool) :=
  let ctx := context sets
  FamilyFold.layout (CursorTask.config ctx ell) (SparseFold.shared (ShrinkTask.cfg ctx ell q) env)

theorem unionBound {n m k ell : ℕ} (sets : Fin m→Finset (Fin n)) (T : Finset (Fin m))
    (size : T.card≤ell) (arity : ∀j,(sets j).card≤k) : (covered sets T).card≤k*ell := calc
  _ ≤ T.sum (fun j=>(sets j).card) := Finset.card_biUnion_le
  _ ≤ T.sum (fun _=>k) := Finset.sum_le_sum (fun j _=>arity j)
  _ = k*T.card := by simp [Nat.mul_comm]
  _ ≤ _ := Nat.mul_le_mul_left _ size

end Ssc.CoverStream


