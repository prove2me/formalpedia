-- Prove2me | Definitions.hex_71.hex_e9.Def_SscCoverQuerySize
-- name    : SscCoverQuerySize
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:20.796989+00:00
-- url     : https://prove2.me/theorems/71e9c370-dc55-5c1e-a1ce-c198c2b8b0e3
-- title:
--   Input-size bounds for cover queries
-- statement:
--   Bound every persistent word polynomially and isolate the single exponential factor in the window cardinality.

import Definitions.hex_9d.hex_92.Def_SscCoverQueryRun
import Definitions.hex_5b.hex_32.Def_SscTapeLoops

namespace Ssc.CoverQueryTask

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask CoverMasks CoverCountTape

def rowBound (B : ℕ) := B*(2*B+1)
def tripleBound (B : ℕ) := 3*(2*B+1)
def bound (B : ℕ) := 2*tripleBound (rowBound B)+tripleBound B+4*B+4

theorem estimate : ∃a,∀B,2≤B → bound B≤B^a := by
  let N := Bound.size
  let two := Bound.const 2
  let one := Bound.const 1
  let three := Bound.const 3
  let four := Bound.const 4
  let tag := fun (x : Bound)=>Bound.add (.mul two x) one
  let trip := fun (x : Bound)=>Bound.mul three (tag x)
  let row := Bound.mul N (tag N)
  let goal := Bound.add (.add (.add (.mul two (trip row)) (trip N)) (.mul four N)) four
  obtain ⟨a,cap⟩ := goal.power
  exact ⟨a,fun B big=>by simpa only [goal,row,trip,tag,N,one,two,three,four,bound,rowBound,tripleBound,Bound.eval] using cap B big⟩

theorem matrixSize {n m : ℕ} (sets : Fin m→Finset (Fin n)) {B : ℕ} (hn : n≤B) (hm : m≤B) :
    (matrix sets).length≤rowBound B := by
  have sz (j : Fin m) : (write (sets j)).length≤B := by simpa [write] using hn
  exact (DirectoryBudget.array _ B sz).trans (Nat.mul_le_mul_right _ hm)

theorem rawSize (x y z : List Bool) {B : ℕ} (hx : x.length≤B) (hy : y.length≤B) (hz : z.length≤B) :
    (rawWords x y z).length≤tripleBound B := DirectoryBudget.array (threeWords x y z) B (D1.RecursiveDriver.fit3 hx hy hz)

theorem ctxSize {n m : ℕ} (sets : Fin m→Finset (Fin n)) {B : ℕ} (hn : n≤B) (hm : m≤B) :
    (context sets).length≤tripleBound (rowBound B) := by
  have bigger : B≤rowBound B := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  exact rawSize _ _ _ ((lengthNat n).le.trans (hn.trans bigger)) ((lengthNat m).le.trans (hm.trans bigger)) (matrixSize sets hn hm)

theorem querySize {n m : ℕ} (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) {B : ℕ} (hn : n≤B) (hm : m≤B) (hr : r≤B) :
    (request W J r).length≤tripleBound B := by
  exact rawSize _ _ _ (by simpa [write] using hn) (by simpa [write] using hm) ((lengthNat r).le.trans hr)

theorem ready (alu : BinaryMagnitude.Sound) : ∃d,∀ {n m : ℕ} (sets : Fin m→Finset (Fin n))
    (W : Finset (Fin n)) (J : Finset (Fin m)) (r B : ℕ),
    2≤B → n≤B → m≤B → r≤B → W.powerset.sum (term sets J r)=((solutions sets W J r).card:ℤ) →
    Executes (program alu) d B (2^W.card) (threeWords (context sets) (request W J r) [])
      (threeWords (context sets) [decide (0<(solutions sets W J r).card)] []) := by
  obtain ⟨d,exec⟩ := verified alu
  obtain ⟨e,cap⟩ := estimate
  refine ⟨e*d,?_⟩
  intro n m sets W J r B big hn hm hr identity
  have ceiling := cap B big
  have wc := (card_finset_fin_le W).trans hn
  have ctx := ctxSize sets hn hm
  have q := querySize W J r hn hm hr
  unfold bound at ceiling
  apply rescale (e:=e)
  apply exec _ _ _ _ _ (by omega) (by omega) _ identity
  rw [DirectoryBudget.frameLength]; omega

end Ssc.CoverQueryTask


