-- Prove2me | Definitions.hex_9d.hex_92.Def_SscCoverQueryRun
-- name    : SscCoverQueryRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:40.146939+00:00
-- url     : https://prove2.me/theorems/9d921a88-8342-5110-ac7c-137b14124e5e
-- title:
--   Physical subset scans for cover queries
-- statement:
--   Compile the inclusion–exclusion scan into the finite-stack program and bound its transitions and workspace.

import Definitions.hex_e9.hex_b7.Def_SscCoverQueryTask

namespace Ssc.CoverQueryTask

open D1 WordCode WordFunction WordRecords TapeTask CoverCountTape

theorem finishCorrect {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ)
    (identity : W.powerset.sum (term sets J r)=((solutions sets W J r).card:ℤ)) :
    finishState (AssignmentTask.state (framed (context sets) (request W J r)) W.card (2^W.card)
      (encode _ (total sets W J r (2^W.card))) [])=
      threeWords (context sets) [decide (0<(solutions sets W J r).card)] [] := by
  simp only [finishState,AssignmentTask.state,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,
    (split ..).1,(split ..).2,countedAnswer sets W J r identity]

theorem frames {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r B : ℕ)
    (wide : 2*W.card+1+(m+1)≤B) (combined : (framed (context sets) (request W J r)).length≤B) :
    (∀j≤2^W.card,2*W.card+1+(encode _ (total sets W J r j)).length≤B) ∧
    (∀j,Resources.Fits (AssignmentTask.state (framed (context sets) (request W J r)) W.card j
      (encode _ (total sets W J r j)) []) B) ∧ Resources.Fits (threeWords (context sets) (request W J r) []) B := by
  have residue (j : ℕ) : (encode _ (total sets W J r j)).length=m+1 := by simp [CoverCountTape.encode,TapeCodec.residue]
  constructor
  · intro j _; rwa [residue]
  constructor
  · intro j
    apply RecursiveDriver.fit3 combined _ (Nat.zero_le _)
    change (framed (AssignmentTask.cursor W.card j) (encode _ _)).length≤B
    rwa [DirectoryBudget.frameLength,AssignmentTask.cursor,ChunkChoice.width,residue]
  · rw [DirectoryBudget.frameLength] at combined
    apply RecursiveDriver.fit3 (by omega) (by omega) (Nat.zero_le _)

theorem verified (alu : BinaryMagnitude.Sound) : ∃d,∀ {n m : ℕ} (sets : Fin m→Finset (Fin n))
    (W : Finset (Fin n)) (J : Finset (Fin m)) (r B : ℕ),
    2≤B → 2*W.card+1+(m+1)≤B → (framed (context sets) (request W J r)).length≤B →
    W.powerset.sum (term sets J r)=((solutions sets W J r).card:ℤ) →
    Executes (program alu) d B (2^W.card) (threeWords (context sets) (request W J r) [])
      (threeWords (context sets) [decide (0<(solutions sets W J r).card)] []) := by
  let P := transform beginCode
  let Q := AssignmentTask.run (foldCode alu)
  let R := transform (finishCode alu)
  obtain ⟨a,begin_⟩ := transformRun beginCode
  obtain ⟨b,scan⟩ := AssignmentTask.scanRun (foldCode alu)
  obtain ⟨c,finish⟩ := transformRun (finishCode alu)
  obtain ⟨e,second⟩ := sequenceRun Q R b c
  obtain ⟨d,first⟩ := sequenceRun P (TapeTask.sequence Q R) a e
  refine ⟨d+2,?_⟩
  intro n m sets W J r B big width_ joined exact_
  let ctx := framed (context sets) (request W J r)
  let acc := fun j=>encode _ (total sets W J r j)
  have ⟨cap,fit,rawFit⟩ := frames sets W J r B width_ joined
  have beginRun := begin_ B _ big rawFit
  rw [beginCorrect] at beginRun
  have scanRun := scan ctx W.card B acc big joined cap (fun j hj=>foldCorrect alu sets W J r j hj)
  have close := finish B _ big (fit (2^W.card))
  rw [finishCorrect sets W J r exact_] at close
  have end_ := second big (fit 0) (fit (2^W.card)) scanRun close
  obtain ⟨t,clock,exec⟩ := first big rawFit (fit 0) beginRun end_
  have grow : B^d*(1+(2^W.card+1))≤B^(d+2)*2^W.card := by
    have base : 4≤B^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left big _)
    have count := Nat.two_pow_pos W.card
    calc _ ≤ B^d*(4*2^W.card) := Nat.mul_le_mul_left _ (by omega)
         _ = (B^d*4)*2^W.card := by ring
         _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ base)
  exact ⟨t,clock.trans grow,StackCode.Workflow.widen _ exec (Nat.pow_le_pow_right (by omega) (by omega : d≤d+2))⟩

end Ssc.CoverQueryTask


