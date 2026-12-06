-- Prove2me | Definitions.hex_c3.hex_93.Def_SscCursorCost
-- name    : SscCursorCost
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:54.051581+00:00
-- url     : https://prove2.me/theorems/c393e4f8-78dd-5638-b8e1-7564bd00d3a7
-- title:
--   Cost of one successor
-- statement:
--   One advance takes polynomial overhead times the membership cost and polynomial space.

import Definitions.hex_7d.hex_bd.Def_SscCursorTask

namespace Ssc.CursorTask

open D1 WordCode WordFunction WordRecords Resources SetMask CursorWord TapeTask CoverTests

theorem choiceLength (ok : ℕ→Bool) (t : ℕ) : (opt (FamilyCursor.first ok t)).length≤t := by
  have spec := FamilyCursor.firstSpec ok t
  cases h : FamilyCursor.first ok t with
  | none => exact Nat.zero_le _
  | some j =>
    rw [h] at spec
    have lt := spec.1
    simpa only [opt,lengthNat] using Nat.succ_le_of_lt lt

theorem flagLength (i m : ℕ) : (flagAt i m).length≤1 := by unfold flagAt; split <;> decide

theorem rawLength (u v w : List Bool) : (rawWords u v w).length=2*u.length+2*v.length+2*w.length+3 := by
  change (framed u (framed v (framed w []))).length=_
  simp only [DirectoryBudget.frameLength,List.length_nil]; omega

theorem roomy (B : ℕ) (big : 2≤B) : 16*(B+1)≤B^6 := by
  have t : 32≤B^5 := (by decide : 32≤2^5).trans (Nat.pow_le_pow_left big _)
  have x := Nat.mul_le_mul_right B t
  rw [pow_succ]; omega

theorem sizes {m B H : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ)
    (ctxSize : ctx.length≤B) (univSize : m≤B) (limit : ell≤B) (inside : i≤m+1) (capacity : 16*(B+1)≤H) :
    Fits (threeWords (config ctx ell) (write S) []) H ∧ Fits (node ctx F ell S i) H ∧
    Fits (input ctx ell S i) H ∧ Fits (answer ctx F ell S i) H ∧
    (carry F ell S i).length≤H ∧ Fits (TapeCall.wrapped (input ctx ell S i) (carry F ell S i)) H ∧
    Fits (TapeCall.wrapped (answer ctx F ell S i) (carry F ell S i)) H := by
  have mask (T : Finset (Fin m)) : (write T).length=m := by simp [write]
  have configSize : (config ctx ell).length≤3*B+1 := by rw [config,DirectoryBudget.frameLength,lengthNat]; omega
  have rc : (record F ell S i).length≤6*B+7 := by
    rw [record,scratch,rawLength,mask,lengthNat]; have := choiceLength (active F ell S) i; omega
  have saved : (carry F ell S i).length≤8*B+8 := by rw [carry,DirectoryBudget.frameLength,lengthNat]; omega
  have together : (framed ctx (carry F ell S i)).length≤H := by rw [DirectoryBudget.frameLength]; omega
  have fit : Fits (input ctx ell S i) H := RecursiveDriver.fit3 (by omega) ((mask _).le.trans (by omega)) (Nat.zero_le _)
  have out : Fits (answer ctx F ell S i) H := RecursiveDriver.fit3 (by omega) (by change 1≤H; omega) (Nat.zero_le _)
  exact ⟨RecursiveDriver.fit3 (by omega) ((mask _).le.trans (by omega)) (Nat.zero_le _),
    RecursiveDriver.fit3 (by omega) (by omega) ((flagLength i m).trans (by omega)),
    fit,out,by omega,fitsWrapped _ _ fit together,fitsWrapped _ _ out together⟩

/-- On all small masks, the callee decides membership in the *original* family. -/
abbrev Oracle {m : ℕ} (P : TapeTask.Program) (d B fee : ℕ) (ctx : List Bool) (F : Family m) (ell : ℕ) :=
  ∀T : Finset (Fin m),T.card≤ell →
    Executes P d B fee (threeWords ctx (write T) []) (threeWords ctx [decide (T∈F)] [])

theorem run (P : TapeTask.Program) (d : ℕ) : ∃e,∀{m B fee : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ)
    (S : Finset (Fin m)),2≤B → ctx.length≤B → m≤B → ell≤B → 0<fee → Oracle P d B fee ctx F ell →
    Executes (program P) e B fee (threeWords (config ctx ell) (write S) [])
      (threeWords (config ctx ell) (packOpt (FamilyCursor.next (small F ell) S)) []) := by
  obtain ⟨a,called⟩ := invokeRun askCode takeCode P d
  obtain ⟨e,looped⟩ := driveRun firstCode doneCode (stepper P) a
  refine ⟨6*(e+1),?_⟩
  intro m B fee ctx F ell S big ctxSize univSize limit positive oracle
  let H := B^6
  have cap : 16*(B+1)≤H := roomy B big
  have wide : B≤H := by omega
  have bigH := big.trans wide
  let states := node ctx F ell S
  have room (i : ℕ) (hi : i≤m+1) := sizes ctx F ell S i ctxSize univSize limit hi cap
  have step (i : ℕ) (hi : i<m+1) : Executes (stepper P) a H fee (states i) (states (i+1)) := by
    obtain ⟨_,sFit,xFit,yFit,memFit,wFit,zFit⟩ := room i hi.le
    have guest := liftBase (oracle (candidate ell S i) (smallCandidate ..)) wide
    have op := called (states i) (input ctx ell S i) (answer ctx F ell S i) (carry F ell S i) bigH positive
      sFit xFit yFit wFit zFit memFit (ask ctx F ell S i) guest
    rw [take] at op
    exact op
  have start := room 0 (Nat.zero_le _)
  have all_ := looped (threeWords (config ctx ell) (write S) []) states (m+1) bigH (Nat.zero_lt_succ _) positive
    start.1 start.2.1 (room (m+1) le_rfl).2.1 (initial ctx F ell S) step
    (fun i _ hi=>by change flagAt i m≠[]; simp [flagAt,hi])
    (by change flagAt (m+1) m=[]; simp [flagAt])
  change Executes _ _ _ _ _ (doneState (node ctx F ell S (m+1))) at all_
  rw [finalState] at all_
  apply rescale (e:=6)
  apply charge all_ (by omega)
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (by omega)

end Ssc.CursorTask


