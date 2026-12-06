-- Prove2me | Definitions.hex_37.hex_e7.Def_SscShrinkRun
-- name    : SscShrinkRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:19.527709+00:00
-- url     : https://prove2.me/theorems/37e7eab6-97ab-5c81-a516-bd100c47d823
-- title:
--   Costs of fingerprint replay
-- statement:
--   Bound all rounds of replay by a polynomial times the small-family membership workload.

import Definitions.hex_df.hex_8d.Def_SscShrinkTask

namespace Ssc.ShrinkTask

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

theorem capacity (B : ℕ) (big : 2≤B) : 48*(B+1)≤B^12 ∧ B^6≤B^12 := by
  have k := CursorTask.roomy B big
  have l : 48≤B^6 := by omega
  have p := Nat.mul_le_mul_right (B^6) l
  have sq : B^12=B^6*B^6 := pow_add B 6 6
  rw [sq]; omega

theorem memory {m B : ℕ} (ctx : List Bool) (ell q i : ℕ) (X : Finset (Fin m)) (w : Shrink.Window m) (g : Fin m→ℕ)
    (big : 2≤B) (ctxFits : ctx.length≤B) (hm : m≤B) (he : ell≤B) (hq : q≤B) (hi : i≤m+1) :
    let H := B^12
    let params := parameters ctx ell w
    let saved := memo ctx ell q i X w
    let rc := record (write X) (ShrinkWord.window w) i
    let guest := threeWords params (write (∅:Finset (Fin m))) (DegreeScan.base m)
    let out := threeWords params [] (DegreeScan.table g)
    Fits (threeWords (cfg ctx ell q) (write X) []) H ∧ Fits (threeWords (cfg ctx ell q) rc (CursorTask.flagAt i m)) H ∧
    Fits guest H ∧ Fits out H ∧ Fits (TapeCall.wrapped guest saved) H ∧ Fits (TapeCall.wrapped out saved) H ∧ saved.length≤H := by
  intro H params saved rc guest out
  obtain ⟨cap,space⟩ := capacity B big
  change 48*(B+1)≤H at cap
  change B^6≤H at space
  have mask (T : Finset (Fin m)) : (write T).length=m := by simp [write]
  have c : (cfg ctx ell q).length≤7*B+3 := by
    simp only [cfg,CursorTask.config,DirectoryBudget.frameLength,lengthNat]; omega
  have wSize : (ShrinkWord.window w).length=3*m+1 := by rw [ShrinkWord.window,DirectoryBudget.frameLength,mask,mask]; omega
  have r : rc.length≤10*B+7 := by
    change (rawWords (write X) (ShrinkWord.window w) (natWord i)).length≤_
    rw [CursorTask.rawLength,mask,wSize,lengthNat]; omega
  have mem : saved.length≤24*B+14 := by
    change (framed (cfg ctx ell q) rc).length≤_; rw [DirectoryBudget.frameLength]; omega
  have param : params.length≤9*B+4 := by
    change (FamilyFold.layout (CursorTask.config ctx ell) (DegreeScan.env w)).length≤_
    simp only [FamilyFold.layout,CursorTask.config,DegreeScan.env,DirectoryBudget.frameLength,mask,lengthNat]; omega
  have full : (framed params saved).length≤H := by rw [DirectoryBudget.frameLength]; omega
  have degFits (v : Fin m→ℕ) : (DegreeScan.table v).length≤H := (DegreeScan.width v).trans ((DegreeScan.sizeLimit big hm).trans space)
  have baseFits : (DegreeScan.base m).length≤H := by rw [DegreeScan.initial]; exact degFits _
  have inputFits : Fits guest H := RecursiveDriver.fit3 (by omega) ((mask _).le.trans (by omega)) baseFits
  have outFits : Fits out H := RecursiveDriver.fit3 (by omega) (Nat.zero_le _) (degFits _)
  exact ⟨RecursiveDriver.fit3 (by omega) ((mask _).le.trans (by omega)) (Nat.zero_le _),
    RecursiveDriver.fit3 (by omega) (show rc.length≤H by omega) ((CursorTask.flagLength i m).trans (by omega)),
    inputFits,outFits,fitsWrapped guest saved inputFits full,fitsWrapped out saved outFits full,by omega⟩

theorem run (P : TapeTask.Program) (d : ℕ) (alu : BinaryMagnitude.Sound) : ∃e,∀{m B fee : ℕ}
    (ctx : List Bool) (F : Family m) (ell q : ℕ) (X : Finset (Fin m)),2≤B → ctx.length≤B → m≤B → ell≤B → q≤B →
    0<fee → Downward F → (∅:Finset (Fin m))∈F → CursorTask.Oracle P d B fee ctx F ell →
    let G := small F ell
    Executes (program P alu) e B (G.card*fee) (threeWords (cfg ctx ell q) (write X) [])
      (threeWords (cfg ctx ell q) (write (Shrink.output G q X)) []) := by
  obtain ⟨v,count_⟩ := DegreeScan.run P d alu
  obtain ⟨b,once⟩ := invokeRun prepCode (updateCode alu) (DegreeScan.compute P alu) v
  obtain ⟨e,many⟩ := driveRun initCode doneCode (body P alu) b
  refine ⟨12*(e+1),?_⟩
  intro m B fee ctx F ell q X big ctxSize hm he hq positive down empty oracle G
  let H := B^12
  have cap := (capacity B big).1
  change 48*(B+1)≤H at cap
  have bigH : 2≤H := by omega
  have more : B≤H := by omega
  have nonempty : (∅:Finset (Fin m))∈G := Finset.mem_filter.mpr ⟨empty,by simp⟩
  have price := Nat.mul_pos (Finset.card_pos.mpr ⟨_,nonempty⟩) positive
  let states := stateAt ctx F ell q X
  let win := Shrink.atRound G q X
  have fits (i : ℕ) (bound : i≤m+1) := memory ctx ell q i X (win i) (Shrink.degree (Shrink.pool G (win i)))
    big ctxSize hm he hq bound
  have perform (i : ℕ) (hi : i<m+1) : Executes (body P alu) b H (G.card*fee) (states i) (states (i+1)) := by
    obtain ⟨_,stateFit,guestFit,outFit,packedIn,packedOut,memoFit⟩ := fits i hi.le
    have guest := liftBase (count_ ctx F ell (win i) big ctxSize hm he positive down empty oracle) more
    have call := once (states i) _ _ (memo ctx ell q i X (win i)) bigH price stateFit guestFit outFit packedIn packedOut
      memoFit (prepared ctx F ell q X i) guest
    change Executes _ _ _ _ _ (updateState (TapeCall.wrapped (threeWords (parameters ctx ell (win i)) [] (DegreeScan.table (Shrink.degree (Shrink.pool G (win i))))) (memo ctx ell q i X (win i)))) at call
    have returned := updated ctx F ell q X i
    change updateState (TapeCall.wrapped (threeWords (parameters ctx ell (win i)) [] (DegreeScan.table (Shrink.degree (Shrink.pool G (win i))))) (memo ctx ell q i X (win i)))=states (i+1) at returned
    rw [returned] at call
    exact call
  have a := fits 0 (Nat.zero_le _)
  have z := fits (m+1) le_rfl
  have worked := many (threeWords (cfg ctx ell q) (write X) []) states (m+1) bigH (Nat.zero_lt_succ _) price
    a.1 a.2.1 z.2.1 (startAt ctx F ell q X) perform
    (fun i _ hi=>by change CursorTask.flagAt i m≠[]; simp [CursorTask.flagAt,hi])
    (by change CursorTask.flagAt (m+1) m=[]; simp [CursorTask.flagAt])
  change Executes _ _ _ _ _ (doneState (stateAt ctx F ell q X (m+1))) at worked
  rw [result] at worked
  apply rescale (e:=12)
  apply charge worked (by omega)
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (by omega)

end Ssc.ShrinkTask


