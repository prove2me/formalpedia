-- Prove2me | Definitions.hex_39.hex_db.Def_SscCanonicalRun
-- name    : SscCanonicalRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:08.038259+00:00
-- url     : https://prove2.me/theorems/39dbf2f1-b0a6-59b2-9436-81e0f2b629a3
-- title:
--   Transition count for canonical membership
-- statement:
--   Prove the complete physical program uses polynomial space and time proportional to the exponential of the union size.

import Definitions.hex_c0.hex_e0.Def_SscCanonicalSpace

namespace Ssc.CanonicalTask

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverMasks CoverTests CoverQueryTask CoverCountTape

def CorrectCounts {n m : ℕ} (sets : Fin m→Finset (Fin n)) := ∀(W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ),
  W.powerset.sum (term sets J r)=((solutions sets W J r).card:ℤ)

theorem stepCost (alu : BinaryMagnitude.Sound) : ∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n))
    (S : Finset (Fin m)) (B H z : ℕ),2≤B → n≤B → m≤B → envelope B≤H → z<count S sets → CorrectCounts sets →
    Executes (body alu) d H (2^(covered sets S).card) (machinePoint sets S z) (machinePoint sets S (z+1)) := by
  obtain ⟨w,qrun⟩ := ready alu
  obtain ⟨v,keep⟩ := TapeCall.shieldRun (program alu) w
  obtain ⟨a,prep⟩ := transformRun prepareCode
  obtain ⟨b,post⟩ := transformRun followCode
  obtain ⟨c,after⟩ := sequenceRun (TapeCall.shield (program alu)) (transform followCode) v b
  obtain ⟨d,total_⟩ := sequenceRun (transform prepareCode) (TapeTask.sequence (TapeCall.shield (program alu)) (transform followCode)) a c
  refine ⟨d+2,?_⟩
  intro n m sets S B H z big hn hm cap inside identity
  let q := atNumber sets S z
  have HH : 2≤H := by unfold envelope at cap; omega
  have HB : B+1≤H := by unfold envelope at cap; omega
  obtain ⟨_,stateFit,inputFit,outFit,memoFit,savedIn,savedOut⟩ := room sets S z B H big hn hm cap inside.le
  have info := within sets S z
  have bound := Nat.pow_le_pow_right (by decide : 1≤2) (Finset.card_le_card info.1)
  have guest := qrun sets q.window q.allowed q.quota H HH (by omega) (by omega) (info.2.trans (by omega)) (identity ..)
  have invoke := keep (guestInput sets S z) (guestOutput sets S z) (memo sets S z) HH savedIn inputFit outFit memoFit guest
  have op := prep H _ HH stateFit
  rw [asked] at op
  have back := post H _ HH savedOut
  rw [delivered] at back
  have val := total_ HH stateFit savedIn op (after HH savedIn savedOut invoke back)
  apply charge val (by omega)
  have raised : 4≤H^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left HH _)
  have bigEnough := Nat.mul_le_mul_right (2^(covered sets S).card) raised
  have pos := Nat.two_pow_pos (covered sets S).card
  change 1+(2^(atNumber sets S z).window.card+1)≤H^2*2^(covered sets S).card
  omega

theorem firstState {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) :
    initialState (threeWords (context sets) (write S) [])=machinePoint sets S 0 := by
  simp [initialState,machinePoint,point,bad,count,marker,threeWords]

theorem endPoint {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (agree : TestsAgree sets) :
    acceptState (machinePoint sets S (count S sets))=threeWords (context sets) [CoverOracle.member sets S] [] := by
  simp only [acceptState,machinePoint,point,savedState,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,
    atTwo,BinaryMagnitude.top,List.headD_cons,memberBool sets agree S]

theorem membership (alu : BinaryMagnitude.Sound) : ∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n))
    (S : Finset (Fin m)) (B : ℕ),2≤B → n≤B → m≤B → CorrectCounts sets → TestsAgree sets →
    Executes (test alu) d B (2^(covered sets S).card) (threeWords (context sets) (write S) [])
      (threeWords (context sets) [CoverOracle.member sets S] []) := by
  obtain ⟨e,fit⟩ := envelopePower
  obtain ⟨h,step⟩ := stepCost alu
  obtain ⟨a,init⟩ := transformRun initialStateCode
  obtain ⟨b,end_⟩ := transformRun acceptCode
  obtain ⟨c,after⟩ := sequenceRun (TapeTask.loop (body alu)) (transform acceptCode) (h+1) b
  obtain ⟨d,all_⟩ := sequenceRun (transform initialStateCode) (TapeTask.sequence (TapeTask.loop (body alu)) (transform acceptCode)) a c
  refine ⟨e*(d+3),?_⟩
  intro n m sets S B big hn hm identity agree
  let H := B^e
  let N := count S sets
  let fee := 2^(covered sets S).card
  have cap : envelope B≤H := fit B big
  have more : 2≤H ∧ B≤H := by unfold envelope at cap; omega
  have positive : 0<N := Nat.zero_lt_succ _
  have fr := room sets S 0 B H big hn hm cap positive.le
  have done_ := (room sets S N B H big hn hm cap le_rfl).2.1
  have lp := rounds (machinePoint sets S) N positive more.1
    (fun j hj=>step sets S B H j big hn hm cap hj identity)
    (fun j _ hj=>by change marker j N≠[]; simp [marker,hj])
    (by change marker N N=[]; simp [marker])
  have pre := init H _ more.1 fr.1
  rw [firstState] at pre
  have post := end_ H _ more.1 done_
  rw [endPoint sets S agree] at post
  have whole := all_ more.1 fr.1 fr.2.1 pre (after more.1 fr.2.1 done_ lp post)
  apply rescale (e:=e)
  apply charge whole (by omega)
  have sc := (card_finset_fin_le S).trans hm
  have small : N≤2*H+1 := by change m+S.card+1≤2*H+1; omega
  have cube : 2*H+3≤H^3 := by
    have square : 4≤H^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left more.1 _)
    have g := Nat.mul_le_mul_right H square
    rw [pow_succ]; omega
  have lo := Nat.two_pow_pos (covered sets S).card
  have cost := Nat.mul_le_mul_right fee (show N+2≤H^3 by omega)
  rw [Nat.add_mul] at cost
  change 1+(N*fee+1)≤H^3*fee
  change 0<fee at lo; omega

end Ssc.CanonicalTask


