-- Prove2me | solution 1 for ssc_set_cover_machine_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:28.274076+00:00
-- url     : https://prove2.me/submissions/a78faed8-ddbf-4a26-a804-95ae0f54c23e

import Definitions.hex_67.hex_ed.Def_SscCoverExternal
import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
import Theorems.hex_92.hex_12.Thm_ssc_cover_stream_minimum
import Theorems.hex_a5.hex_92.Thm_ssc_tm_tape_task

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.CoverParameters Ssc.CoverExternal

theorem solution :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀{n m k R : ℕ} (sets : Fin m→Finset (Fin n)),
      (∀i,(sets i).card≤k) → 0<R →
      (∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),
        2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
          (CoverMinimum.cursor n (groups n) j)).s⌉₊≤R) →
      let w := encodeCover k sets
      let g := (d n m k)^(ell n)
      ∃t,HaltsUsing M w (coverAnswer sets) t ((w.length+2)^p) ∧
        t≤(w.length+2)^p*(g^2*2^(k*ell n)+g*(2^CoverGuess.width n (groups n)*R)) := by
  obtain ⟨P,e,c,pos,core⟩ := ssc_cover_stream_minimum
  obtain ⟨v,begin_⟩ := transformRun openCode
  obtain ⟨u,end_⟩ := transformRun closeCode
  obtain ⟨h,tail_⟩ := sequenceRun P (transform closeCode) e u
  obtain ⟨j,full⟩ := sequenceRun (transform openCode) (sequence P (transform closeCode)) v h
  obtain ⟨x,firstFit⟩ := NetworkCall.fieldsBound openCode
  obtain ⟨y,widthFit⟩ := outputBound CoverExternal.widthCode
  let K := 2*(max x y+2)
  obtain ⟨q,M,D,physical⟩ := ssc_tm_tape_task (sequence (transform openCode) (sequence P (transform closeCode))) j
  refine ⟨q,M,c,K*D+3,pos,?_⟩
  intro n m k R sets arity Rpos per w g
  let N := w.length+2
  let B := N^K
  let W := CoverGuess.width n (groups n)
  let raw := w.flatMap symbolBits
  let a := threeWords raw [] []
  let cfg := config sets k
  let v0 := CoverOptimum.value sets (CoverOptimum.parts sets k) (n+1)
  let fee := g^2*2^(k*ell n)+g*(2^W*R)
  have big : 2≤N := by dsimp [N];omega
  have Nwide : N≤N^2 := by simpa using Nat.pow_le_pow_right (n:=N) (by omega) (show 1≤2 by decide)
  have ups {t : ℕ} (ht : t≤max x y+2) : (N^2)^t≤B := by
    dsimp only [B,K]; rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ ht)
  have rawLen : raw.length=2*w.length := VertexProof.stream_length w
  have rawFit : Resources.Fits a (N^2) := RecursiveDriver.fit3 (by nlinarith [show N=w.length+2 from rfl]) (Nat.zero_le _) (Nat.zero_le _)
  have wide : N^2≤B := by simpa using ups (t:=1) (by omega)
  have high : 2≤B := big.trans (Nwide.trans wide)
  have fits := firstFit (N^2) a (big.trans Nwide) rawFit
  have startEq : opening a=threeWords cfg (SetMask.write (∅:Finset (Fin m))) (natWord (n+1)) := begins sets k
  rw [startEq] at fits
  have cf : cfg.length≤B := (fits 0).trans (ups (t:=x) (by omega))
  have wd := widthFit (N^2) a (big.trans Nwide) rawFit
  change (natWord (CoverGuess.width (MatrixTape.field raw) (groups (MatrixTape.field raw)))).length≤_ at wd
  have decode : MatrixTape.field raw=n := by simp [raw,w,MatrixTape.headerCover]
  rw [decode,lengthNat] at wd
  have width : W≤B := wd.trans (ups (t:=y) (by omega))
  obtain ⟨dims,clean⟩ := dimensions sets k
  change w.length=n+m+k+3+m*n at dims
  have nM : n+1≤N ∧ m≤N := by dsimp [N];omega
  have nCap := nM.1.trans (Nwide.trans wide)
  have mCap := nM.2.trans (Nwide.trans wide)
  obtain ⟨run,small,correct⟩ := core sets arity high cf nCap mCap width Rpos per
  have route := begin_ B a high (Resources.fits_mono rawFit wide)
  rw [startEq] at route
  let endState := threeWords cfg [] (natWord v0)
  have endFit : Resources.Fits endState B := RecursiveDriver.fit3 cf (Nat.zero_le _) (by rw [lengthNat];exact small.trans nCap)
  have exit_ := end_ B endState high endFit
  rw [show closing endState=threeWords (CoverMinimum.finalValue n v0) [] [] from ends sets k v0] at exit_
  have exec := full high (Resources.fits_mono rawFit wide) (Resources.fits_mono fits (ups (by omega))) route
    (tail_ high (Resources.fits_mono fits (ups (by omega))) endFit run exit_)
  let L := Nat.clog 2 (1+(fee+1))
  have go := weaken exec (by omega) le_rfl (Nat.le_pow_clog (by decide : 1<2) (1+(fee+1)))
  obtain ⟨t,clock,halt⟩ := physical w B L _ high ((show w.length≤N by dsimp [N];omega).trans (Nwide.trans wide)) clean go
  have fpos : 0<fee := Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (dPos n m k))) (Nat.two_pow_pos _)) _
  have budget : 2^L≤8*fee := (GridBounds.powerClog (c:=1+(fee+1)) (by omega)).trans (by omega)
  have eight : 8≤N^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
  have leClock : t≤N^(K*D+3)*fee := calc
    t ≤ B^D*2^L := clock
    _ ≤ B^D*((N^3)*fee) := Nat.mul_le_mul_left _ (budget.trans (Nat.mul_le_mul_right _ eight))
    _ = N^(K*D+3)*fee := by dsimp only [B]; rw [pow_add,←pow_mul]; ac_rfl
  obtain ⟨state,pos_,lo,hi,bits,path,stop,output,ans,low,high_,space,inside⟩ := halt
  have room : B^D≤N^(K*D+3) := by dsimp only [B];rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨t,⟨state,pos_,lo,hi,bits,path,stop,output,ans ▸ correct,low,high_,space.trans room,inside⟩,leClock⟩
