-- Prove2me | solution 1 for DynApproxIdx.Main.snapshot_merge_record_ram
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:49:24.239389+00:00
-- url     : https://prove2.me/submissions/168e4c93-d1d9-47c2-9059-ef2d6fd21d3c

import Definitions.hex_6e.hex_b8.Def_DynApproxIdx_Main_SnapshotMergeRAM

open DynBrooks DynApproxIdx.Main

private theorem decision (f g : List TextScan) : ScanDecisionEquation f g := by
  have restore (a : List TextScan) : a.head?.toList++a.tail=a := by cases a <;> rfl
  induction f,g using TextScan.countedMerge.induct with
  | case1 f => simp [ScanDecisionEquation,TextScan.decideNext,TextScan.countedMerge]
  | case2 f x g t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,List.tail_cons,restore]
    rw [TextScan.countedMerge,he]; rfl
  | case3 b n gs t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_nil,List.head?_cons,TextScan.decideNext,List.tail_nil,List.tail_cons,Option.toList_none,List.nil_append]
    rw [TextScan.countedMerge,he]
  | case4 n fs b m gs t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,List.tail_cons]
    rw [TextScan.countedMerge,he]; rfl
  | case5 x fs b gs t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,if_true,List.tail_cons,Option.toList_some,List.singleton_append]
    rw [TextScan.countedMerge,he]; rfl
  | case6 x fs b m gs t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,Nat.add_one_ne_zero,if_false,Nat.succ_sub_one,List.tail_cons]
    rw [TextScan.countedMerge,he]; cases b <;> simp
  | case7 n fs b m gs hm t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,if_pos hm,List.tail_cons]
    rw [TextScan.countedMerge,if_pos hm,he]; rfl
  | case8 n fs b m gs hm t out he ih =>
    unfold ScanDecisionEquation
    simp only [List.head?_cons,TextScan.decideNext,if_neg hm,List.tail_cons,Option.toList_some,List.singleton_append]
    rw [TextScan.countedMerge,if_neg hm,he]

private def put {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) : Config w :=
  {c.assign i v with pc:=loc}
private def go {w : ℕ} (c : Config w) (loc : ℕ) : Config w := {c with pc:=loc}
@[simp] private theorem readPut {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).mem a = if a=i then v else c.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]
@[simp] private theorem readGo {w : ℕ} (c : Config w) (loc a : ℕ) : (go c loc).mem a=c.mem a := rfl
private theorem next {w t : ℕ} {P : Program} {η : ℕ → BitVec w} {c x y : Config w}
    (h : run P η c t=x) (g : step P η x=y) : run P η c (t+1)=y := by
  change (step P η)^[t+1] c=_
  rw [Function.iterate_succ_apply']; change step P η (run P η c t)=y; rw [h]; exact g
private theorem addAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.add i j k)) (v : BitVec w) (hv : c.mem j+c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem subAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.sub i j k)) (v : BitVec w) (hv : c.mem j-c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem branchAt {w i ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.bltz i label)) (v : Bool) (hv : (c.mem i).msb=v) :
    step P η c=go c (if v then label else ep+1) := by cases v <;> simp [step,hp,h,go,hv]
private theorem jumpAt {w ep label : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.jmp label)) : step P η c=go c label := by simp [step,hp,h,go]

private abbrev writes : Finset ℕ := {5,7,8,9,10}
private def Frame {w : ℕ} (c d : Config w) : Prop :=
  d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ ∀ i, i ∉ writes → d.mem i=c.mem i
private theorem framePut {w : ℕ} {c d : Config w} (h : Frame c d) (loc i : ℕ) (v : BitVec w) (hi : i∈writes) :
    Frame c (put d loc i v) := by
  obtain ⟨h0,h1,h2,h3⟩:=h
  refine ⟨h0,h1,h2,?_⟩; intro j hj
  have jne : j ≠ i := by rintro rfl; exact hj hi
  simpa [jne] using h3 j hj
private theorem frameGo {w : ℕ} {c d : Config w} (h : Frame c d) (loc : ℕ) : Frame c (go d loc) := h
private theorem measured {w : ℕ} {c d : Config w} (h : Frame c d) :
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ (∀ i, i ∉ writes → d.mem i=c.mem i) ∧
    usedCells d ≤ usedCells c+5 := by
  obtain ⟨hi,ho,hq,hm⟩:=h
  refine ⟨hi,ho,hq,hm,?_⟩
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ {i : ℕ | c.mem i ≠ 0} ∪ (writes : Set ℕ) := by
    intro j hj
    by_cases hjt : j∈writes
    · exact Or.inr hjt
    · exact Or.inl (by change c.mem j ≠ 0; change d.mem j ≠ 0 at hj; rwa [hm j hjt] at hj)
  calc
    _ ≤ ({i : ℕ | c.mem i ≠ 0} ∪ (writes:Set ℕ)).encard := Set.encard_mono sub
    _ ≤ usedCells c+(writes:Set ℕ).encard := Set.encard_union_le _ _
    _ = _ := by rw [Set.encard_coe_eq_coe_finsetCard]; rfl

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b < 2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a < b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a < b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega

private theorem sameHead {w i : ℕ} (a : Option TextScan) {c d : Config w} (h : ScanHeadWords c i a)
    (h0 : d.mem i=c.mem i) (h1 : d.mem (i+1)=c.mem (i+1)) : ScanHeadWords d i a := by
  cases a with
  | none => exact ⟨h0.trans h.1,trivial⟩
  | some a => cases a <;> exact ⟨h0.trans h.1,h1.trans h.2⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem solution : SnapshotMergeRAMSpec := by
  refine ⟨decision,?_⟩
  intro P entry nextLeft nextRight done link w η c f g hp h0 h1 h2 h3 hwidth fitF fitG hf hg
  change c.mem 0=BitVec.ofNat w 0 at h0
  change c.mem 1=BitVec.ofNat w 1 at h1
  have hfull := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
  have r0 : run P η c 0=c := rfl
  have f0 : Frame c c := ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  cases g with
  | none =>
    have hRt : c.mem 6=BitVec.ofNat w (0) := hg.1
    let c1:=put c (entry+1) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
    have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
    have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
    let c2:=go c1 done
    have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) true (by rw [(show c1.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (0) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
    have f2 : Frame c c2:=frameGo f1 _
    refine ⟨2,by decide,by decide,?_,?_⟩
    · rw [r2]
      rfl
    · intro i hi
      interval_cases i
      · exact measured f0
      · rw [r1]; exact measured f1
      · rw [r2]; exact measured f2
  | some right =>
    cases right with
    | emit y =>
      have hRt : c.mem 6=BitVec.ofNat w (3) := hg.1
      have hRv : c.mem 7=BitVec.ofNat w (y) := hg.2
      let c1:=put c (entry+1) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (1)))
      have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
      have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
      let c2:=go c1 (entry+2)
      have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (3) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
      have f2 : Frame c c2:=frameGo f1 _
      let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (3)))
      have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (3) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
      have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
      let c4:=go c3 (entry+4)
      have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) false (by rw [(show c3.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (3) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
      have f4 : Frame c c4:=frameGo f3 _
      let c5:=put c4 (entry+5) 8 (BitVec.ofNat w (3))
      have r5 : run P η c 5=c5 := next r4 (addAt (ep:=entry+4) rfl (link 4 (by decide)) (BitVec.ofNat w (3)) (by simp only [(show c4.mem 3=BitVec.ofNat w (3) by simp [c4,c3,c2,c1,h3]),(show c4.mem 0=BitVec.ofNat w (0) by simp [c4,c3,c2,c1,h0])]; simp))
      have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
      let c6:=put c5 (entry+6) 9 (BitVec.ofNat w (y))
      have r6 : run P η c 6=c6 := next r5 (addAt (ep:=entry+5) rfl (link 5 (by decide)) (BitVec.ofNat w (y)) (by simp only [(show c5.mem 7=BitVec.ofNat w (y) by simp [c5,c4,c3,c2,c1,hRv]),(show c5.mem 0=BitVec.ofNat w (0) by simp [c5,c4,c3,c2,c1,h0])]; simp))
      have f6 : Frame c c6:=framePut f5 _ _ _ (by decide)
      let c7:=go c6 nextRight
      have r7 : run P η c 7=c7 := next r6 (jumpAt (ep:=entry+6) rfl (link 6 (by decide)) )
      have f7 : Frame c c7:=frameGo f6 _
      refine ⟨7,by decide,by decide,?_,?_⟩
      · rw [r7]
        refine ⟨rfl,sameHead f hf (by simp [c7,c6,c5,c4,c3,c2,c1]) (by simp [c7,c6,c5,c4,c3,c2,c1]),?_⟩
        simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv]
      · intro i hi
        interval_cases i
        · exact measured f0
        · rw [r1]; exact measured f1
        · rw [r2]; exact measured f2
        · rw [r3]; exact measured f3
        · rw [r4]; exact measured f4
        · rw [r5]; exact measured f5
        · rw [r6]; exact measured f6
        · rw [r7]; exact measured f7
    | use keep m =>
      cases keep with
      | false =>
        cases f with
        | none =>
          have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
          have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
          change m < 2^(w-1) at fitG
          have hLt : c.mem 4=BitVec.ofNat w (0) := hf.1
          let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
          have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
          have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
          let c2:=go c1 (entry+2)
          have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f2 : Frame c c2:=frameGo f1 _
          let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
          have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
          have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
          let c4:=go c3 (entry+7)
          have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f4 : Frame c c4:=frameGo f3 _
          let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
          have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (0) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
          have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
          let c6:=go c5 (entry+21)
          have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) true (by rw [(show c5.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (0) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f6 : Frame c c6:=frameGo f5 _
          let c7:=put c6 (entry+22) 8 (BitVec.ofNat w (0))
          have r7 : run P η c 7=c7 := next r6 (addAt (ep:=entry+21) rfl (link 21 (by decide)) (BitVec.ofNat w (0)) (by simp only [(show c6.mem 0=BitVec.ofNat w (0) by simp [c6,c5,c4,c3,c2,c1,h0])]; simp))
          have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
          let c8:=go c7 nextRight
          have r8 : run P η c 8=c8 := next r7 (jumpAt (ep:=entry+22) rfl (link 22 (by decide)) )
          have f8 : Frame c c8:=frameGo f7 _
          refine ⟨8,by decide,by decide,?_,?_⟩
          · rw [r8]
            simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt]
          · intro i hi
            interval_cases i
            · exact measured f0
            · rw [r1]; exact measured f1
            · rw [r2]; exact measured f2
            · rw [r3]; exact measured f3
            · rw [r4]; exact measured f4
            · rw [r5]; exact measured f5
            · rw [r6]; exact measured f6
            · rw [r7]; exact measured f7
            · rw [r8]; exact measured f8
        | some left =>
          cases left with
          | emit x =>
            by_cases hh : m=0
            · have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (3) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (x) := hf.2
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (3) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (3) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+11)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (3)))
              have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=go c9 (entry+13)
              have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) false (by rw [(show c9.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f10 : Frame c c10:=frameGo f9 _
              let c11:=put c10 (entry+14) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (1)))
              have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+13) rfl (link 13 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (1))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 1=BitVec.ofNat w (1) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]))
              have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
              let c12:=go c11 (entry+21)
              have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+14) rfl (link 14 (by decide)) true (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (1)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f12 : Frame c c12:=frameGo f11 _
              let c13:=put c12 (entry+22) 8 (BitVec.ofNat w (0))
              have r13 : run P η c 13=c13 := next r12 (addAt (ep:=entry+21) rfl (link 21 (by decide)) (BitVec.ofNat w (0)) (by simp only [(show c12.mem 0=BitVec.ofNat w (0) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
              let c14:=go c13 nextRight
              have r14 : run P η c 14=c14 := next r13 (jumpAt (ep:=entry+22) rfl (link 22 (by decide)) )
              have f14 : Frame c c14:=frameGo f13 _
              refine ⟨14,by decide,by decide,?_,?_⟩
              · rw [r14]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
                · rw [r12]; exact measured f12
                · rw [r13]; exact measured f13
                · rw [r14]; exact measured f14
            · have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (3) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (x) := hf.2
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (3) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (3) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+11)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (3)))
              have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=go c9 (entry+13)
              have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) false (by rw [(show c9.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f10 : Frame c c10:=frameGo f9 _
              let c11:=put c10 (entry+14) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (1)))
              have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+13) rfl (link 13 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (1))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 1=BitVec.ofNat w (1) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]))
              have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
              let c12:=go c11 (entry+15)
              have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+14) rfl (link 14 (by decide)) false (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (1)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f12 : Frame c c12:=frameGo f11 _
              let c13:=put c12 (entry+16) 7 (BitVec.ofNat w (m-1))
              have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+15) rfl (link 15 (by decide)) (BitVec.ofNat w (m-1)) (by rw [(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c12.mem 1=BitVec.ofNat w (1) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
              have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
              let c14:=put c13 (entry+17) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (2)))
              have r14 : run P η c 14=c14 := next r13 (subAt (ep:=entry+16) rfl (link 16 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (2))) (by rw [(show c13.mem 6=BitVec.ofNat w (1) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 2=BitVec.ofNat w (2) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h2])]))
              have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
              let c15:=go c14 (entry+23)
              have r15 : run P η c 15=c15 := next r14 (branchAt (ep:=entry+17) rfl (link 17 (by decide)) true (by rw [(show c14.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (2)) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f15 : Frame c c15:=frameGo f14 _
              let c16:=put c15 (entry+24) 8 (BitVec.ofNat w (0))
              have r16 : run P η c 16=c16 := next r15 (addAt (ep:=entry+23) rfl (link 23 (by decide)) (BitVec.ofNat w (0)) (by simp only [(show c15.mem 0=BitVec.ofNat w (0) by simp [c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f16 : Frame c c16:=framePut f15 _ _ _ (by decide)
              let c17:=go c16 nextLeft
              have r17 : run P η c 17=c17 := next r16 (jumpAt (ep:=entry+24) rfl (link 24 (by decide)) )
              have f17 : Frame c c17:=frameGo f16 _
              refine ⟨17,by decide,by decide,?_,?_⟩
              · rw [r17]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
                · rw [r12]; exact measured f12
                · rw [r13]; exact measured f13
                · rw [r14]; exact measured f14
                · rw [r15]; exact measured f15
                · rw [r16]; exact measured f16
                · rw [r17]; exact measured f17
          | use take n =>
            cases take with
            | false =>
              have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (1) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
              change n < 2^(w-1) at fitF
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (1) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+25)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) true (by rw [(show c7.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+26) 8 (BitVec.ofNat w (1))
              have r9 : run P η c 9=c9 := next r8 (addAt (ep:=entry+25) rfl (link 25 (by decide)) (BitVec.ofNat w (1)) (by simp only [(show c8.mem 1=BitVec.ofNat w (1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h1]),(show c8.mem 0=BitVec.ofNat w (0) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=put c9 (entry+27) 9 (BitVec.ofNat w (n))
              have r10 : run P η c 10=c10 := next r9 (addAt (ep:=entry+26) rfl (link 26 (by decide)) (BitVec.ofNat w (n)) (by simp only [(show c9.mem 5=BitVec.ofNat w (n) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c9.mem 0=BitVec.ofNat w (0) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f10 : Frame c c10:=framePut f9 _ _ _ (by decide)
              let c11:=go c10 nextLeft
              have r11 : run P η c 11=c11 := next r10 (jumpAt (ep:=entry+27) rfl (link 27 (by decide)) )
              have f11 : Frame c c11:=frameGo f10 _
              refine ⟨11,by decide,by decide,?_,?_⟩
              · rw [r11]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
            | true =>
              by_cases hh : n ≤ m
              · have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
                have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
                change m < 2^(w-1) at fitG
                have hLt : c.mem 4=BitVec.ofNat w (2) := hf.1
                have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
                change n < 2^(w-1) at fitF
                let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
                have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
                have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
                let c2:=go c1 (entry+2)
                have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f2 : Frame c c2:=frameGo f1 _
                let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
                have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
                have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
                let c4:=go c3 (entry+7)
                have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f4 : Frame c c4:=frameGo f3 _
                let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (2) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
                have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
                let c6:=go c5 (entry+9)
                have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f6 : Frame c c6:=frameGo f5 _
                let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (2)))
                have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
                have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
                let c8:=go c7 (entry+11)
                have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f8 : Frame c c8:=frameGo f7 _
                let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (2) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
                have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
                let c10:=go c9 (entry+28)
                have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) true (by rw [(show c9.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f10 : Frame c c10:=frameGo f9 _
                let c11:=put c10 (entry+29) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (n)))
                have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+28) rfl (link 28 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (n))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 5=BitVec.ofNat w (n) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]))
                have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
                let c12:=go c11 (entry+30)
                have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+29) rfl (link 29 (by decide)) false (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (n)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (n) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f12 : Frame c c12:=frameGo f11 _
                let c13:=put c12 (entry+31) 7 (BitVec.ofNat w (m-n))
                have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+30) rfl (link 30 (by decide)) (BitVec.ofNat w (m-n)) (by rw [(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c12.mem 5=BitVec.ofNat w (n) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
                have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
                let c14:=put c13 (entry+32) 8 (BitVec.ofNat w (1))
                have r14 : run P η c 14=c14 := next r13 (addAt (ep:=entry+31) rfl (link 31 (by decide)) (BitVec.ofNat w (1)) (by simp only [(show c13.mem 6=BitVec.ofNat w (1) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 0=BitVec.ofNat w (0) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
                let c15:=put c14 (entry+33) 9 (BitVec.ofNat w (n))
                have r15 : run P η c 15=c15 := next r14 (addAt (ep:=entry+32) rfl (link 32 (by decide)) (BitVec.ofNat w (n)) (by simp only [(show c14.mem 5=BitVec.ofNat w (n) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c14.mem 0=BitVec.ofNat w (0) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f15 : Frame c c15:=framePut f14 _ _ _ (by decide)
                let c16:=go c15 nextLeft
                have r16 : run P η c 16=c16 := next r15 (jumpAt (ep:=entry+33) rfl (link 33 (by decide)) )
                have f16 : Frame c c16:=frameGo f15 _
                refine ⟨16,by decide,by decide,?_,?_⟩
                · rw [r16]
                  simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
                · intro i hi
                  interval_cases i
                  · exact measured f0
                  · rw [r1]; exact measured f1
                  · rw [r2]; exact measured f2
                  · rw [r3]; exact measured f3
                  · rw [r4]; exact measured f4
                  · rw [r5]; exact measured f5
                  · rw [r6]; exact measured f6
                  · rw [r7]; exact measured f7
                  · rw [r8]; exact measured f8
                  · rw [r9]; exact measured f9
                  · rw [r10]; exact measured f10
                  · rw [r11]; exact measured f11
                  · rw [r12]; exact measured f12
                  · rw [r13]; exact measured f13
                  · rw [r14]; exact measured f14
                  · rw [r15]; exact measured f15
                  · rw [r16]; exact measured f16
              · have hRt : c.mem 6=BitVec.ofNat w (1) := hg.1
                have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
                change m < 2^(w-1) at fitG
                have hLt : c.mem 4=BitVec.ofNat w (2) := hf.1
                have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
                change n < 2^(w-1) at fitF
                let c1:=put c (entry+1) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
                have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
                have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
                let c2:=go c1 (entry+2)
                have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f2 : Frame c c2:=frameGo f1 _
                let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (3)))
                have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (1) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
                have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
                let c4:=go c3 (entry+7)
                have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (1) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f4 : Frame c c4:=frameGo f3 _
                let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (2) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
                have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
                let c6:=go c5 (entry+9)
                have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f6 : Frame c c6:=frameGo f5 _
                let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (2)))
                have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
                have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
                let c8:=go c7 (entry+11)
                have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f8 : Frame c c8:=frameGo f7 _
                let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (2) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
                have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
                let c10:=go c9 (entry+28)
                have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) true (by rw [(show c9.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f10 : Frame c c10:=frameGo f9 _
                let c11:=put c10 (entry+29) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (n)))
                have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+28) rfl (link 28 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (n))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 5=BitVec.ofNat w (n) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]))
                have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
                let c12:=go c11 (entry+34)
                have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+29) rfl (link 29 (by decide)) true (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (n)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (n) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f12 : Frame c c12:=frameGo f11 _
                let c13:=put c12 (entry+35) 5 (BitVec.ofNat w (n-m))
                have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+34) rfl (link 34 (by decide)) (BitVec.ofNat w (n-m)) (by rw [(show c12.mem 5=BitVec.ofNat w (n) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
                have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
                let c14:=put c13 (entry+36) 8 (BitVec.ofNat w (1))
                have r14 : run P η c 14=c14 := next r13 (addAt (ep:=entry+35) rfl (link 35 (by decide)) (BitVec.ofNat w (1)) (by simp only [(show c13.mem 6=BitVec.ofNat w (1) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 0=BitVec.ofNat w (0) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
                let c15:=put c14 (entry+37) 9 (BitVec.ofNat w (m))
                have r15 : run P η c 15=c15 := next r14 (addAt (ep:=entry+36) rfl (link 36 (by decide)) (BitVec.ofNat w (m)) (by simp only [(show c14.mem 7=BitVec.ofNat w (m) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c14.mem 0=BitVec.ofNat w (0) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f15 : Frame c c15:=framePut f14 _ _ _ (by decide)
                let c16:=go c15 nextRight
                have r16 : run P η c 16=c16 := next r15 (jumpAt (ep:=entry+37) rfl (link 37 (by decide)) )
                have f16 : Frame c c16:=frameGo f15 _
                refine ⟨16,by decide,by decide,?_,?_⟩
                · rw [r16]
                  simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
                · intro i hi
                  interval_cases i
                  · exact measured f0
                  · rw [r1]; exact measured f1
                  · rw [r2]; exact measured f2
                  · rw [r3]; exact measured f3
                  · rw [r4]; exact measured f4
                  · rw [r5]; exact measured f5
                  · rw [r6]; exact measured f6
                  · rw [r7]; exact measured f7
                  · rw [r8]; exact measured f8
                  · rw [r9]; exact measured f9
                  · rw [r10]; exact measured f10
                  · rw [r11]; exact measured f11
                  · rw [r12]; exact measured f12
                  · rw [r13]; exact measured f13
                  · rw [r14]; exact measured f14
                  · rw [r15]; exact measured f15
                  · rw [r16]; exact measured f16
      | true =>
        cases f with
        | none =>
          have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
          have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
          change m < 2^(w-1) at fitG
          have hLt : c.mem 4=BitVec.ofNat w (0) := hf.1
          let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
          have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
          have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
          let c2:=go c1 (entry+2)
          have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f2 : Frame c c2:=frameGo f1 _
          let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
          have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
          have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
          let c4:=go c3 (entry+7)
          have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f4 : Frame c c4:=frameGo f3 _
          let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (0)-BitVec.ofNat w (1)))
          have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (0)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (0) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
          have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
          let c6:=go c5 (entry+21)
          have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) true (by rw [(show c5.mem 10=(BitVec.ofNat w (0)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (0) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
          have f6 : Frame c c6:=frameGo f5 _
          let c7:=put c6 (entry+22) 8 (BitVec.ofNat w (0))
          have r7 : run P η c 7=c7 := next r6 (addAt (ep:=entry+21) rfl (link 21 (by decide)) (BitVec.ofNat w (0)) (by simp only [(show c6.mem 0=BitVec.ofNat w (0) by simp [c6,c5,c4,c3,c2,c1,h0])]; simp))
          have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
          let c8:=go c7 nextRight
          have r8 : run P η c 8=c8 := next r7 (jumpAt (ep:=entry+22) rfl (link 22 (by decide)) )
          have f8 : Frame c c8:=frameGo f7 _
          refine ⟨8,by decide,by decide,?_,?_⟩
          · rw [r8]
            simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt]
          · intro i hi
            interval_cases i
            · exact measured f0
            · rw [r1]; exact measured f1
            · rw [r2]; exact measured f2
            · rw [r3]; exact measured f3
            · rw [r4]; exact measured f4
            · rw [r5]; exact measured f5
            · rw [r6]; exact measured f6
            · rw [r7]; exact measured f7
            · rw [r8]; exact measured f8
        | some left =>
          cases left with
          | emit x =>
            by_cases hh : m=0
            · have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (3) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (x) := hf.2
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (3) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (3) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+11)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (3)))
              have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=go c9 (entry+13)
              have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) false (by rw [(show c9.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f10 : Frame c c10:=frameGo f9 _
              let c11:=put c10 (entry+14) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (1)))
              have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+13) rfl (link 13 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (1))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 1=BitVec.ofNat w (1) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]))
              have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
              let c12:=go c11 (entry+21)
              have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+14) rfl (link 14 (by decide)) true (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (1)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f12 : Frame c c12:=frameGo f11 _
              let c13:=put c12 (entry+22) 8 (BitVec.ofNat w (0))
              have r13 : run P η c 13=c13 := next r12 (addAt (ep:=entry+21) rfl (link 21 (by decide)) (BitVec.ofNat w (0)) (by simp only [(show c12.mem 0=BitVec.ofNat w (0) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
              let c14:=go c13 nextRight
              have r14 : run P η c 14=c14 := next r13 (jumpAt (ep:=entry+22) rfl (link 22 (by decide)) )
              have f14 : Frame c c14:=frameGo f13 _
              refine ⟨14,by decide,by decide,?_,?_⟩
              · rw [r14]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
                · rw [r12]; exact measured f12
                · rw [r13]; exact measured f13
                · rw [r14]; exact measured f14
            · have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (3) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (x) := hf.2
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (3) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (3) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+11)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (3)-BitVec.ofNat w (3)))
              have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (3)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=go c9 (entry+13)
              have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) false (by rw [(show c9.mem 10=(BitVec.ofNat w (3)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (3) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f10 : Frame c c10:=frameGo f9 _
              let c11:=put c10 (entry+14) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (1)))
              have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+13) rfl (link 13 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (1))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 1=BitVec.ofNat w (1) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]))
              have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
              let c12:=go c11 (entry+15)
              have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+14) rfl (link 14 (by decide)) false (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (1)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f12 : Frame c c12:=frameGo f11 _
              let c13:=put c12 (entry+16) 7 (BitVec.ofNat w (m-1))
              have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+15) rfl (link 15 (by decide)) (BitVec.ofNat w (m-1)) (by rw [(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c12.mem 1=BitVec.ofNat w (1) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
              have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
              let c14:=put c13 (entry+17) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (2)))
              have r14 : run P η c 14=c14 := next r13 (subAt (ep:=entry+16) rfl (link 16 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (2))) (by rw [(show c13.mem 6=BitVec.ofNat w (2) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 2=BitVec.ofNat w (2) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h2])]))
              have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
              let c15:=go c14 (entry+18)
              have r15 : run P η c 15=c15 := next r14 (branchAt (ep:=entry+17) rfl (link 17 (by decide)) false (by rw [(show c14.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (2)) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f15 : Frame c c15:=frameGo f14 _
              let c16:=put c15 (entry+19) 8 (BitVec.ofNat w (3))
              have r16 : run P η c 16=c16 := next r15 (addAt (ep:=entry+18) rfl (link 18 (by decide)) (BitVec.ofNat w (3)) (by simp only [(show c15.mem 3=BitVec.ofNat w (3) by simp [c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h3]),(show c15.mem 0=BitVec.ofNat w (0) by simp [c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f16 : Frame c c16:=framePut f15 _ _ _ (by decide)
              let c17:=put c16 (entry+20) 9 (BitVec.ofNat w (x))
              have r17 : run P η c 17=c17 := next r16 (addAt (ep:=entry+19) rfl (link 19 (by decide)) (BitVec.ofNat w (x)) (by simp only [(show c16.mem 5=BitVec.ofNat w (x) by simp [c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c16.mem 0=BitVec.ofNat w (0) by simp [c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f17 : Frame c c17:=framePut f16 _ _ _ (by decide)
              let c18:=go c17 nextLeft
              have r18 : run P η c 18=c18 := next r17 (jumpAt (ep:=entry+20) rfl (link 20 (by decide)) )
              have f18 : Frame c c18:=frameGo f17 _
              refine ⟨18,by decide,by decide,?_,?_⟩
              · rw [r18]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c18,c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
                · rw [r12]; exact measured f12
                · rw [r13]; exact measured f13
                · rw [r14]; exact measured f14
                · rw [r15]; exact measured f15
                · rw [r16]; exact measured f16
                · rw [r17]; exact measured f17
                · rw [r18]; exact measured f18
          | use take n =>
            cases take with
            | false =>
              have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
              have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
              change m < 2^(w-1) at fitG
              have hLt : c.mem 4=BitVec.ofNat w (1) := hf.1
              have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
              change n < 2^(w-1) at fitF
              let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
              have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
              have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
              let c2:=go c1 (entry+2)
              have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f2 : Frame c c2:=frameGo f1 _
              let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
              have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
              have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
              let c4:=go c3 (entry+7)
              have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f4 : Frame c c4:=frameGo f3 _
              let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (1)))
              have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
              have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
              let c6:=go c5 (entry+9)
              have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f6 : Frame c c6:=frameGo f5 _
              let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (1)-BitVec.ofNat w (2)))
              have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (1)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (1) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
              have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
              let c8:=go c7 (entry+25)
              have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) true (by rw [(show c7.mem 10=(BitVec.ofNat w (1)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (1) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
              have f8 : Frame c c8:=frameGo f7 _
              let c9:=put c8 (entry+26) 8 (BitVec.ofNat w (1))
              have r9 : run P η c 9=c9 := next r8 (addAt (ep:=entry+25) rfl (link 25 (by decide)) (BitVec.ofNat w (1)) (by simp only [(show c8.mem 1=BitVec.ofNat w (1) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h1]),(show c8.mem 0=BitVec.ofNat w (0) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
              let c10:=put c9 (entry+27) 9 (BitVec.ofNat w (n))
              have r10 : run P η c 10=c10 := next r9 (addAt (ep:=entry+26) rfl (link 26 (by decide)) (BitVec.ofNat w (n)) (by simp only [(show c9.mem 5=BitVec.ofNat w (n) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c9.mem 0=BitVec.ofNat w (0) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
              have f10 : Frame c c10:=framePut f9 _ _ _ (by decide)
              let c11:=go c10 nextLeft
              have r11 : run P η c 11=c11 := next r10 (jumpAt (ep:=entry+27) rfl (link 27 (by decide)) )
              have f11 : Frame c c11:=frameGo f10 _
              refine ⟨11,by decide,by decide,?_,?_⟩
              · rw [r11]
                simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv]
              · intro i hi
                interval_cases i
                · exact measured f0
                · rw [r1]; exact measured f1
                · rw [r2]; exact measured f2
                · rw [r3]; exact measured f3
                · rw [r4]; exact measured f4
                · rw [r5]; exact measured f5
                · rw [r6]; exact measured f6
                · rw [r7]; exact measured f7
                · rw [r8]; exact measured f8
                · rw [r9]; exact measured f9
                · rw [r10]; exact measured f10
                · rw [r11]; exact measured f11
            | true =>
              by_cases hh : n ≤ m
              · have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
                have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
                change m < 2^(w-1) at fitG
                have hLt : c.mem 4=BitVec.ofNat w (2) := hf.1
                have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
                change n < 2^(w-1) at fitF
                let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
                have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
                let c2:=go c1 (entry+2)
                have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f2 : Frame c c2:=frameGo f1 _
                let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
                have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
                let c4:=go c3 (entry+7)
                have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f4 : Frame c c4:=frameGo f3 _
                let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (2) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
                have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
                let c6:=go c5 (entry+9)
                have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f6 : Frame c c6:=frameGo f5 _
                let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (2)))
                have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
                have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
                let c8:=go c7 (entry+11)
                have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f8 : Frame c c8:=frameGo f7 _
                let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (2) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
                have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
                let c10:=go c9 (entry+28)
                have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) true (by rw [(show c9.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f10 : Frame c c10:=frameGo f9 _
                let c11:=put c10 (entry+29) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (n)))
                have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+28) rfl (link 28 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (n))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 5=BitVec.ofNat w (n) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]))
                have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
                let c12:=go c11 (entry+30)
                have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+29) rfl (link 29 (by decide)) false (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (n)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (n) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f12 : Frame c c12:=frameGo f11 _
                let c13:=put c12 (entry+31) 7 (BitVec.ofNat w (m-n))
                have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+30) rfl (link 30 (by decide)) (BitVec.ofNat w (m-n)) (by rw [(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c12.mem 5=BitVec.ofNat w (n) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
                have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
                let c14:=put c13 (entry+32) 8 (BitVec.ofNat w (2))
                have r14 : run P η c 14=c14 := next r13 (addAt (ep:=entry+31) rfl (link 31 (by decide)) (BitVec.ofNat w (2)) (by simp only [(show c13.mem 6=BitVec.ofNat w (2) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 0=BitVec.ofNat w (0) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
                let c15:=put c14 (entry+33) 9 (BitVec.ofNat w (n))
                have r15 : run P η c 15=c15 := next r14 (addAt (ep:=entry+32) rfl (link 32 (by decide)) (BitVec.ofNat w (n)) (by simp only [(show c14.mem 5=BitVec.ofNat w (n) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c14.mem 0=BitVec.ofNat w (0) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f15 : Frame c c15:=framePut f14 _ _ _ (by decide)
                let c16:=go c15 nextLeft
                have r16 : run P η c 16=c16 := next r15 (jumpAt (ep:=entry+33) rfl (link 33 (by decide)) )
                have f16 : Frame c c16:=frameGo f15 _
                refine ⟨16,by decide,by decide,?_,?_⟩
                · rw [r16]
                  simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
                · intro i hi
                  interval_cases i
                  · exact measured f0
                  · rw [r1]; exact measured f1
                  · rw [r2]; exact measured f2
                  · rw [r3]; exact measured f3
                  · rw [r4]; exact measured f4
                  · rw [r5]; exact measured f5
                  · rw [r6]; exact measured f6
                  · rw [r7]; exact measured f7
                  · rw [r8]; exact measured f8
                  · rw [r9]; exact measured f9
                  · rw [r10]; exact measured f10
                  · rw [r11]; exact measured f11
                  · rw [r12]; exact measured f12
                  · rw [r13]; exact measured f13
                  · rw [r14]; exact measured f14
                  · rw [r15]; exact measured f15
                  · rw [r16]; exact measured f16
              · have hRt : c.mem 6=BitVec.ofNat w (2) := hg.1
                have hRv : c.mem 7=BitVec.ofNat w (m) := hg.2
                change m < 2^(w-1) at fitG
                have hLt : c.mem 4=BitVec.ofNat w (2) := hf.1
                have hLv : c.mem 5=BitVec.ofNat w (n) := hf.2
                change n < 2^(w-1) at fitF
                let c1:=put c (entry+1) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r1 : run P η c 1=c1 := next r0 (subAt (ep:=entry+0) hp (link 0 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [hRt,h1]))
                have f1 : Frame c c1:=framePut f0 _ _ _ (by decide)
                let c2:=go c1 (entry+2)
                have r2 : run P η c 2=c2 := next r1 (branchAt (ep:=entry+1) rfl (link 1 (by decide)) false (by rw [(show c1.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f2 : Frame c c2:=frameGo f1 _
                let c3:=put c2 (entry+3) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r3 : run P η c 3=c3 := next r2 (subAt (ep:=entry+2) rfl (link 2 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c2.mem 6=BitVec.ofNat w (2) by simp [c2,c1,hRt]),(show c2.mem 3=BitVec.ofNat w (3) by simp [c2,c1,h3])]))
                have f3 : Frame c c3:=framePut f2 _ _ _ (by decide)
                let c4:=go c3 (entry+7)
                have r4 : run P η c 4=c4 := next r3 (branchAt (ep:=entry+3) rfl (link 3 (by decide)) true (by rw [(show c3.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f4 : Frame c c4:=frameGo f3 _
                let c5:=put c4 (entry+8) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (1)))
                have r5 : run P η c 5=c5 := next r4 (subAt (ep:=entry+7) rfl (link 7 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (1))) (by rw [(show c4.mem 4=BitVec.ofNat w (2) by simp [c4,c3,c2,c1,hLt]),(show c4.mem 1=BitVec.ofNat w (1) by simp [c4,c3,c2,c1,h1])]))
                have f5 : Frame c c5:=framePut f4 _ _ _ (by decide)
                let c6:=go c5 (entry+9)
                have r6 : run P η c 6=c6 := next r5 (branchAt (ep:=entry+8) rfl (link 8 (by decide)) false (by rw [(show c5.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (1)) by simp [c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (1) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f6 : Frame c c6:=frameGo f5 _
                let c7:=put c6 (entry+10) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (2)))
                have r7 : run P η c 7=c7 := next r6 (subAt (ep:=entry+9) rfl (link 9 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (2))) (by rw [(show c6.mem 4=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,hLt]),(show c6.mem 2=BitVec.ofNat w (2) by simp [c6,c5,c4,c3,c2,c1,h2])]))
                have f7 : Frame c c7:=framePut f6 _ _ _ (by decide)
                let c8:=go c7 (entry+11)
                have r8 : run P η c 8=c8 := next r7 (branchAt (ep:=entry+10) rfl (link 10 (by decide)) false (by rw [(show c7.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (2)) by simp [c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (2) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f8 : Frame c c8:=frameGo f7 _
                let c9:=put c8 (entry+12) 10 ((BitVec.ofNat w (2)-BitVec.ofNat w (3)))
                have r9 : run P η c 9=c9 := next r8 (subAt (ep:=entry+11) rfl (link 11 (by decide)) ((BitVec.ofNat w (2)-BitVec.ofNat w (3))) (by rw [(show c8.mem 4=BitVec.ofNat w (2) by simp [c8,c7,c6,c5,c4,c3,c2,c1,hLt]),(show c8.mem 3=BitVec.ofNat w (3) by simp [c8,c7,c6,c5,c4,c3,c2,c1,h3])]))
                have f9 : Frame c c9:=framePut f8 _ _ _ (by decide)
                let c10:=go c9 (entry+28)
                have r10 : run P η c 10=c10 := next r9 (branchAt (ep:=entry+12) rfl (link 12 (by decide)) true (by rw [(show c9.mem 10=(BitVec.ofNat w (2)-BitVec.ofNat w (3)) by simp [c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (2) (3) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f10 : Frame c c10:=frameGo f9 _
                let c11:=put c10 (entry+29) 10 ((BitVec.ofNat w (m)-BitVec.ofNat w (n)))
                have r11 : run P η c 11=c11 := next r10 (subAt (ep:=entry+28) rfl (link 28 (by decide)) ((BitVec.ofNat w (m)-BitVec.ofNat w (n))) (by rw [(show c10.mem 7=BitVec.ofNat w (m) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c10.mem 5=BitVec.ofNat w (n) by simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv])]))
                have f11 : Frame c c11:=framePut f10 _ _ _ (by decide)
                let c12:=go c11 (entry+34)
                have r12 : run P η c 12=c12 := next r11 (branchAt (ep:=entry+29) rfl (link 29 (by decide)) true (by rw [(show c11.mem 10=(BitVec.ofNat w (m)-BitVec.ofNat w (n)) by simp [c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1])]; exact (smallDiff (w:=w) (m) (n) (by omega) (by omega)).trans (by simp only [decide_eq_true_eq,decide_eq_false_iff_not]; omega)))
                have f12 : Frame c c12:=frameGo f11 _
                let c13:=put c12 (entry+35) 5 (BitVec.ofNat w (n-m))
                have r13 : run P η c 13=c13 := next r12 (subAt (ep:=entry+34) rfl (link 34 (by decide)) (BitVec.ofNat w (n-m)) (by rw [(show c12.mem 5=BitVec.ofNat w (n) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hLv]),(show c12.mem 7=BitVec.ofNat w (m) by simp [c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv])]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)))
                have f13 : Frame c c13:=framePut f12 _ _ _ (by decide)
                let c14:=put c13 (entry+36) 8 (BitVec.ofNat w (2))
                have r14 : run P η c 14=c14 := next r13 (addAt (ep:=entry+35) rfl (link 35 (by decide)) (BitVec.ofNat w (2)) (by simp only [(show c13.mem 6=BitVec.ofNat w (2) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRt]),(show c13.mem 0=BitVec.ofNat w (0) by simp [c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f14 : Frame c c14:=framePut f13 _ _ _ (by decide)
                let c15:=put c14 (entry+37) 9 (BitVec.ofNat w (m))
                have r15 : run P η c 15=c15 := next r14 (addAt (ep:=entry+36) rfl (link 36 (by decide)) (BitVec.ofNat w (m)) (by simp only [(show c14.mem 7=BitVec.ofNat w (m) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hRv]),(show c14.mem 0=BitVec.ofNat w (0) by simp [c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h0])]; simp))
                have f15 : Frame c c15:=framePut f14 _ _ _ (by decide)
                let c16:=go c15 nextRight
                have r16 : run P η c 16=c16 := next r15 (jumpAt (ep:=entry+37) rfl (link 37 (by decide)) )
                have f16 : Frame c c16:=frameGo f15 _
                refine ⟨16,by decide,by decide,?_,?_⟩
                · rw [r16]
                  simp [TextScan.decideNext,ScanDecisionReturn,ScanHeadWords,scanTag,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,go,Config.assign,Function.update,hRt,hRv,hLt,hLv,hh]
                · intro i hi
                  interval_cases i
                  · exact measured f0
                  · rw [r1]; exact measured f1
                  · rw [r2]; exact measured f2
                  · rw [r3]; exact measured f3
                  · rw [r4]; exact measured f4
                  · rw [r5]; exact measured f5
                  · rw [r6]; exact measured f6
                  · rw [r7]; exact measured f7
                  · rw [r8]; exact measured f8
                  · rw [r9]; exact measured f9
                  · rw [r10]; exact measured f10
                  · rw [r11]; exact measured f11
                  · rw [r12]; exact measured f12
                  · rw [r13]; exact measured f13
                  · rw [r14]; exact measured f14
                  · rw [r15]; exact measured f15
                  · rw [r16]; exact measured f16
