-- Prove2me | solution 1 for DynBrooks.relocate_packed_page
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:56:07.249023+00:00
-- url     : https://prove2.me/submissions/691df031-24d0-4fb4-9059-38dae7670ae8

import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage

open DynBrooks DynApproxIdx.Main

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (t : ℕ) :
    run P ω s (t+1) = step P ω (run P ω s t) := Function.iterate_succ_apply' _ _ _

private theorem advance {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b) = run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem added {w} (s : Config w) (a : ℕ) (u : BitVec w) :
    usedCells (s.assign a u) ≤ usedCells s+1 := by
  let S := {i : ℕ | s.mem i ≠ 0}
  have sub : {i : ℕ | (s.assign a u).mem i ≠ 0} ⊆ insert a S := by
    intro i hi
    by_cases h : i=a
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hi)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private def plain : Instr → Prop
  | .store _ _ | .load _ _ | .add _ _ _ => True
  | _ => False

private theorem all_plain {n : ℕ} {v : Instr} (h : v ∈ relocatePageBlock n) : plain v := by
  induction n with
  | zero =>
    simp [relocatePageBlock] at h
    rcases h with rfl|rfl <;> trivial
  | succ n ih =>
    simp [relocatePageBlock] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rest <;> first | trivial | exact ih rest

private theorem plen (n : ℕ) : (relocatePageBlock n).length = 5*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [relocatePageBlock,ih]; omega

private theorem prefix_run {m entry w} {P : Program} {ω : ℕ → BitVec w} (c : Config w)
    (link : ∀ i < 5*m+2, P[entry+i]? = (relocatePageBlock m)[i]?) (start : c.pc=entry)
    (t : ℕ) (ht : t ≤ 5*m+2) :
    let d := run P ω c t
    d.pc=entry+t ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      usedCells d ≤ usedCells c+(t:ℕ∞) := by
  induction t with
  | zero => exact ⟨start,rfl,rfl,rfl,by simp [run]⟩
  | succ t ih =>
    obtain ⟨pc,inp,out,coin,space⟩ := ih (by omega)
    have hlen : t < (relocatePageBlock m).length := by rw [plen]; omega
    let inst := (relocatePageBlock m)[t]
    have ip : P[(run P ω c t).pc]? = some inst := by
      rw [pc,link t (by omega),List.getElem?_eq_getElem hlen]
    have hplain : plain inst := all_plain (List.getElem_mem hlen)
    have act :
        let v := step P ω (run P ω c t)
        v.pc=(run P ω c t).pc+1 ∧ v.input=(run P ω c t).input ∧
        v.output=(run P ω c t).output ∧ v.coinPos=(run P ω c t).coinPos ∧
          usedCells v ≤ usedCells (run P ω c t)+1 := by
      clear_value inst
      cases inst <;> simp only [plain] at hplain <;> try contradiction
      all_goals simp only [step,ip]
      all_goals exact ⟨rfl,rfl,rfl,rfl,added _ _ _⟩
    rw [next]
    refine ⟨by rw [act.1,pc]; omega,act.2.1.trans inp,act.2.2.1.trans out,
      act.2.2.2.1.trans coin,act.2.2.2.2.trans ?_⟩
    simpa [add_assoc] using add_le_add_left space 1

private theorem advance_page_word {w : ℕ} (before after : ℕ → BitVec w)
    (src dst m moved retired : ℕ) (v : BitVec w)
    (sl : 16 ≤ src) (dl : 16 ≤ dst) (se : src%2=0) (de : dst%2=0)
    (sep : src = dst ∨ src+2*(m+1) ≤ dst ∨ dst+2*(m+1) ≤ src)
    (one : ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → after a =
      (if a=src then 0 else if a=dst then before src else before a))
    (a : ℕ) (h0 : a ≠ 0) (h2 : a ≠ 2) (h4 : a ≠ 4) :
    relocatedRead after (src+2) (dst+2) m moved retired v a =
    relocatedRead before src dst (m+1) moved retired v a := by
  by_cases ret : a=retired
  · simp [relocatedRead,ret]
  by_cases mov : a=moved
  · simp only [relocatedRead,if_neg ret,if_pos mov]
  simp only [relocatedRead,if_neg ret,if_neg mov]
  have nextS : inPage a src (m+1) ↔ a=src ∨ inPage a (src+2) m := by unfold inPage; omega
  have nextD : inPage a dst (m+1) ↔ a=dst ∨ inPage a (dst+2) m := by unfold inPage; omega
  by_cases hS : inPage a (src+2) m
  · rw [if_pos hS,if_pos (nextS.mpr (Or.inr hS))]
  rw [if_neg hS]
  by_cases isSrc : a=src
  · have hD : ¬inPage a (dst+2) m := by unfold inPage; omega
    rw [if_neg hD,one a h0 h2 h4,if_pos isSrc,if_pos (nextS.mpr (Or.inl isSrc))]
  have oldS : ¬inPage a src (m+1) := fun e => (nextS.mp e).elim isSrc hS
  rw [if_neg oldS]
  by_cases hD : inPage a (dst+2) m
  · rw [if_pos hD,if_pos (nextD.mpr (Or.inr hD))]
    have coord : src+2+(a-(dst+2)) = src+(a-dst) := by unfold inPage at hD; omega
    let j := src+(a-dst)
    have hbound : src < j ∧ j < src+2*(m+1) := by dsimp [j]; unfold inPage at hD; omega
    have nd : j ≠ dst := by unfold inPage at hD hS; dsimp [j] at *; omega
    rw [coord,one j (by omega) (by omega) (by omega),if_neg (by omega : j≠src),if_neg nd]
  rw [if_neg hD,one a h0 h2 h4,if_neg isSrc]
  by_cases isDst : a=dst
  · rw [if_pos isDst,if_pos (nextD.mpr (Or.inl isDst)),isDst,Nat.sub_self,Nat.add_zero]
  · have oldD : ¬inPage a dst (m+1) := fun e => (nextD.mp e).elim isDst hD
    rw [if_neg isDst,if_neg oldD]

private theorem first_word {m entry w} {P : Program} {ω : ℕ → BitVec w}
    (c : Config w) (src dst : ℕ)
    (link : ∀ i < 5*(m+1)+2, P[entry+i]? = (relocatePageBlock (m+1))[i]?)
    (hp : c.pc=entry) (hs : c.mem 2=BitVec.ofNat w src)
    (hd : c.mem 4=BitVec.ofNat w dst) (h6 : c.mem 6=BitVec.ofNat w 2)
    (h8 : c.mem 8=0) (sl : 16 ≤ src) (dl : 16 ≤ dst) (sw : src<2^w) (dw : dst<2^w) :
    let d := run P ω c 5
    d.pc=entry+5 ∧ d.mem 2=BitVec.ofNat w (src+2) ∧ d.mem 4=BitVec.ofNat w (dst+2) ∧
      ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → d.mem a =
        (if a=src then 0 else if a=dst then c.mem src else c.mem a) := by
  have i0 : P[entry]? = some (.load 0 2) := by simpa [relocatePageBlock] using link 0 (by omega)
  have i1 : P[entry+1]? = some (.store 4 0) := by simpa [relocatePageBlock] using link 1 (by omega)
  have i2 : P[entry+2]? = some (.store 2 8) := by simpa [relocatePageBlock] using link 2 (by omega)
  have i3 : P[entry+3]? = some (.add 2 2 6) := by simpa [relocatePageBlock] using link 3 (by omega)
  have i4 : P[entry+4]? = some (.add 4 4 6) := by simpa [relocatePageBlock] using link 4 (by omega)
  let s1 := c.assign 0 (c.mem src)
  let s2 := s1.assign dst (c.mem src)
  let s3 := s2.assign src 0
  let s4 := s3.assign 2 (BitVec.ofNat w (src+2))
  let s5 := s4.assign 4 (BitVec.ofNat w (dst+2))
  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp [step,hp,i0,hs,s1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sw]
  have r2 : run P ω c 2 = s2 := by
    rw [next c 1,r1]
    have pc : s1.pc=entry+1 := by simp [s1,Config.assign,hp]
    have d4 : (s1.mem 4).toNat=dst := by simp [s1,Config.assign,hd,Nat.mod_eq_of_lt dw]
    have data : s1.mem 0=c.mem src := by simp [s1,Config.assign]
    simp [step,pc,i1,d4,data,s2]
  have frame2 (a : ℕ) (nz : a≠0) (dd : a≠dst) : s2.mem a = c.mem a := by
    simp [s2,s1,Config.assign,Function.update_of_ne dd,Function.update_of_ne nz]
  have frame3 (a : ℕ) (nz : a≠0) (dd : a≠dst) (ss : a≠src) : s3.mem a = c.mem a := by
    simpa [s3,Config.assign,Function.update_of_ne ss] using frame2 a nz dd
  have r3 : run P ω c 3 = s3 := by
    rw [next c 2,r2]
    have pc : s2.pc=entry+2 := by simp [s2,s1,Config.assign,hp,Nat.add_assoc]
    have sp : (s2.mem 2).toNat=src := by
      rw [frame2 2 (by decide) (by omega),hs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sw]
    have zero : s2.mem 8=0 := (frame2 8 (by decide) (by omega)).trans h8
    simp [step,pc,i2,sp,zero,s3]
  have r4 : run P ω c 4 = s4 := by
    rw [next c 3,r3]
    have pc : s3.pc=entry+3 := by simp [s3,s2,s1,Config.assign,hp,Nat.add_assoc]
    have p2 := (frame3 2 (by decide) (by omega) (by omega)).trans hs
    have d6 := (frame3 6 (by decide) (by omega) (by omega)).trans h6
    simp [step,pc,i3,p2,d6,s4,BitVec.ofNat_add_ofNat]
  have r5 : run P ω c 5 = s5 := by
    rw [next c 4,r4]
    have pc : s4.pc=entry+4 := by simp [s4,s3,s2,s1,Config.assign,hp,Nat.add_assoc]
    have p4 : s4.mem 4=BitVec.ofNat w dst := by
      simpa [s4,Config.assign] using (frame3 4 (by decide) (by omega) (by omega)).trans hd
    have d6 : s4.mem 6=BitVec.ofNat w 2 := by
      simpa [s4,Config.assign] using (frame3 6 (by decide) (by omega) (by omega)).trans h6
    simp [step,pc,i4,p4,d6,s5,BitVec.ofNat_add_ofNat]
  dsimp only
  rw [r5]
  refine ⟨by simp [s5,s4,s3,s2,s1,Config.assign,hp,Nat.add_assoc],
    by simp [s5,s4,Config.assign],by simp [s5,Config.assign],?_⟩
  intro a h0 h2 h4
  simp only [s5,s4,s3,s2,s1,Config.assign,Function.update_of_ne h4,Function.update_of_ne h2]
  by_cases aS : a=src
  · simp [aS]
  · rw [Function.update_of_ne aS,if_neg aS]
    by_cases aD : a=dst
    · simp [aD]
    · simp [Function.update_of_ne h0,aD]

private theorem sweep {P : Program} {w : ℕ} (ω : ℕ → BitVec w) (m entry : ℕ) (c : Config w)
    (src dst moved retired : ℕ)
    (link : ∀ i < 5*m+2, P[entry+i]? = (relocatePageBlock m)[i]?)
    (hp : c.pc=entry) (hs : c.mem 2=BitVec.ofNat w src)
    (hd : c.mem 4=BitVec.ofNat w dst) (h6 : c.mem 6=BitVec.ofNat w 2)
    (h8 : c.mem 8=0) (hm : (c.mem 10).toNat = moved) (hr : (c.mem 12).toNat = retired)
    (mo : moved%2=1) (ro : retired%2=1) (sl : 16 ≤ src) (dl : 16 ≤ dst)
    (se : src%2=0) (de : dst%2=0)
    (sep : src = dst ∨ src+2*m ≤ dst ∨ dst+2*m ≤ src)
    (safe : ∀ i < m, src+2*i < 2^w ∧ dst+2*i < 2^w) :
    let d := run P ω c (5*m+2)
    d.mem 2=BitVec.ofNat w (src+2*m) ∧ d.mem 4=BitVec.ofNat w (dst+2*m) ∧
      ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → d.mem a =
        relocatedRead c.mem src dst m moved retired (c.mem 14) a := by
  induction m generalizing entry c src dst with
  | zero =>
    have i0 : P[entry]? = some (.store 10 14) := by simpa [relocatePageBlock] using link 0 (by decide)
    have i1 : P[entry+1]? = some (.store 12 8) := by simpa [relocatePageBlock] using link 1 (by decide)
    let s1 := c.assign moved (c.mem 14)
    let s2 := s1.assign retired 0
    have r1 : run P ω c 1 = s1 := by
      change step P ω c = _
      simp [step,hp,i0,hm,s1]
    have r2 : run P ω c 2 = s2 := by
      rw [next c 1,r1]
      have hpc : s1.pc=entry+1 := by simp [s1,Config.assign,hp]
      have rd : (s1.mem 12).toNat=retired := by
        simpa [s1,Config.assign,Function.update_of_ne (by omega : 12≠moved)] using hr
      have zero : s1.mem 8=0 := by
        simpa [s1,Config.assign,Function.update_of_ne (by omega : 8≠moved)] using h8
      simp [step,hpc,i1,rd,zero,s2]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,r2]
    refine ⟨?_,?_,?_⟩
    · simpa [s2,s1,Config.assign,Function.update_of_ne (by omega : 2≠retired),
        Function.update_of_ne (by omega : 2≠moved)] using hs
    · simpa [s2,s1,Config.assign,Function.update_of_ne (by omega : 4≠retired),
        Function.update_of_ne (by omega : 4≠moved)] using hd
    · intro a _ _ _
      have emptyS : ¬inPage a src 0 := by unfold inPage; omega
      have emptyD : ¬inPage a dst 0 := by unfold inPage; omega
      simp only [relocatedRead,if_neg emptyS,if_neg emptyD]
      by_cases ar : a=retired <;> by_cases am : a=moved <;>
        simp [s2,s1,Config.assign,Function.update,ar,am]
  | succ m ih =>
    obtain ⟨sw,dw⟩ := safe 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at sw dw
    let d := run P ω c 5
    obtain ⟨at5,p2,p4,one⟩ := first_word (ω:=ω) c src dst link hp hs hd h6 h8 sl dl sw dw
    have stable (a : ℕ) (ha : a=6 ∨ a=8 ∨ a=10 ∨ a=12 ∨ a=14) : d.mem a = c.mem a := by
      rw [show d.mem a = _ from one a (by omega) (by omega) (by omega)]
      simp only [if_neg (by omega : a≠src),if_neg (by omega : a≠dst)]
    have tail (i : ℕ) (hi : i < 5*m+2) :
        P[entry+5+i]? = (relocatePageBlock m)[i]? := by
      have he : entry+5+i = entry+(i+5) := by omega
      rw [he,link (i+5) (by omega)]
      simp [relocatePageBlock]
    have inner := ih (entry+5) d (src+2) (dst+2) tail at5 p2 p4
      ((stable 6 (by simp)).trans h6) ((stable 8 (by simp)).trans h8)
      (by rw [stable 10 (by simp),hm]) (by rw [stable 12 (by simp),hr])
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by obtain ⟨a,b⟩ := safe (i+1) (by omega); constructor <;> omega)
    obtain ⟨r2,r4,data⟩ := inner
    have ticks : 5*(m+1)+2=5+(5*m+2) := by omega
    rw [ticks,advance]
    refine ⟨?_,?_,?_⟩
    · convert r2 using 1
      congr 1
      omega
    · convert r4 using 1
      congr 1
      omega
    · intro a h0 h2 h4
      rw [show (run P ω (run P ω c 5) (5*m+2)).mem a = _ from data a h0 h2 h4,
        stable 14 (by simp)]
      exact advance_page_word c.mem d.mem src dst m moved retired (c.mem 14)
        sl dl se de sep one a h0 h2 h4

theorem solution : RelocatePageSpec := by
  intro P entry m link w ω c src dst moved retired hp hs hd h6 h8 hm hr mo ro sl dl se de sep safe
  obtain ⟨p2,p4,data⟩ := sweep ω m entry c src dst moved retired link
    hp hs hd h6 h8 hm hr mo ro sl dl se de sep safe
  have final := prefix_run (ω:=ω) c link hp (5*m+2) le_rfl
  refine ⟨final.1,p2,p4,data,?_⟩
  intro t ht
  obtain ⟨_,inp,out,coin,space⟩ := prefix_run (ω:=ω) c link hp t ht
  refine ⟨inp,out,coin,space.trans ?_⟩
  gcongr
