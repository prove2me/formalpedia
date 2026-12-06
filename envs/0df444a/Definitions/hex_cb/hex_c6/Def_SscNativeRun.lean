-- Prove2me | Definitions.hex_cb.hex_c6.Def_SscNativeRun
-- name    : SscNativeRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:57.041456+00:00
-- url     : https://prove2.me/theorems/cbc6503b-061e-5ecf-9904-b42734addb76
-- title:
--   Runs of a vertex machine in private stacks
-- statement:
--   Every native transition is simulated within the visited tape interval, including an immediate halt.

import Definitions.hex_59.hex_06.Def_SscNativeControl

namespace Ssc.NativeStack

open StackCode OAI.Algorithms.SubexponentialSAT

private theorem putSize {k} (bank : Banks k) (i : Fin k) (w : List Bool) :
    (pack (Function.update bank i w)).length≤(pack bank).length+w.length := by
  have map : (fun j => (Function.update bank i w j).length)=Function.update (fun j=>(bank j).length) i w.length := by
    funext j
    by_cases h : j=i <;> simp [h,Function.update_of_ne]
  rw [BitControl.wordSize,BitControl.wordSize,map,Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j => (bank j).length) (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private theorem lengthBits (s : List Symbol) : (bodyBits s).length=2*s.length := by
  simpa [bodyBits,binaryTape] using binary_length s

theorem frameWordSize {k} (p : Ports k) (bank : Banks k) (l r : List Bool) :
    (pack (frame p bank l r)).length≤(pack bank).length+l.length+r.length := by
  have a := putSize bank p.left l
  have b := putSize (Function.update bank p.left l) p.right r
  unfold frame; omega

theorem frameSize {k} (p : Ports k) (bank : Banks k) (T : Tape) {lo hi pos}
    (bounded : Bounded T lo hi pos) :
    (pack (frame p bank (bodyBits T.left) (bodyBits T.right))).length≤
      (pack bank).length+2*(hi-lo+1).toNat := by
  have hl := putSize bank p.left (bodyBits T.left)
  have hr := putSize (Function.update bank p.left (bodyBits T.left)) p.right (bodyBits T.right)
  rw [lengthBits] at hl hr
  obtain ⟨l,r⟩ := bounded
  change _≤_ at l r
  unfold frame; omega

theorem peakTrace {k} {Q : Type} {P : Program k Q} {a b : Q × Banks k} {n u}
    (tr : Computation.Trace (exec P) n a b) (cap : (pack a.2).length+n≤u) :
    Run P u a n b := by
  induction tr with
  | refl => exact .stop _ (by omega)
  | @cons n a b c step tail ih =>
    have grow := BitControl.growth step
    exact .next (by omega) step (ih (by omega))

private theorem firstPosition {q t lo hi x y} {M : Machine q} (seg : Segment M lo hi x t y) :
    lo≤x.2 ∧ x.2≤hi := by cases seg <;> assumption

theorem simulateSegment {k q n lo hi x y} (p : Ports k) (M : Machine q) (bank : Banks k)
    (seg : Segment M lo hi x n y) : ∀ (i : Fin (q+1)) (T : Tape),
      x.1=(native i T x.2).1 → Bounded T lo hi x.2 →
      ∃ (j : Fin (q+1)) (last : Tape), y.1=(native j last y.2).1 ∧ Bounded last lo hi y.2 ∧
      ∃ t≤4*n, Run (interpreter p M) ((pack bank).length+2*(hi-lo+1).toNat+4)
        (snapshot p bank i T) t (snapshot p bank j last) := by
  induction seg with
  | stop x hh =>
    intro i T cfg span
    exact ⟨i,T,cfg,span,0,by omega,.stop _ ((frameSize p bank T span).trans (by omega))⟩
  | @cons x mid y n bound step tail ih =>
    intro i T cfg span
    have src : x=native i T x.2 := Prod.ext cfg rfl
    cases act : M i T.head with
    | none =>
      have impossible : advance M (native i T x.2)=none := by
        simp [advance,native,Turing.TM0.step,show (realize T).head=T.head from rfl,act]
      rw [←src] at impossible
      simp [step] at impossible
    | some op =>
      obtain ⟨j,op⟩ := op
      have after := actualStep M i j T x.2 op act
      rw [←src,step] at after
      have next := Option.some.inj after
      have position : mid.2=x.2+offset op := congrArg Prod.snd next
      have ok := firstPosition tail
      have bound' : Bounded (perform T op) lo hi mid.2 := by
        rw [position] at ok ⊢
        exact nextBound T op span ok.1 ok.2
      have head' : mid.1=(native j (perform T op) mid.2).1 := by rw [position]; exact congrArg Prod.fst next
      obtain ⟨r,last,equal,room,t₂,c₂,sub⟩ := ih j (perform T op) head' bound'
      obtain ⟨t₁,c₁,small⟩ := executeNativeStep p M bank i j T op act
      have initial := frameSize p bank T span
      have source : (pack (snapshot p bank i T).2).length+t₁≤(pack bank).length+2*(hi-lo+1).toNat+4 := by
        change (pack (frame p bank (bodyBits T.left) (bodyBits T.right))).length+t₁≤_
        omega
      exact ⟨r,last,equal,room,t₁+t₂,by omega,(peakTrace small source).concatenate sub⟩


theorem widenRun {k} {Q : Type} {P : Program k Q} {a b : Q × Banks k} {n u w}
    (run : Run P u a n b) (le : u≤w) : Run P w a n b := by
  induction run with
  | stop z hb => exact .stop z (hb.trans le)
  | next hb step tail ih => exact .next (hb.trans le) step ih

private theorem checkedPrefix (bs : List Bool) (w : List Symbol)
    (at_ : ∀ i : Fin bs.length, (w[i.val]?).getD .blank=bit bs[i.val])
    (sep : (w[bs.length]?).getD .blank=.sep) : ∃ rest, w=bs.map bit++Symbol.sep::rest := by
  induction bs generalizing w with
  | nil =>
    cases w with
    | nil => simp at sep
    | cons x xs => exact ⟨xs,by simpa using sep⟩
  | cons x xs ih =>
    cases w with
    | nil => simp at sep
    | cons y ys =>
      have first : y=bit x := at_ 0
      obtain ⟨rest,h⟩ := ih ys (fun i => by simpa using at_ i.succ) (by simpa using sep)
      exact ⟨rest,by simp [first,h]⟩

theorem reported {q} (i : Fin (q+1)) (t : Tape) (pos : ℤ) (bits : List Bool)
    (out : outputAt (native i t pos).1 bits) : ∃ rest, t.head::t.right=bits.map bit++Symbol.sep::rest := by
  apply checkedPrefix
  · intro j
    simpa only [native,realize,Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,
      List.getI_eq_getElem?_getD,show (default : Symbol)=.blank from rfl,Fin.getElem_fin,bit] using out.1 j
  · simpa only [native,realize,Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,
      List.getI_eq_getElem?_getD,show (default : Symbol)=.blank from rfl] using out.2

end Ssc.NativeStack


