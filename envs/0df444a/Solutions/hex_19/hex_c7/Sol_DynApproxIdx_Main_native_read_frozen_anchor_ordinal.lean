-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_frozen_anchor_ordinal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:34:07.391239+00:00
-- url     : https://prove2.me/submissions/2e168937-dcc0-49cc-abb6-27a4ea92faea

import Definitions.hex_15.hex_09.Def_DynApproxIdx_Main_NativeReadFrozenOrdinal
import Theorems.hex_b1.hex_a2.Thm_DynApproxIdx_Main_native_measured_anchor_lookup
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeReadFrozenOrdinal
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (observe)
open DynApproxIdx.Main.MeasuredAnchorRAMLookup (choose gapPayload encode Axis)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩
private theorem putReg {R r v : ℕ} {s : NatState} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem smallLoad {R p offset value : ℕ} {s : NatState} (pAt : s.mem 50=p) (lo : 128 ≤ p)
    (hi : p+offset<R) (hit : s.mem (p+offset)=value) (valueFit : value<R) :
    (.load (reg 50+Expr.lit offset) : Expr).small R s.mem ∧
    (.load (reg 50+Expr.lit offset) : Expr).eval s.mem=value := by
  have addr : (reg 50+Expr.lit offset).eval s.mem=p+offset := by change s.mem 50+offset=p+offset;rw [pAt]
  refine ⟨⟨⟨onReg (by decide) (by omega) pAt,by change offset<R;omega⟩,?_,?_⟩,?_⟩
  · rw [addr];exact .inr (by omega)
  · change s.mem ((reg 50+Expr.lit offset).eval s.mem)<R
    rw [addr,hit];exact valueFit
  · change s.mem ((reg 50+Expr.lit offset).eval s.mem)=_
    rw [addr,hit]
private theorem picked (t : MeasuredAnchorRAMLookup.Tree) (off q : ℕ) :
    (choose .rows .letters off q t).item∈MeasuredAnchorRAMLookup.contents t := by
  induction t generalizing off q with
  | leaf x=>simp [choose,MeasuredAnchorRAMLookup.contents]
  | fork a b ihA ihB=>
    unfold choose MeasuredAnchorRAMLookup.contents
    apply List.mem_append.mpr
    split
    · exact .inl (ihA _ _)
    · exact .inr (ihB _ _)

private theorem allPayload (t : FrozenAnchorCoordinates.Node) (x : MeasuredAnchorRAMLookup.Payload)
    (hx : x∈MeasuredAnchorRAMLookup.contents (encode gapPayload t)) :
    x.first=x.letters ∧ x.second=x.live ∧ x.live≤1 := by
  induction t with
  | leaf g _ =>
    have eq : x=gapPayload g := by simpa [encode,MeasuredAnchorRAMLookup.contents] using hx
    subst x
    cases he : g.alive <;> simp [gapPayload,he]
  | two _ _ _ a b ia ib =>
    simp only [encode,MeasuredAnchorRAMLookup.contents,List.mem_append] at hx
    exact hx.elim ia ib
  | three _ _ _ a b c ia ib ic =>
    simp only [encode,MeasuredAnchorRAMLookup.contents,List.mem_append] at hx
    exact hx.elim ia (Or.elim · ib ic)

private theorem skipBound (t : MeasuredAnchorRAMLookup.Tree) (off q : ℕ) :
    (choose .rows .letters off q t).skipped ≤ off+MeasuredAnchorRAMLookup.weight .letters t := by
  induction t generalizing off q with
  | leaf x=>simp [choose]
  | fork a b ia ib =>
    simp only [choose,MeasuredAnchorRAMLookup.weight]
    split
    · exact (ia _ _).trans (by omega)
    · have h := ib (off+MeasuredAnchorRAMLookup.weight .letters a)
        (q-MeasuredAnchorRAMLookup.weight .rows a)
      omega

theorem solution : NativeReadFrozenOrdinal.Spec := by
  intro σ w h root rank pc node P η c good stored rootAt rankAt rankFit width1 width2 entry placed
  change At P pc (locator.emit.code pc ++ readFields.emit.code (tailAt pc)) at placed
  have first := leftAt placed
  have last := afterAt placed
  rw [blen] at last
  obtain ⟨a,rate,pc₁,_,skipped,leaf,ai,ao,mem,early₁,coin₁⟩:=
    (native_measured_anchor_lookup .rows .letters).1 (encode gapPayload node) σ w (observe c) root rank stored rootAt rankAt rankFit
      width1 P η pc c entry first ⟨fun _ _=>rfl,rfl,rfl⟩
  let u:=run P η c a
  let s:=observe u
  let target:=choose .rows .letters 0 rank (encode gapPayload node)
  obtain ⟨⟨floor,leafFit,weights⟩,_,firstWord,secondWord,firstFit,secondFit⟩:=leaf
  have bounds := (native_measured_anchor_lookup .rows .letters).2.2.2 h node good
  have equal := bounds.2 0 rank
  have equals : target.item.first=target.item.letters ∧ target.item.second=target.item.live ∧ target.item.live≤1 :=
    allPayload node target.item (picked (encode gapPayload node) 0 rank)
  have skipFit : target.skipped<cap σ := by
    have le := skipBound (encode gapPayload node) 0 rank
    have size : MeasuredAnchorRAMLookup.weight .letters (encode gapPayload node)<cap σ := by
      cases node <;> exact (stored.1.2.2 .letters).2
    exact (by simpa [target] using le : target.skipped≤MeasuredAnchorRAMLookup.weight .letters (encode gapPayload node)).trans_lt size
  have capLeaf : s.mem 50+8<cap σ := leafFit
  have floorLeaf : 128 ≤ s.mem 50 := floor
  let x:=s.put 53 target.item.first
  let y:=x.put 54 target.item.second
  let d:=y.put 53 (target.skipped+target.item.first)
  have ex₁ := smallLoad (R:=cap σ) (s:=s) (p:=s.mem 50) (offset:=4) rfl floorLeaf (by omega) firstWord firstFit
  have ex₂ := smallLoad (R:=cap σ) (s:=x) (p:=s.mem 50) (offset:=5)
    (updateAway _ _ _ _ (by decide)) floorLeaf (by omega)
    ((updateAway _ _ _ _ (by omega)).trans secondWord) secondFit
  have s53 : y.mem 53=target.item.first := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
  have s52 : y.mem 52=target.skipped := (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans skipped)
  have ex₃ : (reg 52+reg 53 : Expr).eval y.mem=target.skipped+target.item.first := by change y.mem 52+y.mem 53=_;rw [s52,s53]
  have work : BEval (cap σ) readFields s 3 d :=
    .seq (putReg ex₁.1 ex₁.2) (.seq (putReg ex₂.1 ex₂.2)
      (putReg (e:=reg 52+reg 53) ⟨onReg (by decide) skipFit s52,onReg (by decide) firstFit s53⟩ ex₃))
  have room : readFields.room := by dsimp [readFields,Cmd.room,Expr.need];decide
  obtain ⟨b,stepBound,pc₂,agree,early₂,coin₂⟩:=native_command_link readFields room σ w width2 s d 3 work P η (tailAt pc) u pc₁ last
    ⟨fun _ _=>rfl,rfl,rfl⟩
  let out:=run P η u b
  have final : run P η c (a+b)=out := consecutive P η c a b
  have coord : (out.mem 53).toNat=(FrozenAnchorCoordinates.readTree 0 rank node).1.1 :=
    (agree.mem 53 (.inl (by decide))).trans ((updateAt _ _ _).trans (by rw [equals.1];exact congrArg Prod.fst equal))
  have flag : (out.mem 54).toNat=(if (FrozenAnchorCoordinates.readTree 0 rank node).1.2 then 1 else 0) := by
    have tag : (out.mem 54).toNat=target.item.live :=
      (agree.mem 54 (.inl (by decide))).trans
        ((updateAway _ _ _ _ (by decide)).trans ((updateAt _ _ _).trans equals.2.1))
    have flagEq : decide (target.item.live=1)=(FrozenAnchorCoordinates.readTree 0 rank node).1.2 := congrArg Prod.snd equal
    rw [tag,←flagEq]
    have atMost := equals.2.2
    have state : target.item.live=0 ∨ target.item.live=1 := by omega
    rcases state with value|value <;> simp [value]
  refine ⟨a+b,?_,final ▸ pc₂,final ▸ coord,final ▸ flag,final ▸ (agree.input.trans ai),final ▸ (agree.output.trans ao),
    ?_,?_,?_⟩
  · exact Nat.add_le_add (rate.trans (Nat.mul_le_mul_left _ (by have := bounds.1;omega))) stepBound
  · rw [final]
    intro i atI miss
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at miss
    obtain ⟨h50,h51,h52,h53,h54⟩:=miss
    have same : d.mem i=s.mem i :=
      (updateAway y 53 i _ h53).trans ((updateAway x 54 i _ h54).trans (updateAway s 53 i _ h53))
    exact (BitVec.eq_of_toNat_eq ((agree.mem i atI).trans same)).trans (mem i atI h50 h51 h52)
  · intro j h
    by_cases earlier : j<a
    · exact early₁ _ earlier
    · rw [show j=a+(j-a) by omega,consecutive];exact (early₂ _ (by omega)).2.2
  · intro j h
    by_cases before : j≤a
    · exact coin₁ _ before
    · rw [show j=a+(j-a) by omega,consecutive];exact ((coin₂ _ (by omega)).1).trans (coin₁ _ le_rfl)
