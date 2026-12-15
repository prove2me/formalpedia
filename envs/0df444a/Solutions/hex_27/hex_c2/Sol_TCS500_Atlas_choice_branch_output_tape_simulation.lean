-- Prove2me | solution 1 for TCS500.Atlas.choice_branch_output_tape_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:45:35.524899+00:00
-- url     : https://prove2.me/submissions/a1987b25-7919-4590-9496-8b53356e0084

import Mathlib
import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

open AtlasA
namespace BranchComposition

private abbrev Table (Q S I : Type) := Q → InSym → (I → S) → Branch (Operation Q S I)
/-- The fields that can affect subsequent operations or the observed answer and output.
Only the length of the choice trail is consulted by the transition semantics. -/
private structure Snap (Q S I : Type) where
  q : Q
  p : Int
  hd : I → Int
  cell : I → Int → S
  used : Nat
  out : Bits

private def blank {Q S I : Type} (q : Q) (s : S) : Snap Q S I :=
  ⟨q,0,fun _ => 0,fun _ _ => s,0,[]⟩
private def clamp (x : Bits) (p : Int) (d : Motion) :=
  max 0 (min ((x.length+1 : Nat) : Int) (shift p d))
private def put (e : Option Bool) (out : Bits) := match e with
  | none => out | some b => b :: out
private def next {Q S I : Type} (x : Bits) (s : Snap Q S I) (n : Nat)
    (q : Q) (d : Motion) (wr : I → S) (mv : I → Motion) (e : Option Bool) : Snap Q S I :=
  ⟨q,clamp x s.p d,fun i => shift (s.hd i) (mv i),
   fun i j => if j=s.hd i then wr i else s.cell i j,n,put e s.out⟩
private def pick {A : Type} (ch : Nat → Bool) (n : Nat) : Branch A → A × Nat
  | .one a => (a,n)
  | .two a b => (if ch n then b else a,n+1)
private def readAt {Q S I : Type} (s : Snap Q S I) := fun i => s.cell i (s.hd i)
private def eval {Q S I : Type} (T : Table Q S I) (x : Bits) (ch : Nat → Bool) :
    Nat → Snap Q S I → Option (Bool × Bits)
  | 0,_ => none
  | k+1,s =>
    let (op,n) := pick ch s.used (T s.q (symbolAt x s.p) (fun i => s.cell i (s.hd i)))
    match op with
    | .halt b => some (b,s.out.reverse)
    | .step q d wr mv e => eval T x ch k (next x s n q d wr mv e)
private def snap {M : TM} (c : Config M) : Snap (Fin (M.states+1)) (Fin (M.symbols+1)) (Fin M.tapes) :=
  ⟨c.q,c.p,c.head,c.tape,c.trail.length,c.outRev⟩
private def obs (r : Result) := (r.yes,r.output)
private theorem native (M : TM) (x : Bits) (ch : Nat → Bool) (k : Nat) (s : Config M) :
    (M.exec x ch k s).map obs = eval M.table x ch k (snap s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [TM.exec,eval]
    dsimp only [snap,readAt]
    cases h : M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op => cases op <;> first | rfl | apply ih
    | two a b =>
      cases hch : ch s.trail.length <;> simp [hch,pick] <;>
        first | (cases a <;> first | rfl | apply ih) | (cases b <;> first | rfl | apply ih)

private def bmap {A B : Type} (f : A → B) : Branch A → Branch B
  | .one a => .one (f a)
  | .two a b => .two (f a) (f b)
private theorem pick_map {A B : Type} (f : A → B) (br : Branch A) (ch : Nat → Bool) (n : Nat) :
    pick ch n (bmap f br) = (f (pick ch n br).1,(pick ch n br).2) := by
  cases br <;> simp [bmap,pick]; split <;> rfl

private def transportOp {Q S I A B J : Type} (q : Q ≃ A) (s : S ≃ B) (i : I ≃ J) :
    Operation Q S I → Operation A B J
  | .halt b => .halt b
  | .step v d wr mv e => .step (q v) d (fun j => s (wr (i.symm j))) (fun j => mv (i.symm j)) e
private def transport {Q S I A B J : Type} (q : Q ≃ A) (s : S ≃ B) (i : I ≃ J) (T : Table Q S I) :
    Table A B J := fun v a rd =>
  bmap (transportOp q s i) (T (q.symm v) a fun j => s.symm (rd (i j)))
private def reindex {Q S I A B J : Type} (q : Q ≃ A) (s : S ≃ B) (i : I ≃ J)
    (c : Snap Q S I) : Snap A B J :=
  ⟨q c.q,c.p,fun j => c.hd (i.symm j),fun j z => s (c.cell (i.symm j) z),c.used,c.out⟩
private theorem reindex_next {Q S I A B J : Type} (q : Q ≃ A) (s : S ≃ B) (i : I ≃ J)
    (x : Bits) (c : Snap Q S I) (n v d wr mv e) :
    next x (reindex q s i c) n (q v) d (fun j => s (wr (i.symm j))) (fun j => mv (i.symm j)) e =
      reindex q s i (next x c n v d wr mv e) := by
  dsimp only [next,reindex]
  congr 1
  funext j z
  split <;> simp_all
private theorem eval_transport {Q S I A B J : Type} (q : Q ≃ A) (s : S ≃ B) (i : I ≃ J)
    (T : Table Q S I) (x : Bits) (ch : Nat → Bool) (k : Nat) (c : Snap Q S I) :
    eval (transport q s i T) x ch k (reindex q s i c) = eval T x ch k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [eval,eval]
    dsimp only [transport,reindex,readAt]
    simp only [Equiv.symm_apply_apply,pick_map]
    generalize pick ch c.used (T c.q (symbolAt x c.p) fun j => c.cell j (c.hd j)) = p
    obtain ⟨op,n⟩ := p
    cases op with
    | halt => rfl
    | step v d wr mv e =>
      change eval _ _ _ k (next x (reindex q s i c) n _ _ _ _ _) = _
      rw [reindex_next]
      exact ih _

private noncomputable def pointed {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    A ≃ Fin (Fintype.card A - 1 + 1) :=
  let nz : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  let e := Fintype.equivFinOfCardEq (by omega : Fintype.card A = Fintype.card A - 1 + 1)
  e.trans (Equiv.swap (e a) 0)
private theorem pointed_zero {A : Type} [Fintype A] [DecidableEq A] (a : A) : pointed a a = 0 := by
  simp [pointed]
/-- Encode the finite state, alphabet, and tape types into the native Atlas indices.
The designated entry state and blank symbol both receive index zero. -/
private noncomputable def compile {Q S I : Type} [Fintype Q] [Fintype S] [Fintype I]
    [DecidableEq Q] [DecidableEq S] (q : Q) (s : S) (T : Table Q S I) : TM :=
  ⟨Fintype.card Q - 1,Fintype.card S - 1,Fintype.card I,
    transport (pointed q) (pointed s) (Fintype.equivFin I) T⟩
private theorem compiled {Q S I : Type} [Fintype Q] [Fintype S] [Fintype I]
    [DecidableEq Q] [DecidableEq S] (q : Q) (s : S) (T : Table Q S I) (x : Bits) (ch) (k) :
    let M := compile q s T
    (M.exec x ch k (initial M)).map obs = eval T x ch k (blank q s) := by
  dsimp only
  rw [native]
  have hi : snap (initial (compile q s T)) =
      reindex (pointed q) (pointed s) (Fintype.equivFin I) (blank q s) := by
    simp [snap,initial,reindex,blank,pointed_zero]; rfl
  rw [hi]
  apply eval_transport

private abbrev QN (M : TM) := Fin (M.states+1)
private abbrev SN (M : TM) := Fin (M.symbols+1)
private abbrev IX (M : TM) := Fin M.tapes
private abbrev NS (M : TM) := Snap (QN M) (SN M) (IX M)
private inductive Phase (G V : TM) where
  | start | prod (q : QN G) | rewind | cons (q : QN V)
  deriving DecidableEq, Fintype
private inductive Cell where
  | right | left | bit (b : Bool)
  deriving DecidableEq, Fintype
private def Cell.sym : Cell → InSym
  | .left => .left | .right => .right | .bit b => .bit b
private abbrev Idx (G V : TM) := Option (IX G ⊕ IX V)
private abbrev Sym (G V : TM) := SN G × SN V × Cell
private abbrev CS (G V : TM) := Snap (Phase G V) (Sym G V) (Idx G V)
private abbrev CO (G V : TM) := Operation (Phase G V) (Sym G V) (Idx G V)
private abbrev gix {G V : TM} (i : IX G) : Idx G V := some (.inl i)
private abbrev vix {G V : TM} (i : IX V) : Idx G V := some (.inr i)

/-- Cell zero is the left marker. Bits occupy cells 1 through the word length.
The first untouched cell to their right acts as the right marker. -/
private def layout (w : Bits) (j : Int) : Cell :=
  if j = 0 then .left else if j < 0 then .right else
  match w[j.toNat-1]? with | some b => .bit b | none => .right
private theorem layout_read (w : Bits) (j : Int) (hj : 0 ≤ j) :
    (layout w j).sym = symbolAt w j := by
  by_cases hz : j=0
  · subst j; rfl
  have hp : 0 < j := by omega
  simp [layout,symbolAt,hz,not_lt.mpr hj,not_le.mpr hp]
  cases w[j.toNat-1]? <;> rfl
private theorem layout_append (w : Bits) (b : Bool) (j : Int) :
    layout (w++[b]) j = if j = (w.length : Int)+1 then .bit b else layout w j := by
  by_cases z : j=0
  · subst j; simp [layout]; omega
  by_cases neg : j<0
  · have hh : j ≠ (w.length : Int)+1 := by omega
    simp [layout,z,neg,hh]
  by_cases h : j = (w.length : Int)+1
  · have he : j.toNat-1 = w.length := by omega
    rw [if_pos h]; simp [layout,z,neg,he]
  · simp only [layout,z,neg,if_false,h,List.getElem?_append]
    by_cases lt : j.toNat-1 < w.length
    · simp [lt]
    · have hi : w.length < j.toNat-1 := by omega
      simp [lt,
        List.getElem?_eq_none (by simp; omega : [b].length ≤ j.toNat-1-w.length)]
private theorem layout_nonzero (w : Bits) (j : Int) (hj : j ≠ 0) : layout w j ≠ .left := by
  simp [layout,hj]; split <;> simp_all; split <;> simp

private def safeDir (a : Cell) (d : Motion) : Motion := match a,d with
  | .left,.left | .right,.right => .stay
  | _,d => d
private theorem safe_move (w : Bits) (j : Int) (d : Motion)
    (lo : 0 ≤ j) (hi : j ≤ (w.length : Int)+1) :
    shift j (safeDir (layout w j) d) = clamp w j d := by
  by_cases z : j=0
  · subst j; cases d <;> simp [layout,safeDir,shift,clamp]
  have nn := not_lt.mpr lo
  by_cases e : j=(w.length : Int)+1
  · have hh : w.length ≤ j.toNat-1 := by omega
    cases d <;> simp [layout,z,nn,safeDir,List.getElem?_eq_none hh,shift,clamp] <;> omega
  · have hh : j.toNat-1 < w.length := by omega
    cases d <;> simp [layout,z,nn,safeDir,List.getElem?_eq_getElem hh,shift,clamp] <;> omega

private def recordOp {G V : TM} (rd : Idx G V → Sym G V) :
    Operation (QN G) (SN G) (IX G) → CO G V
  | .halt _ => .step .rewind .stay rd (fun | none => .stay | _ => .stay) none
  | .step q d wr mv e => .step (.prod q) d
      (fun | none => match e with | none => rd none | some b => (0,0,.bit b)
           | some (.inl i) => (wr i,0,.right)
           | some (.inr i) => rd (vix i))
      (fun | none => if e.isSome then .right else .stay
           | some (.inl i) => mv i | some (.inr _) => .stay) none
private def consumeOp {G V : TM} (rd : Idx G V → Sym G V) :
    Operation (QN V) (SN V) (IX V) → CO G V
  | .halt b => .halt b
  | .step q d wr mv _ => .step (.cons q) .stay
      (fun | some (.inr i) => (0,wr i,.right) | j => rd j)
      (fun | none => safeDir (rd none).2.2 d
           | some (.inr i) => mv i | some (.inl _) => .stay) none
/-- The tape indexed by none is the output buffer. The two summands are the
producer and consumer work tapes. Rewinding preserves both banks. -/
private def table (G V : TM) : Table (Phase G V) (Sym G V) (Idx G V) :=
  fun q a rd => match q with
  | .start => .one (.step (.prod 0) .stay (fun | none => (0,0,.left) | j => rd j)
      (fun | none => .right | _ => .stay) none)
  | .prod g => bmap (recordOp rd) (G.table g a fun i => (rd (gix i)).1)
  | .rewind => .one (if (rd none).2.2 = .left then
      .step (.cons 0) .stay rd (fun | none => .stay | _ => .stay) none else
      .step .rewind .stay rd (fun | none => .left | _ => .stay) none)
  | .cons v => bmap (consumeOp rd) (V.table v (rd none).2.2.sym fun i => (rd (vix i)).2.1)

/-- The consumer work tapes remain blank while the producer runs and during rewind. -/
private structure Frame {G V : TM} (c : CS G V) (w : Bits) : Prop where
  vhead : ∀ i, c.hd (vix i) = 0
  vcell : ∀ i j, (c.cell (vix i) j).2.1 = 0
  mem : ∀ j, (c.cell none j).2.2 = layout w j
private structure GR {G V : TM} (c : CS G V) (s : NS G) : Prop extends Frame c s.out.reverse where
  state : c.q = .prod s.q
  pos : c.p = s.p
  oracle : c.used = s.used
  ghead : ∀ i, c.hd (gix i) = s.hd i
  gcell : ∀ i j, (c.cell (gix i) j).1 = s.cell i j
  cursor : c.hd none = (s.out.length : Int)+1
private structure VR {G V : TM} (w : Bits) (c : CS G V) (s : NS V) : Prop where
  state : c.q = .cons s.q
  cursor : c.hd none = s.p
  low : 0 ≤ s.p
  high : s.p ≤ (w.length : Int)+1
  mem : ∀ j, (c.cell none j).2.2 = layout w j
  vhead : ∀ i, c.hd (vix i) = s.hd i
  vcell : ∀ i j, (c.cell (vix i) j).2.1 = s.cell i j

private def idle {G V : TM} (x : Bits) (c : CS G V) (n : Nat) (q : Phase G V) (d : Motion) :=
  next x c n q .stay (readAt c) (fun | none => d | _ => .stay) none
private theorem idle_cell {G V : TM} (x : Bits) (c : CS G V) (n q d) (i j) :
    (idle x c n q d).cell i j = c.cell i j := by
  change (if j=c.hd i then c.cell i (c.hd i) else c.cell i j) = _
  split <;> simp_all
private theorem idle_frame {G V : TM} (x : Bits) {c : CS G V} {w : Bits} (F : Frame c w)
    (n q d) : Frame (idle x c n q d) w :=
  ⟨F.vhead,fun i j => by rw [idle_cell]; exact F.vcell i j,
    fun j => by rw [idle_cell]; exact F.mem j⟩

private def recordNext {G V : TM} (x : Bits) (c : CS G V) (n : Nat)
    (q : QN G) (d : Motion) (wr : IX G → SN G) (mv : IX G → Motion) (e : Option Bool) :=
  next x c n (.prod q) d
    (fun | none => match e with | none => readAt c none | some b => (0,0,.bit b)
         | some (.inl i) => (wr i,0,.right)
         | some (.inr i) => readAt c (vix i))
    (fun | none => if e.isSome then .right else .stay
         | some (.inl i) => mv i | some (.inr _) => .stay) none
private theorem record_rel {G V : TM} (x : Bits) {c : CS G V} {s : NS G}
    (R : GR c s) (n q d wr mv e) :
    GR (recordNext x c n q d wr mv e) (next x s n q d wr mv e) := by
  constructor
  · constructor
    · exact R.vhead
    · intro i j
      simp only [recordNext,next,readAt,vix]
      split <;> simp_all [R.vcell]
    · intro j
      cases e with
      | none =>
        simp only [recordNext,next,put,readAt]
        split <;> simp_all [R.mem]
      | some b =>
        simp only [recordNext,next,put,List.reverse_cons,layout_append,List.length_reverse]
        rw [R.cursor]
        split <;> simp_all [R.mem]
  · rfl
  · exact congrArg (fun p => clamp x p d) R.pos
  · rfl
  · intro i; change shift (c.hd (gix i)) (mv i) = _; rw [R.ghead]; rfl
  · intro i j; simp only [recordNext,next,gix]; rw [R.ghead]; split <;> simp_all [R.gcell]
  · cases e <;> simp [recordNext,next,put,R.cursor,shift]

private def consumeNext {G V : TM} (x : Bits) (c : CS G V) (n : Nat)
    (q : QN V) (d : Motion) (wr : IX V → SN V) (mv : IX V → Motion) :=
  next x c n (.cons q) .stay
    (fun | some (.inr i) => (0,wr i,.right) | j => readAt c j)
    (fun | none => safeDir (readAt c none).2.2 d
         | some (.inr i) => mv i | some (.inl _) => .stay) none
private theorem consume_rel {G V : TM} (x w : Bits) {c : CS G V} {s : NS V}
    (R : VR w c s) (n n' q d wr mv e) :
    VR w (consumeNext x c n q d wr mv) (next w s n' q d wr mv e) := by
  constructor
  · rfl
  · change shift (c.hd none) (safeDir (c.cell none (c.hd none)).2.2 d) = _
    rw [R.mem,R.cursor,safe_move w _ _ R.low R.high]; rfl
  · exact le_max_left _ _
  · change max _ (min _ _) ≤ _
    apply max_le <;> first | exact min_le_left _ _ | omega
  · intro j; simp only [consumeNext,next,readAt]; split <;> simp_all [R.mem]
  · intro i; change shift (c.hd (vix i)) _ = _; rw [R.vhead]; rfl
  · intro i j; simp only [consumeNext,next,vix]; rw [R.vhead]; split <;> simp_all [R.vcell]

private def action {Q S I : Type} (T : Table Q S I) (x : Bits) (ch : Nat → Bool)
    (s : Snap Q S I) := pick ch s.used (T s.q (symbolAt x s.p) (readAt s))
private def applyOp {Q S I : Type} (T : Table Q S I) (x : Bits) (ch : Nat → Bool)
    (k : Nat) (s : Snap Q S I) (n : Nat) : Operation Q S I → Option (Bool × Bits)
  | .halt b => some (b,s.out.reverse)
  | .step q d wr mv e => eval T x ch k (next x s n q d wr mv e)
private theorem eval_step {Q S I : Type} (T : Table Q S I) (x : Bits) (ch : Nat → Bool)
    (k : Nat) (s : Snap Q S I) {op n} (h : action T x ch s = (op,n)) :
    eval T x ch (k+1) s = applyOp T x ch k s n op := by
  rw [eval]
  change (match (action T x ch s).1 with
    | .halt b => some (b,s.out.reverse)
    | .step q d wr mv e => eval T x ch k (next x s (action T x ch s).2 q d wr mv e)) = _
  rw [h]; cases op <;> rfl

private theorem record_act {G V : TM} (x : Bits) (ch) {c : CS G V} {s : NS G}
    (R : GR c s) :
    action (table G V) x ch c = (recordOp (readAt c) (action G.table x ch s).1,
      (action G.table x ch s).2) := by
  have hr : (fun i => (readAt c (gix i)).1) = readAt s := by
    funext i; simp [readAt,R.gcell,R.ghead]
  simp only [action,R.state,table,R.pos,R.oracle,hr,pick_map]
private theorem consume_act {G V : TM} (x w : Bits) (ch) {c : CS G V} {s : NS V}
    (R : VR w c s) (hdet : Deterministic V) :
    ∃ op, action V.table w (fun _ => false) s = (op,s.used) ∧
      action (table G V) x ch c = (consumeOp (readAt c) op,c.used) := by
  obtain ⟨op,ho⟩ := hdet s.q (symbolAt w s.p) (readAt s)
  have hr : (fun i => (readAt c (vix i)).2.1) = readAt s := by
    funext i; simp [readAt,R.vcell,R.vhead]
  have ha : (readAt c none).2.2.sym = symbolAt w s.p := by
    change (c.cell none (c.hd none)).2.2.sym = _
    rw [R.mem,R.cursor,layout_read _ _ R.low]
  exact ⟨op,by simp [action,ho,pick],by simp [action,R.state,table,ha,hr,ho,bmap,pick]⟩
/-- Once the buffer is ready, each deterministic consumer instruction costs one step. -/
private theorem consume_eval {G V : TM} (hdet : Deterministic V) (x w : Bits) (ch)
    (k : Nat) {s : NS V} {c : CS G V} (R : VR w c s) {b y}
    (H : eval V.table w (fun _ => false) k s = some (b,y)) :
    ∃ z, eval (table G V) x ch k c = some (b,z) := by
  induction k generalizing s c with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨op,hs,hc⟩ := consume_act x w ch R hdet
    rw [eval_step _ _ _ _ _ hs] at H
    rw [eval_step _ _ _ _ _ hc]
    cases op with
    | halt a =>
      change some (a,s.out.reverse) = some (b,y) at H
      cases H; exact ⟨_,rfl⟩
    | step q d wr mv e =>
      exact ih (consume_rel x w R _ _ q d wr mv e) H

private theorem rewind_eval {G V : TM} (hdet : Deterministic V) (x w : Bits) (ch)
    (u : Nat) {b y} (H : eval V.table w (fun _ => false) u (blank 0 0) = some (b,y))
    (j : Nat) {c : CS G V} (hq : c.q = .rewind) (hc : c.hd none = (j : Int)) (F : Frame c w) :
    ∃ z, eval (table G V) x ch (u+j+1) c = some (b,z) := by
  induction j generalizing c with
  | zero =>
    have hl : (readAt c none).2.2 = .left := by change (c.cell none (c.hd none)).2.2 = _; rw [F.mem,hc]; rfl
    have A : action (table G V) x ch c = (.step (.cons 0) .stay (readAt c) (fun | none => .stay | _ => .stay) none,c.used) := by
      simp [action,hq,table,hl,pick]
    rw [Nat.add_zero,eval_step _ _ _ _ _ A]
    let c' := idle x c c.used (.cons 0) .stay
    have F' := idle_frame x F c.used (.cons 0) .stay
    have R : VR w c' (blank 0 0) :=
      ⟨rfl,hc,by simp [blank],by simp [blank]; omega,F'.mem,F'.vhead,F'.vcell⟩
    obtain ⟨z,hz⟩ := consume_eval hdet x w ch u R H
    exact ⟨z,hz⟩
  | succ j ih =>
    have hl : (readAt c none).2.2 ≠ .left := by
      change (c.cell none (c.hd none)).2.2 ≠ _; rw [F.mem,hc]; apply layout_nonzero; omega
    have A : action (table G V) x ch c =
        (.step .rewind .stay (readAt c) (fun | none => .left | _ => .stay) none,c.used) := by
      simp [action,hq,table,hl,pick]
    rw [show u+(j+1)+1=(u+j+1)+1 by omega,eval_step _ _ _ _ _ A]
    apply ih (c := idle x c c.used .rewind .left) rfl _ (idle_frame x F _ _ _)
    change c.hd none - 1 = _; omega

/-- Charge one simulation step and at most one future rewind step per producer step.
The existing output prefix contributes its length to the remaining rewind cost. -/
private theorem producer_eval {G V : TM} (hdet : Deterministic V) (x : Bits) (ch) (t u : Nat)
    {s : NS G} {c : CS G V} (R : GR c s) {g w b y}
    (H : eval G.table x ch t s = some (g,w))
    (H₂ : eval V.table w (fun _ => false) u (blank 0 0) = some (b,y)) :
    ∃ k z, k ≤ 2*t + s.out.length + u + 1 ∧ eval (table G V) x ch k c = some (b,z) := by
  induction t generalizing c s with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op,n,hs⟩ : ∃ op n, action G.table x ch s = (op,n) := ⟨_,_,Prod.mk.eta.symm⟩
    have hc := record_act x ch R
    rw [hs] at hc
    rw [eval_step _ _ _ _ _ hs] at H
    cases op with
    | halt a =>
      change some (a,s.out.reverse) = some (g,w) at H
      cases H
      let c' := idle x c n .rewind .stay
      have cursor : c'.hd none = ((s.out.length+1 : Nat) : Int) := by
        change c.hd none = _; rw [R.cursor]; omega
      obtain ⟨z,hz⟩ := rewind_eval hdet x s.out.reverse ch u H₂ (s.out.length+1)
        (c:=c') rfl cursor (idle_frame x R.toFrame n .rewind .stay)
      refine ⟨(u+(s.out.length+1)+1)+1,z,by omega,?_⟩
      rw [eval_step _ _ _ _ _ hc]
      exact hz
    | step q d wr mv e =>
      have R' := record_rel x R n q d wr mv e
      obtain ⟨k,z,ht,he⟩ := ih R' H
      have hl : (next x s n q d wr mv e).out.length ≤ s.out.length+1 := by
        cases e <;> simp [next,put]
      refine ⟨k+1,z,by omega,?_⟩
      rw [eval_step _ _ _ _ _ hc]
      exact he

private def zeroS (G V : TM) : Sym G V := (0,0,.right)
private def startCfg (G V : TM) (x : Bits) : CS G V :=
  let c : CS G V := blank .start (zeroS G V)
  next x c 0 (.prod 0) .stay (fun | none => (0,0,.left) | j => readAt c j)
    (fun | none => .right | _ => .stay) none
private theorem start_rel (G V : TM) (x : Bits) :
    GR (startCfg G V x) (blank 0 0) := by
  constructor
  · constructor
    · intro i; rfl
    · intro i j; by_cases hj : j=0 <;> simp [startCfg,blank,next,readAt,zeroS,vix,hj]
    · intro j; by_cases h : j=0 <;> simp [startCfg,blank,next,zeroS,layout,h]
  · rfl
  · simp [startCfg,blank,next,shift,clamp]
  · rfl
  · intro i; rfl
  · intro i j; by_cases hj : j=0 <;> simp [startCfg,blank,next,readAt,zeroS,gix,hj]
  · rfl

private theorem combine (G V : TM) (hdet : Deterministic V) :
    ∃ (C : TM) (a : Nat), ∀ (x : Bits) (ch : Nat → Bool) (t u : Nat) (r s : Result),
        G.exec x ch t (initial G) = some r →
        V.exec r.output (fun _ => false) u (initial V) = some s →
        ∃ k h, k ≤ a * (t + u + 1) ∧ C.exec x ch k (initial C) = some h ∧
          h.yes = s.yes := by
  let C := compile (.start : Phase G V) (zeroS G V) (table G V)
  refine ⟨C,2,?_⟩
  intro x ch t u r s hg hv
  have h₁ : eval G.table x ch t (blank 0 0) = some (r.yes,r.output) := by
    rw [← show snap (initial G) = blank 0 0 from rfl, ← native,hg]; rfl
  have h₂ : eval V.table r.output (fun _ => false) u (blank 0 0) = some (s.yes,s.output) := by
    rw [← show snap (initial V) = blank 0 0 from rfl, ← native,hv]; rfl
  obtain ⟨k,z,hk,hr⟩ := producer_eval hdet x ch t u (start_rel G V x) h₁ h₂
  have he : eval (table G V) x ch (k+1) (blank .start (zeroS G V)) = some (s.yes,z) := hr
  rw [← compiled] at he
  change (C.exec x ch (k+1) (initial C)).map obs = some (s.yes,z) at he
  cases run : C.exec x ch (k+1) (initial C) with
  | none => simp [run] at he
  | some h =>
    have heq : (h.yes,h.output) = (s.yes,z) := Option.some.inj (by simpa only [run,Option.map_some,obs] using he)
    change k ≤ 2*t+0+u+1 at hk
    exact ⟨k+1,h,by omega,run,congrArg Prod.fst heq⟩

end BranchComposition

theorem solution :
    ∀ G V : TM, Deterministic V → ∃ (C : TM) (a : Nat),
      ∀ (x : Bits) (ch : Nat → Bool) (t u : Nat) (r s : Result),
        G.exec x ch t (initial G) = some r →
        V.exec r.output (fun _ => false) u (initial V) = some s →
        ∃ k h, k ≤ a * (t + u + 1) ∧ C.exec x ch k (initial C) = some h ∧
          h.yes = s.yes := BranchComposition.combine
