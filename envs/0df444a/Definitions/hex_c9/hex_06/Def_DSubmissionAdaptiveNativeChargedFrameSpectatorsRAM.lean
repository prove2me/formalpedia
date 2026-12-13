-- Prove2me | Definitions.hex_c9.hex_06.Def_DSubmissionAdaptiveNativeChargedFrameSpectatorsRAM
-- name    : DSubmissionAdaptiveNativeChargedFrameSpectatorsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:44:03.937296+00:00
-- url     : https://prove2.me/theorems/c9062697-60c6-55fa-9dd5-7a802f497aa7
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameSpectatorsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_91.hex_ac.Def_DSubmissionAdaptiveNativeLinearAuxiliaryEndpointRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Charged physical charts with a chosen spectator bit

The selected count bit joins the auxiliary coordinates as the low bit of
the active half. The remaining count bits keep their order. The two active
outputs exchange places at destination while retaining each half's own
spectators. The signed active table is shared across all choices of bit. -/
namespace AdaptiveDFT.ChargedFrameSpectatorsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearPhysicalRouteRAM (active spectator place join)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open AdaptiveSignedRoutingRAM (bounded injectiveAddress liftColumns Cell)
noncomputable section

structure Shape where
  lowBits : ℕ
  highBits : ℕ
  auxBits : ℕ
def Shape.J (s : Shape) := 2^s.lowBits
def Shape.K (s : Shape) := 2^s.highBits
def Shape.T (s : Shape) := 2^s.auxBits
def Shape.H (s : Shape) := 2*s.T
def Shape.B (s : Shape) := s.J*(2*(s.K*s.T))
def Shape.V (s : Shape) := s.B*s.B
theorem positive (s : Shape) : 0<s.J ∧ 0<s.K ∧ 0<s.T ∧ 0<s.H ∧ 0<s.B := by
  dsimp [Shape.J,Shape.K,Shape.T,Shape.H,Shape.B]; exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩
theorem div_lt {b t x : ℕ} (hb : 0<b) (hx : x<b*t) : x/b<t :=
  (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using hx)
theorem join_lt {b t x y : ℕ} (hx : x<b) (hy : y<t) : join b x y<b*t := by
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h; unfold join; omega
theorem sizes (s : Shape) : s.J*s.K ≤ s.B ∧ s.H ≤ s.B ∧ s.B ≤ s.V := by
  obtain ⟨hJ,hK,hT,_,hB⟩ := positive s
  have h := Nat.le_mul_of_pos_right s.K hT
  have hu := Nat.le_mul_of_pos_left (2*(s.K*s.T)) hJ
  have ht := Nat.le_mul_of_pos_left s.T hK
  exact ⟨Nat.mul_le_mul_left _ (by omega),by dsimp [Shape.H,Shape.B]; omega,Nat.le_mul_of_pos_right s.B hB⟩
theorem parts_bound (s : Shape) {x : ℕ} (hx : x<s.B) :
    active s.J s.K x<s.H ∧ spectator s.J s.K x<s.J*s.K := by
  obtain ⟨hJ,hK,_,_,_⟩ := positive s
  have h := div_lt (by decide : 0<2) (div_lt hJ hx)
  exact ⟨join_lt (Nat.mod_lt _ (by decide)) (div_lt hK h),join_lt (Nat.mod_lt _ hJ) (Nat.mod_lt _ hK)⟩
theorem placed_bound (s : Shape) {a z : ℕ} (ha : a<s.H) (hz : z<s.J*s.K) :
    place s.J s.K a z<s.B :=
  join_lt (Nat.mod_lt _ (positive s).1) (join_lt (Nat.mod_lt _ (by decide)) (join_lt (div_lt (positive s).1 hz) (div_lt (by decide) ha)))

abbrev Dims := p (p w w) (p w w)
abbrev Gauge := Ty.a Cell
abbrev Data := p Dims Gauge
abbrev Row := p Data w
abbrev Parts := p w w
abbrev Both := p Data (p Parts Parts)
abbrev Selected := p (p Dims (p w w)) Cell
abbrev Input := p Data w
def Shape.words (s : Shape) : Dims.T := ((s.J,s.K),s.H,s.B)

def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def two {s : Ty} : Prog false s w := .atom (.lit 2)
def joinP {s : Ty} (b x y : Prog false s w) := op .add x (op .mul b y)
def width {t : Ty} (g : Prog false t Dims) := snd (snd g)
def radix {t : Ty} (g : Prog false t Dims) := fst (snd g)
def parts : Prog false (p Dims w) Parts :=
  let j := fst (fst (.atom .fst))
  let k := snd (fst (.atom .fst))
  let group := op .div (.atom .snd) j
  let upper := op .div group two
  (joinP two (op .mod group two) (op .div upper k)).fork
    (joinP j (op .mod (.atom .snd) j) (op .mod upper k))
def placeP : Prog false (p Dims Parts) w :=
  let j := fst (fst (.atom .fst))
  let k := snd (fst (.atom .fst))
  let a := fst (.atom .snd)
  let s := snd (.atom .snd)
  joinP j (op .mod s j) (joinP two (op .mod a two) (joinP k (op .div s j) (op .div a two)))
def half (right : Bool) : Prog false Row Parts :=
  let g := fst (.atom .fst)
  (g.fork (op (if right then .div else .mod) (.atom .snd) (width g))).comp parts
def both : Prog false Row Both := (Code.atom .fst).fork ((half false).fork (half true))
def select : Prog false Both Selected :=
  let g := fst (.atom .fst)
  let x := fst (.atom .snd)
  let y := snd (.atom .snd)
  (g.fork ((snd x).fork (snd y))).fork (get (snd (.atom .fst)) (joinP (radix g) (fst x) (fst y)))
def put (right swap : Bool) : Prog false Selected w :=
  let g := fst (.atom .fst)
  let z := if right then snd (snd (.atom .fst)) else fst (snd (.atom .fst))
  let a := op (if right != swap then .div else .mod) (fst (.atom .snd)) (radix g)
  (g.fork (a.fork z)).comp placeP
def output (swap : Bool) : Prog false Selected Cell :=
  (joinP (width (fst (.atom .fst))) (put false swap) (put true swap)).fork (snd (.atom .snd))
def cell (swap : Bool) : Prog false Row Cell := both.comp (select.comp (output swap))
def size : Prog false Data w := op .mul (width (.atom .fst)) (width (.atom .fst))
def digitBank (swap : Bool) : Prog false Data Gauge := .tab size (cell swap)
def compile (swap : Bool) : Prog false Input Gauge :=
  ((Code.comp (.atom .fst) (digitBank swap)).fork (.atom .snd)).comp AdaptiveSignedRoutingRAM.columns

def partsOf (s : Shape) (x : ℕ) := (active s.J s.K x,spectator s.J s.K x)
def placed (s : Shape) (right swap : Bool) (x z : ℕ) := place s.J s.K (if right != swap then x/s.H else x%s.H) z
def digit (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (i : ℕ) :=
  let x := partsOf s (i%s.B)
  let y := partsOf s (i/s.B)
  let c := core.look (join s.H x.1 y.1) (0,0)
  (join s.B (placed s false swap c.1 x.2) (placed s true swap c.1 y.2),c.2)
def digits (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) := Tape.tab s.V (digit s core swap)
def table (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (f : ℕ) := liftColumns (digits s core swap) f

theorem parts_ok (s : Shape) (x cap : ℕ) (hx : x<s.B) (hc : s.B+4≤cap) :
    (run parts (s.words,x)).OK (partsOf s x) 115 cap := by
  obtain ⟨hJ,hK,hT,hH,hB⟩ := positive s
  have h := parts_bound s hx
  have hjk := (sizes s).1
  have hh := (sizes s).2.1
  have hu := Nat.div_le_self x s.J
  have hu' := Nat.div_le_self (x/s.J) 2
  have ha := Nat.div_le_self (x/s.J/2) s.K
  have hm := Nat.mod_lt (x/s.J/2) hK
  have hl := Nat.mod_lt x hJ
  have hk := Nat.le_mul_of_pos_left s.K hJ
  dsimp [active,spectator,join] at h
  refine ⟨rfl,?_,?_,?_⟩ <;> simp only [parts,Shape.words,op,joinP,two,fst,snd,Code.run,Atom.run,NOp.run,
    Bill.pass,Bill.pay,Bill.word,Bill.one,max_le_iff,and_true] <;> omega

theorem place_ok (s : Shape) (a z cap : ℕ) (ha : a<s.H) (hz : z<s.J*s.K) (hc : s.B+4≤cap) :
    (run placeP (s.words,a,z)).OK (place s.J s.K a z) 95 cap := by
  obtain ⟨hJ,hK,hT,hH,hB⟩ := positive s
  have out := placed_bound s ha hz
  have h1 : a/2<s.T := div_lt (by decide) ha
  have h2 := div_lt hJ hz
  have h3 := join_lt h2 h1
  have h4 := join_lt (Nat.mod_lt a (by decide : 0<2)) h3
  have h5 : 2*(s.K*s.T) ≤ s.B := Nat.le_mul_of_pos_left _ hJ
  have h6 : s.T ≤ s.K*s.T := Nat.le_mul_of_pos_left _ hK
  have h7 := Nat.mod_lt z hJ
  have h8 := Nat.mod_lt a (by decide : 0<2)
  have h9 := Nat.mul_le_mul_left s.K h1.le
  dsimp [place,join] at out h3 h4
  refine ⟨rfl,?_,?_,?_⟩ <;> simp only [placeP,Shape.words,op,joinP,two,fst,snd,Code.run,Atom.run,NOp.run,
    Bill.pass,Bill.pay,Bill.word,Bill.one,max_le_iff,and_true] <;> omega

theorem placed_lt (s : Shape) (r t : Bool) (u z : ℕ) (hu : u<s.H*s.H) (hz : z<s.J*s.K) :
    placed s r t u z<s.B := by
  unfold placed; apply placed_bound s _ hz
  split <;> first | exact div_lt (positive s).2.2.2.1 hu | exact Nat.mod_lt _ (positive s).2.2.2.1

theorem digit_bound (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (hlen : core.len=s.H*s.H)
    (hb : bounded core) (i : ℕ) (hi : i<s.V) :
    (digit s core swap i).1<s.V ∧ (digit s core swap i).2<2 := by
  have hx := parts_bound s (Nat.mod_lt i (positive s).2.2.2.2)
  have hy := parts_bound s (div_lt (positive s).2.2.2.2 hi)
  have hh := join_lt hx.1 hy.1
  have hr := hb _ (hlen ▸ hh)
  rw [hlen] at hr
  exact ⟨join_lt (placed_lt s _ _ _ _ hr.1 hx.2) (placed_lt s _ _ _ _ hr.1 hy.2),hr.2⟩

theorem digits_bounded (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (hlen : core.len=s.H*s.H) (hb : bounded core) :
    bounded (digits s core swap) := by
  intro i hi
  change i<s.V at hi
  simp only [digits,Tape.look_tab,if_pos hi,Tape.len_tab]
  exact digit_bound s core swap hlen hb i hi

theorem half_ok (s : Shape) (core : Tape (ℕ×ℕ)) (right : Bool) (i cap : ℕ) (hi : i<s.V) (hc : s.V+4≤cap) :
    let x := if right then i/s.B else i%s.B
    (run (half right) ((s.words,core),i)).OK (partsOf s x) 145 cap := by
  intro x
  let u : Row.T := ((s.words,core),i)
  have hn := (sizes s).2.2
  have hx : x<s.B := by cases right <;> first | exact Nat.mod_lt _ (positive s).2.2.2.2 | exact div_lt (positive s).2.2.2.2 hi
  have harg : (run ((fst (.atom .fst)).fork (op (if right then .div else .mod) (.atom .snd) (width (fst (.atom .fst)))) :
      Prog false Row (p Dims w)) u).OK (s.words,x) 27 cap := by
    cases right <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,u,fst,snd,width,op,Shape.words,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay] at * <;> omega
  exact (seq harg (parts_ok s x cap hx (by omega))).mono (by omega) le_rfl

theorem put_ok (s : Shape) (x y a phase cap : ℕ) (right swap : Bool) (hx : x<s.J*s.K) (hy : y<s.J*s.K)
    (ha : a<s.H*s.H) (hc : s.V+4≤cap) :
    let z := if right then y else x
    (run (put right swap) ((s.words,x,y),a,phase)).OK (placed s right swap a z) 150 cap := by
  intro z
  let u : Selected.T := ((s.words,x,y),a,phase)
  let k := if right != swap then a/s.H else a%s.H
  have hB := (sizes s).2.2
  have hH := (sizes s).2.1
  have hk : k<s.H := by dsimp [k]; split <;> first | exact div_lt (positive s).2.2.2.1 ha | exact Nat.mod_lt _ (positive s).2.2.2.1
  have hz : z<s.J*s.K := by cases right <;> assumption
  have harg : (run ((fst (.atom .fst)).fork
      ((op (if right != swap then .div else .mod) (fst (.atom .snd)) (radix (fst (.atom .fst)))).fork
        (if right then snd (snd (.atom .fst)) else fst (snd (.atom .fst)))) : Prog false Selected (p Dims Parts)) u).OK
        (s.words,k,z) 48 cap := by
    cases right <;> cases swap <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [k,z,u,fst,snd,radix,op,Shape.words,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay] at * <;> omega
  exact (seq harg (place_ok s k z cap hk hz (by omega))).mono (by omega) le_rfl

theorem cell_ok (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (hlen : core.len=s.H*s.H)
    (hb : bounded core) (i cap : ℕ) (hi : i<s.V) (hc : s.V+4≤cap) :
    (run (cell swap) ((s.words,core),i)).OK (digit s core swap i) 850 cap := by
  let x := partsOf s (i%s.B)
  let y := partsOf s (i/s.B)
  let k := join s.H x.1 y.1
  let c := core.look k (0,0)
  let v : Both.T := ((s.words,core),x,y)
  let w' : Selected.T := ((s.words,x.2,y.2),c)
  have hx := parts_bound s (Nat.mod_lt i (positive s).2.2.2.2)
  have hy := parts_bound s (div_lt (positive s).2.2.2.2 hi)
  have hk : k<s.H*s.H := join_lt hx.1 hy.1
  have hcore := hb k (hlen ▸ hk)
  have haddr : c.1<s.H*s.H := hlen ▸ hcore.1
  have hb2 := (sizes s).2.1
  have hv := Nat.mul_le_mul hb2 hb2
  change s.H*s.H ≤ s.V at hv
  have h1 := (sizes s).2.2
  have hprep := pair (s:=Row) (x:=((s.words,core),i)) (f:=.atom .fst) (Bill.one_ok (s.words,core) cap)
    (pair (half_ok s core false i cap hi hc) (half_ok s core true i cap hi hc))
  have hsel : (run select v).OK w' 80 cap := by
    change x.1+s.H*y.1<s.H*s.H at hk
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [v,select,radix,fst,snd,get,op,joinP,Shape.words,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  let X := placed s false swap c.1 x.2
  let Y := placed s true swap c.1 y.2
  have hX := placed_lt s false swap c.1 _ haddr hx.2
  have hY := placed_lt s true swap c.1 _ haddr hy.2
  have hout : X+s.B*Y<s.V := join_lt hX hY
  have hw : (run (width (fst (.atom .fst)) : Prog false Selected w) w').OK s.B 8 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [width,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hp := put_ok s x.2 y.2 c.1 c.2 cap false swap hx.2 hy.2 haddr hc
  have hq := put_ok s x.2 y.2 c.1 c.2 cap true swap hx.2 hy.2 haddr hc
  have hmul := seq (pair hw hq) (g:=.atom (.int .mul)) (Bill.word_ok (by omega : s.B*Y≤cap))
  have hadd := seq (pair hp hmul) (g:=.atom (.int .add)) (Bill.word_ok (by omega : X+s.B*Y≤cap))
  have hphase : (run (snd (.atom .snd) : Prog false Selected w) w').OK c.2 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (seq hprep (seq hsel (pair hadd hphase))).mono (by omega) le_rfl

theorem digitBank_ok (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (hlen : core.len=s.H*s.H) (hb : bounded core) :
    (run (digitBank swap) (s.words,core)).OK (digits s core swap) (900*(s.V+1)) (s.V+4) := by
  have hv : (run size (s.words,core)).OK s.V 20 (s.V+4) := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [size,width,op,snd,Shape.words,Shape.V,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
  exact (tabulate size (cell swap) _ s.V 20 850 _ _ (by omega) hv (fun i hi => cell_ok s core swap hlen hb i _ hi le_rfl)).mono (by omega) le_rfl

theorem compile_ok (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (f : ℕ) (hlen : core.len=s.H*s.H) (hb : bounded core) :
    (run (compile swap) ((s.words,core),f)).OK (table s core swap f)
      (900*(s.V+1)+600*(s.V^f+1)+6) (s.V+s.V^f+8) := by
  let cap := s.V+s.V^f+8
  have h2 : 2 ≤ s.H := by have := (positive s).2.2.1; dsimp [Shape.H]; omega
  have hV : 2≤(digits s core swap).len := by change 2 ≤ s.V; have := sizes s; omega
  have hprep := seq (s:=Input) (x:=((s.words,core),f)) (f:=.atom .fst) (Bill.one_ok (s.words,core) cap)
    ((digitBank_ok s core swap hlen hb).mono le_rfl (show _≤cap by dsimp [cap]; omega))
  have hl := (AdaptiveSignedRoutingRAM.columns_ok _ hV (digits_bounded s core swap hlen hb) f).mono le_rfl
    (show _≤cap by change s.V^f+4 ≤ s.V+s.V^f+8; omega)
  exact (seq (pair hprep (g:=.atom .snd) (Bill.one_ok f cap)) hl).mono (by change _+600*(s.V^f+1)+1≤_; omega) le_rfl

theorem low {b x : ℕ} (hx : x<b) (y : ℕ) : join b x y%b=x := by simp [join,Nat.mod_eq_of_lt hx]
theorem high {b x : ℕ} (hx : x<b) (y : ℕ) : join b x y/b=y := by
  simp [join,Nat.add_mul_div_left _ _ (by omega : 0<b),Nat.div_eq_of_lt hx]
theorem same_join {b x y u v : ℕ} (hx : x<b) (hu : u<b) (h : join b x y=join b u v) : x=u ∧ y=v := by
  have h1 := congrArg (·%b) h
  have h2 := congrArg (·/b) h
  exact ⟨by simpa only [low hx,low hu] using h1,by simpa only [high hx,high hu] using h2⟩

/-- Placing the physical halves around a chosen count bit reads exactly one
active signed cell, preserves each spectator field and swaps only the active
outputs in the destination orientation. -/
theorem digit_at (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (a b g h : ℕ)
    (ha : a<s.H) (hg : g<s.J*s.K) (hh : h<s.J*s.K) :
    let i := join s.B (place s.J s.K a g) (place s.J s.K b h)
    let c := core.look (join s.H a b) (0,0)
    digit s core swap i=(join s.B (placed s false swap c.1 g) (placed s true swap c.1 h),c.2) := by
  intro i c
  have hx := placed_bound s ha hg
  have h1 := LinearPhysicalRouteRAM.parts_place s.J s.K a g (positive s).1 hg
  have h2 := LinearPhysicalRouteRAM.parts_place s.J s.K b h (positive s).1 hh
  simp [digit,partsOf,i,low hx,high hx,h1,h2,c]

theorem placed_equal (s : Shape) (r swap : Bool) {u v g h : ℕ} (hg : g<s.J*s.K) (hh : h<s.J*s.K)
    (e : placed s r swap u g=placed s r swap v h) :
    (if r != swap then u/s.H else u%s.H) = (if r != swap then v/s.H else v%s.H) ∧ g=h := by
  have h1 := LinearPhysicalRouteRAM.parts_place s.J s.K (if r != swap then u/s.H else u%s.H) g (positive s).1 hg
  have h2 := LinearPhysicalRouteRAM.parts_place s.J s.K (if r != swap then v/s.H else v%s.H) h (positive s).1 hh
  exact ⟨h1.1.symm.trans ((congrArg (active s.J s.K) e).trans h2.1),h1.2.symm.trans ((congrArg (spectator s.J s.K) e).trans h2.2)⟩

theorem digits_injective (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool)
    (hlen : core.len=s.H*s.H) (hb : bounded core) (hinj : injectiveAddress core) : injectiveAddress (digits s core swap) := by
  intro i hi j hj he
  change i<s.V at hi; change j<s.V at hj
  simp only [digits,Tape.look_tab,if_pos hi,if_pos hj] at he
  let x (k : ℕ) := partsOf s (k%s.B)
  let y (k : ℕ) := partsOf s (k/s.B)
  let key (k : ℕ) := join s.H (x k).1 (y k).1
  let out (k : ℕ) := (core.look (key k) (0,0)).1
  have hx (k : ℕ) : (x k).1<s.H ∧ (x k).2<s.J*s.K := parts_bound s (Nat.mod_lt k (positive s).2.2.2.2)
  have hy (k : ℕ) (hk : k<s.V) : (y k).1<s.H ∧ (y k).2<s.J*s.K := parts_bound s (div_lt (positive s).2.2.2.2 hk)
  have hk (k : ℕ) (h : k<s.V) : key k<core.len := hlen ▸ join_lt (hx k).1 (hy k h).1
  have hc (k : ℕ) (h : k<s.V) : out k<s.H*s.H := hlen ▸ (hb _ (hk k h)).1
  have hpair := same_join (placed_lt s false swap (out i) _ (hc i hi) (hx i).2)
    (placed_lt s false swap (out j) _ (hc j hj) (hx j).2) he
  have hl := placed_equal s false swap (hx i).2 (hx j).2 hpair.1
  have hr := placed_equal s true swap (hy i hi).2 (hy j hj).2 hpair.2
  have hsplit : ∀ {b u v : ℕ}, u%b=v%b → u/b=v/b → u=v := by
    intro b u v h1 h2
    exact (Nat.mod_add_div u b).symm.trans ((congrArg₂ (join b) h1 h2).trans (Nat.mod_add_div v b))
  have address : out i=out j := by
    cases swap
    · exact hsplit hl.1 hr.1
    · exact hsplit hr.1 hl.1
  have hinput := same_join (hx i).1 (hx j).1 (hinj _ (hk i hi) _ (hk j hj) address)
  have half_eq {u v : ℕ} (h1 : active s.J s.K u=active s.J s.K v) (h2 : spectator s.J s.K u=spectator s.J s.K v) : u=v := by
    rw [←LinearPhysicalRouteRAM.place_parts s.J s.K u (positive s).1 (positive s).2.1,h1,h2,LinearPhysicalRouteRAM.place_parts _ _ _ (positive s).1 (positive s).2.1]
  exact hsplit (half_eq hinput.1 hl.2) (half_eq hinput.2 hr.2)

theorem table_injective (s : Shape) (core : Tape (ℕ×ℕ)) (swap : Bool) (f : ℕ)
    (hlen : core.len=s.H*s.H) (hb : bounded core) (hi : injectiveAddress core) : injectiveAddress (table s core swap f) :=
  AdaptiveSignedRoutingRAM.liftColumns_injective _ (by change 0<s.B*s.B; exact Nat.mul_pos (positive s).2.2.2.2 (positive s).2.2.2.2)
    (digits_bounded s core swap hlen hb) (digits_injective s core swap hlen hb hi) f

end
end AdaptiveDFT.ChargedFrameSpectatorsRAM


