-- Prove2me | Definitions.hex_91.hex_ac.Def_DSubmissionAdaptiveNativeLinearAuxiliaryEndpointRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryEndpointRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:43:01.48107+00:00
-- url     : https://prove2.me/theorems/91ac4c30-88c3-5a7a-ad0b-3ad06504b69d
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryEndpointRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
import Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM
import Definitions.hex_7d.hex_c6.Def_DSubmissionAdaptiveNativeLinearCoverInitialRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Physical auxiliary charts before and after a free-endpoint Walsh bundle

The two short matrices change the native primal and dual auxiliary coordinates
to the adapted coordinates. Spectator bits stay in each original half. The
source scatter and inverse destination gather use the same signed table.
-/
namespace AdaptiveDFT.LinearAuxiliaryEndpointRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (Vec Mat pack masks bank image seq pair tabulate)
open AdaptiveSignedRoutingRAM (Cell bounded injectiveAddress liftColumns)
open MiddleGaugeTableRAM (parity)
noncomputable section

def place (S : ℕ) (T : Tape ℕ) (x : ℕ) := x%S+S*T.look (x/S) 0
def digit (chirp : Bool) (S A : ℕ) (P Q : Tape ℕ) (i : ℕ) : ℕ×ℕ :=
  let B := S*A
  let x := i%B
  let y := i/B
  (place S P x+B*place S Q y,if chirp then parity (x/S) (y/S) else 0)

def digits (chirp : Bool) (S A : ℕ) (P Q : Tape ℕ) :=
  Tape.tab ((S*A)*(S*A)) (digit chirp S A P Q)
def table {n : ℕ} (chirp : Bool) (m f : ℕ) (P Q : Mat n) :=
  liftColumns (digits chirp (2^m) (2^n) (bank (masks P)) (bank (masks Q))) f

theorem pack_lt {S A x y : ℕ} (hx : x<S) (hy : y<A) : x+S*y<S*A := by
  have h := Nat.mul_le_mul_left S (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h; omega

theorem upper {S A x : ℕ} (hS : 0<S) (hx : x<S*A) : x/S<A :=
  (Nat.div_lt_iff_lt_mul hS).mpr (by simpa only [mul_comm] using hx)

theorem readBank {n : ℕ} (M : Mat n) {x : ℕ} (hx : x<2^n) :
    (bank (masks M)).look x 0 < 2^n := by
  obtain ⟨v,hv⟩ := (Binary.bits n).onto ⟨x,hx⟩
  change pack v=x at hv
  rw [←hv,bank,Tape.look_tab,show (masks M).len=n from rfl,if_pos (LinearAuxiliaryMatrixRAM.pack_bound v),LinearAuxiliaryMatrixRAM.image_pack]
  exact LinearAuxiliaryMatrixRAM.pack_bound _

theorem digits_bounded {n : ℕ} (chirp : Bool) (m : ℕ) (P Q : Mat n) :
    bounded (digits chirp (2^m) (2^n) (bank (masks P)) (bank (masks Q))) := by
  let S := 2^m
  let A := 2^n
  let B := S*A
  have hS : 0<S := Nat.two_pow_pos _
  have hB : 0<B := Nat.mul_pos hS (Nat.two_pow_pos _)
  have hp (M : Mat n) (x : ℕ) (hx : x<B) : place S (bank (masks M)) x<B :=
    pack_lt (Nat.mod_lt _ hS) (readBank M (upper hS hx))
  intro i hi
  change i < B*B at hi
  rw [digits,Tape.look_tab,if_pos hi]
  refine ⟨pack_lt (hp P _ (Nat.mod_lt _ hB)) (hp Q _ (upper hB hi)),?_⟩
  cases chirp with
  | false => exact Nat.zero_lt_succ _
  | true => exact Nat.mod_lt _ (by decide)

theorem split_eq {S x y u v : ℕ} (hx : x<S) (hu : u<S) (he : x+S*y=u+S*v) : x=u ∧ y=v := by
  have hm := congrArg (·%S) he
  have hd := congrArg (·/S) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hu] at hm
  simp only [Nat.add_mul_div_left _ _ (show 0<S by omega),Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hu,zero_add] at hd
  exact ⟨hm,hd⟩

theorem bank_inj {n : ℕ} (M : Mat n) (h : Function.Injective M.mulVec) {u v : ℕ}
    (hu : u<2^n) (hv : v<2^n) (e : (bank (masks M)).look u 0=(bank (masks M)).look v 0) : u=v := by
  obtain ⟨x,hx⟩ := (Binary.bits n).onto ⟨u,hu⟩
  obtain ⟨y,hy⟩ := (Binary.bits n).onto ⟨v,hv⟩
  change pack x=u at hx; change pack y=v at hy
  rw [←hx,←hy,bank,Tape.look_tab,Tape.look_tab,show (masks M).len=n from rfl,if_pos (LinearAuxiliaryMatrixRAM.pack_bound x),
    if_pos (LinearAuxiliaryMatrixRAM.pack_bound y),LinearAuxiliaryMatrixRAM.image_pack,LinearAuxiliaryMatrixRAM.image_pack] at e
  exact hx.symm.trans ((congrArg pack (h ((Binary.bits n).inj e))).trans hy)

theorem digits_injective {n : ℕ} (chirp : Bool) (m : ℕ) (P Q : Mat n)
    (hP : Function.Injective P.mulVec) (hQ : Function.Injective Q.mulVec) :
    injectiveAddress (digits chirp (2^m) (2^n) (bank (masks P)) (bank (masks Q))) := by
  let S := 2^m
  let B := S*2^n
  have hS : 0<S := Nat.two_pow_pos _
  have hB : 0<B := Nat.mul_pos hS (Nat.two_pow_pos _)
  have pb (M : Mat n) {x : ℕ} (hx : x<B) : place S (bank (masks M)) x<B :=
    pack_lt (Nat.mod_lt _ hS) (readBank M (upper hS hx))
  have pinj (M : Mat n) (hm : Function.Injective M.mulVec) {x y : ℕ} (hx : x<B) (hy : y<B)
      (he : place S (bank (masks M)) x=place S (bank (masks M)) y) : x=y := by
    obtain ⟨lo,hi⟩ := split_eq (Nat.mod_lt x hS) (Nat.mod_lt y hS) he
    have e := bank_inj M hm (upper hS hx) (upper hS hy) hi
    exact (Nat.mod_add_div x S).symm.trans ((congrArg₂ (fun u v => u+S*v) lo e).trans (Nat.mod_add_div y S))
  intro i hi j hj he
  change i<B*B at hi; change j<B*B at hj
  rw [digits,Tape.look_tab,Tape.look_tab,if_pos hi,if_pos hj] at he
  obtain ⟨hx,hy⟩ := split_eq (pb P (Nat.mod_lt i hB)) (pb P (Nat.mod_lt j hB)) he
  have e := pinj P hP (Nat.mod_lt i hB) (Nat.mod_lt j hB) hx
  have f := pinj Q hQ (upper hB hi) (upper hB hj) hy
  exact (Nat.mod_add_div i B).symm.trans ((congrArg₂ (fun u v => u+B*v) e f).trans (Nat.mod_add_div j B))

theorem table_bounded {n : ℕ} (chirp : Bool) (m f : ℕ) (P Q : Mat n) : bounded (table chirp m f P Q) :=
  AdaptiveSignedRoutingRAM.liftColumns_bounded _ (by change 0<(2^m*2^n)*(2^m*2^n); positivity)
    (digits_bounded chirp m P Q) f

theorem table_injective {n : ℕ} (chirp : Bool) (m f : ℕ) (P Q : Mat n)
    (hP : Function.Injective P.mulVec) (hQ : Function.Injective Q.mulVec) :
    injectiveAddress (table chirp m f P Q) :=
  AdaptiveSignedRoutingRAM.liftColumns_injective _ (by change 0<(2^m*2^n)*(2^m*2^n); positivity)
    (digits_bounded chirp m P Q) (digits_injective chirp m P Q hP hQ) f

abbrev Short := a w
abbrev Gauge := a Cell
abbrev Data := p (p w w) (p Short Short)
abbrev WithGauge := p Data Gauge
abbrev Tables := p (p w w) (p (p Short Short) Gauge)
abbrev Point := p Tables w
abbrev Input := p Data w

def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def dimension : Prog false Data w := len (fst (.atom .snd))
def common : Prog false Data WithGauge := .fork (.atom .id) (dimension.comp MiddleGaugeTableRAM.build)
def maskArgs (right : Bool) : Prog false WithGauge LinearAuxiliaryMatrixRAM.Prep :=
  .fork (.fork (snd (fst (.atom .fst))) (.atom .snd))
    (if right then snd (snd (.atom .fst)) else fst (snd (.atom .fst)))
def expand (right : Bool) : Prog false WithGauge Short := (maskArgs right).comp LinearAuxiliaryMatrixRAM.expand
def buildTables : Prog false WithGauge Tables :=
  .fork (fst (.atom .fst)) (.fork ((expand false).fork (expand true)) (.atom .snd))
def span {s : Ty} (dims : Prog false s (p w w)) := op .mul (fst dims) (snd dims)
def volume : Prog false Tables w := op .mul (span (.atom .fst)) (span (.atom .fst))
def dims : Prog false Point (p w w) := fst (.atom .fst)
def half (right : Bool) : Prog false Point w := op (if right then .div else .mod) (.atom .snd) (span dims)
def aux (right : Bool) : Prog false Point w := op .div (half right) (fst dims)
def addr (r : Bool) : Prog false Point w :=
  let images := fst (snd (.atom .fst))
  let lookup := get (if r then snd images else fst images) (aux r)
  op .add (op .mod (half r) (fst dims)) (op .mul (fst dims) lookup)
def outputAddress : Prog false Point w := op .add (addr false) (op .mul (span dims) (addr true))
def phase : Prog false Point w :=
  snd (get (snd (snd (.atom .fst))) (op .add (aux false) (op .mul (snd dims) (aux true))))
def digitBank (chirp : Bool) : Prog false Tables Gauge :=
  .tab volume (outputAddress.fork (if chirp then phase else .atom (.lit 0)))

def build (chirp : Bool) : Prog false Data Gauge := common.comp (buildTables.comp (digitBank chirp))
/-- Compile both half maps and lift their spectator-preserving signed digit to f columns. -/
def compile (chirp : Bool) : Prog false Input Gauge :=
  (Code.fork ((.atom .fst : Prog false Input Data).comp (build chirp)) (.atom .snd)).comp AdaptiveSignedRoutingRAM.columns

def V (m n : ℕ) := (2^m*2^n)*(2^m*2^n)
def Work (m n f : ℕ) := 3000*(V m n+1)+600*((V m n)^f+1)
def Cap (m n f : ℕ) := V m n+(V m n)^f+8

theorem buildTables_ok {n : ℕ} (S : ℕ) (P Q : Mat n) (cap : ℕ)
    (hc : MiddleGaugeTableRAM.volume n+5≤cap) :
    (run buildTables (((S,2^n),masks P,masks Q),MiddleGaugeTableRAM.digits n)).OK
      ((S,2^n),(bank (masks P),bank (masks Q)),MiddleGaugeTableRAM.digits n)
      (360*(n+1)*(2^n+1)+60) cap := by
  let x : WithGauge.T := (((S,2^n),masks P,masks Q),MiddleGaugeTableRAM.digits n)
  have harg (r : Bool) : (run (maskArgs r) x).OK ((2^n,MiddleGaugeTableRAM.digits n),masks (if r then Q else P)) 20 cap := by
    cases r <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [maskArgs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have h (r : Bool) := seq (harg r) (LinearAuxiliaryMatrixRAM.expand_ok _ (LinearAuxiliaryMatrixRAM.masks_fit _) cap hc)
  have hd : (run (fst (.atom .fst) : Prog false WithGauge (p w w)) x).OK (S,2^n) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (pair hd (pair (pair (h false) (h true)) (g:=.atom .snd) (Bill.one_ok _ cap))).mono (by simp only [masks]; ring_nf; omega) le_rfl

theorem digitBank_ok {n : ℕ} (chirp : Bool) (m : ℕ) (P Q : Mat n) (cap : ℕ) (hc : V m n+5≤cap) :
    (run (digitBank chirp) ((2^m,2^n),(bank (masks P),bank (masks Q)),MiddleGaugeTableRAM.digits n)).OK
      (digits chirp (2^m) (2^n) (bank (masks P)) (bank (masks Q))) (660*(V m n+1)) cap := by
  let S := 2^m
  let A := 2^n
  let B := S*A
  let U := bank (masks P)
  let Z := bank (masks Q)
  let G := MiddleGaugeTableRAM.digits n
  let x : Tables.T := ((S,A),(U,Z),G)
  have hS : 0<S := Nat.two_pow_pos _
  have hA : 0<A := Nat.two_pow_pos _
  have hB := Nat.mul_pos hS hA
  change B*B+5≤cap at hc
  have hSB : S≤B := Nat.le_mul_of_pos_right _ hA
  have hAB : A≤B := Nat.le_mul_of_pos_left _ hS
  have hBV : B≤B*B := Nat.le_mul_of_pos_right _ hB
  have hv : (run volume x).OK (B*B) 38 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [volume,span,fst,snd,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,x]
    change B≤cap ∧ B*B≤cap; omega
  apply (tabulate (t:=Cell) volume (outputAddress.fork (if chirp then phase else .atom (.lit 0))) x (B*B) 38 610 cap (digit chirp S A U Z) (by omega) hv ?_).mono
    (by change 38+(610+4)*(B*B)+4≤660*(B*B+1); omega) le_rfl
  intro i hi
  let l := i%B
  let r := i/B
  have hl : l<B := Nat.mod_lt _ hB
  have hr : r<B := upper hB hi
  have hentry (right : Bool) :
      (run (addr right) (x,i)).OK (if right then place S Z r else place S U l) 170 cap := by
    have hb (M : Mat n) (t : ℕ) (ht : t<B) :
        S*(bank (masks M)).look (t/S) 0 < B ∧ place S (bank (masks M)) t < B := by
      have him := readBank M (upper hS ht)
      obtain ht' := Nat.mul_lt_mul_of_pos_left him hS
      exact ⟨ht',pack_lt (Nat.mod_lt _ hS) him⟩
    have h1 := hb P l hl
    have h2 := hb Q r hr
    have h3 := Nat.mod_lt l hS
    have h4 := Nat.mod_lt r hS
    have h5 := Nat.div_le_self l S
    have h6 := Nat.div_le_self r S
    cases right <;> refine ⟨rfl,?_,?_,?_⟩ <;>
      simp only [addr,aux,half,dims,span,fst,snd,op,get,Ty.blank,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,
        Bool.false_eq_true,ite_false,ite_true,max_le_iff,and_true,zero_le,x,true_and] <;>
      dsimp only [B,place,l,r,U,Z] at * <;> omega
  have h1 := hentry false
  have h2 := hentry true
  have hvL : place S U l<B := pack_lt (Nat.mod_lt _ hS) (readBank P (upper hS hl))
  have hvR : place S Z r<B := pack_lt (Nat.mod_lt _ hS) (readBank Q (upper hS hr))
  have hword : place S U l+B*place S Z r<B*B := pack_lt hvL hvR
  have hsp : (run (span dims) (x,i)).OK B 17 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [span,dims,fst,snd,op,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
    change B≤cap; omega
  have hm := seq (pair hsp h2) (g:=.atom (.int .mul)) (Bill.word_ok (show B*place S Z r≤cap by omega))
  have ha := seq (pair h1 hm) (g:=.atom (.int .add)) (Bill.word_ok (show place S U l+B*place S Z r≤cap by omega))
  have hph : (run (if chirp then phase else .atom (.lit 0)) (x,i)).OK
      (if chirp then parity (l/S) (r/S) else 0) 160 cap := by
    cases chirp with
    | false => exact (Bill.word_ok (Nat.zero_le cap)).mono (by decide) le_rfl
    | true =>
      have hla := upper hS hl
      have hra := upper hS hr
      have hg := MiddleGaugeTableRAM.digit_at hla hra
      have ha : l/S+A*(r/S) < A*A := pack_lt hla hra
      have hab : A*A ≤ B*B := Nat.mul_le_mul hAB hAB
      refine ⟨?_,?_,?_,?_⟩
      · change ((MiddleGaugeTableRAM.digits n).look (l/S+A*(r/S)) (0,0)).2=parity (l/S) (r/S)
        exact congrArg Prod.snd hg
      all_goals simp [phase,aux,half,dims,span,fst,snd,op,get,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
      dsimp only [l,r,B] at *
      omega
  exact (pair ha hph).mono (by omega) le_rfl

theorem compile_ok {n : ℕ} (chirp : Bool) (m f : ℕ) (P Q : Mat n) (hn : 0 < m+n) :
    (run (compile chirp) (((2^m,2^n),masks P,masks Q),f)).OK (table chirp m f P Q)
      (Work m n f) (Cap m n f) := by
  let A := 2^n
  let S := 2^m
  let B := S*A
  let G := MiddleGaugeTableRAM.digits n
  let y : Data.T := ((S,A),masks P,masks Q)
  let x : Input.T := (y,f)
  let cap := Cap m n f
  have hS : 0<S := Nat.two_pow_pos _
  have hA : 0<A := Nat.two_pow_pos _
  have hB : 0<B := Nat.mul_pos hS hA
  have hB2 : 2≤B := by change 2≤2^m*2^n; rw [←pow_add]; exact Nat.le_self_pow (by omega) 2
  have hAB : A≤B := Nat.le_mul_of_pos_left _ hS
  have hBB : A*A≤B*B := Nat.mul_le_mul hAB hAB
  have hsize : V m n=B*B := rfl
  have ha : n<A := Nat.lt_two_pow_self
  have hc : B*B+5≤cap := by dsimp [cap,Cap]; rw [hsize]; omega
  have hdim : (run dimension y).OK n 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [dimension,len,fst,y,masks,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    have := Nat.le_mul_of_pos_right B hB; omega
  have hg := seq hdim ((MiddleGaugeTableRAM.build_ok n).mono le_rfl (by change A*A+4≤cap; omega))
  have hfirst := pair (s:=Data) (x:=y) (f:=.atom .id) (Bill.one_ok y cap) hg
  have hmiddle := buildTables_ok S P Q cap (by change A*A+5≤cap; omega)
  have hlast := digitBank_ok chirp m P Q cap hc
  have hbuild := seq hfirst (seq hmiddle hlast)
  have hprepared := pair (seq (s:=Input) (x:=x) (f:=.atom .fst) (Bill.one_ok y cap) hbuild)
    (g:=.atom .snd) (Bill.one_ok f cap)
  let D := digits chirp S A (bank (masks P)) (bank (masks Q))
  have hd : 2≤D.len := by change 2≤B*B; exact hB2.trans (Nat.le_mul_of_pos_right _ hB)
  have hcols := (AdaptiveSignedRoutingRAM.columns_ok D hd (digits_bounded chirp m P Q) f).mono le_rfl
    (by change (V m n)^f+4≤V m n+(V m n)^f+8; omega)
  apply (seq hprepared hcols).mono ?_ le_rfl
  have hsmall : (n+1)*(A+1)≤2*(B*B) := by
    have h1 : n+1≤A := ha
    have h2 : A+1≤2*A := by omega
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith
  change (1+(1+(5+720*(A*A+1)+1+1)+(360*(n+1)*(A+1)+60+(660*(B*B+1))+1)+1)+1+(1+1))+
    600*((B*B)^f+1)+1 ≤ 3000*(B*B+1)+600*((B*B)^f+1)
  rw [Nat.mul_assoc 360]
  omega

/-- On a pair of actual auxiliary vectors, apply the two basis changes, retain
both spectator words and use the native auxiliary dot product for the sign. -/
theorem digit_at {n : ℕ} (chirp : Bool) (m : ℕ) (P Q : Mat n) (u v : Vec n)
    (l r : ℕ) (hl : l<2^m) (hr : r<2^m) :
    let S := 2^m
    let B := S*2^n
    let i := (l+S*pack u)+B*(r+S*pack v)
    (digits chirp S (2^n) (bank (masks P)) (bank (masks Q))).look i (0,0) =
      ((l+S*pack (P.mulVec u))+B*(r+S*pack (Q.mulVec v)),if chirp then parity (pack u) (pack v) else 0) := by
  intro S B i
  have hS : 0<S := Nat.two_pow_pos _
  have hB : 0<B := Nat.mul_pos hS (Nat.two_pow_pos _)
  have hu := LinearAuxiliaryMatrixRAM.pack_bound u
  have hv := LinearAuxiliaryMatrixRAM.pack_bound v
  have hx : l+S*pack u<B := pack_lt hl hu
  have hy : r+S*pack v<B := pack_lt hr hv
  have hi : i<B*B := pack_lt hx hy
  rw [digits,Tape.look_tab,if_pos hi]
  change digit chirp S (2^n) _ _ ((l+S*pack u)+B*(r+S*pack v))=_
  dsimp only [digit,place]
  change l<S at hl; change r<S at hr
  simp only [show S*2^n=B from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt hx,
    Nat.add_mul_div_left _ _ hS,Nat.div_eq_of_lt hl,Nat.div_eq_of_lt hr,zero_add,
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr,bank,Tape.look_tab,show (masks P).len=n from rfl,
    show (masks Q).len=n from rfl,if_pos hu,if_pos hv,LinearAuxiliaryMatrixRAM.image_pack]

theorem ingress_at {n : ℕ} (m f : ℕ) (P Q : Mat n) (hP : Function.Injective P.mulVec)
    (hQ : Function.Injective Q.mulVec) (y : Tape ℂ) (scale : ℂ) (i : ℕ) (hi : i<(table true m f P Q).len) :
    let T := table true m f P Q
    (FreeRectangleEndpointsRAM.reindexed false T y scale).look (T.look i (0,0)).1 0 =
      FreeRectangleEndpointsRAM.signed (T.look i (0,0)).2 (y.look i 0) :=
  FreeRectangleEndpointsRAM.ingress_at _ _ _ (table_bounded true m f P Q) (table_injective _ _ _ _ _ hP hQ) _ hi

theorem readout_at {n : ℕ} (m f : ℕ) (P Q : Mat n) (y : Tape ℂ) (scale : ℂ)
    (i : ℕ) (hi : i<(table true m f P Q).len) :
    let T := table true m f P Q
    (FreeRectangleEndpointsRAM.reindexed true T y scale).look i 0 =
      scale * FreeRectangleEndpointsRAM.signed (T.look i (0,0)).2 (y.look (T.look i (0,0)).1 0) :=
  FreeRectangleEndpointsRAM.readout_at _ _ _ _ hi

end
end AdaptiveDFT.LinearAuxiliaryEndpointRAM


