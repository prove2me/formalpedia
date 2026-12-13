-- Prove2me | Definitions.hex_49.hex_e6.Def_DSubmissionAdaptiveNativeMiddleGaugeReadoutRAM
-- name    : DSubmissionAdaptiveNativeMiddleGaugeReadoutRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:03:16.785466+00:00
-- url     : https://prove2.me/theorems/49e60bae-b8d9-5b54-ad79-1a842ab9b0c2
-- title:
--   D module Submission.AdaptiveNative.MiddleGaugeReadoutRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_13.hex_07.Def_DSubmissionAdaptiveNativeSparseMiddleRoutingRAM
import Definitions.hex_d3.hex_bb.Def_DSubmissionAdaptiveNativeSparseMiddleGradesRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Middle-grade ingress, complement gather, and signed gauge readout

The ingress chirp uses the gauge sign at the unchanged physical address.
Readout selects the complement grade row and gathers at the gauge's source
address before applying its sign and the final prepared scale.
-/

namespace AdaptiveDFT.MiddleGaugeReadoutRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM SparseMiddleRoutingRAM SparseMiddleGradesRAM
noncomputable section

def fst {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .fst)
def snd {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .snd)
def op {s : Ty} (n : NOp) (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int n))
def get {s t : Ty} (f : Prog false s (a t)) (g : Prog false s w) := Code.comp (.fork f g) (.atom .look)
def len {s t : Ty} (f : Prog false s (a t)) := Code.comp f (.atom .len)

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

abbrev IndexData := p ChartInput (a w)
def complementCell : Prog false (p IndexData w) w :=
  let chart := snd (.atom .fst)
  let arg := fst (.atom .fst)
  let n := fst arg
  let masks := snd arg
  let target := op .sub (op .sub n (.atom (.lit 1))) (get masks (.atom .snd))
  op .sub (get chart target) (.atom (.lit 1))

/-- Construct the actual packed complement addresses once, through the rank directory. -/
def complement : Prog false ChartInput (a w) :=
  .comp (.fork (.atom .id) scatter) (.tab (len (snd (.atom .fst))) complementCell)

def complementTable (n : ℕ) (masks : Tape ℕ) :=
  Tape.tab masks.len fun i => (directory n masks).look (n-1-masks.look i 0) 0 - 1

theorem complement_ok (n : ℕ) (masks : Tape ℕ) :
    (run complement (n,masks)).OK (complementTable n masks) (100*(masks.len+1)+n) (n+masks.len+3) := by
  let d := directory n masks
  let cap := n+masks.len+3
  have hd := (scatter_ok n masks).mono le_rfl (show _ ≤ cap by dsimp [cap]; omega)
  have hargs := pair (f:=(.atom .id : Prog false ChartInput ChartInput)) (x:=(n,masks))
    (Bill.one_ok (n,masks) cap) hd
  let cell (i : ℕ) := d.look (n-1-masks.look i 0) 0 - 1
  have hr (i : ℕ) (_ : i < masks.len) : (run complementCell (((n,masks),d),i)).OK (cell i) 40 cap := by
    have hk := directory_le n masks (n-1-masks.look i 0)
    change d.look _ 0 ≤ masks.len at hk
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [complementCell,fst,snd,op,get,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pay,Bill.pass,Ty.blank,cap]
    omega
  have hb := Bill.tab_ok (fun _ => 40) masks.len cap 0 (by dsimp [cap]; omega) hr
  have hl : (run (len (snd (.atom .fst)) : Prog false IndexData w) ((n,masks),d)).OK masks.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass,cap]
    omega
  have ht : (run (.tab (len (snd (.atom .fst))) complementCell) ((n,masks),d)).OK _ _ cap := (hl.pass hb).pay (t:=1) (Nat.zero_le cap)
  exact (seq hargs ht).mono (by simp; omega) le_rfl

/-- In the generated middle grade the address is the actual unique index
whose represented set is the complement. -/
theorem complement_target (t i : ℕ) (hi : i < (grade (2*t) t).len) :
    let N := 2^(2*t)
    let M := grade (2*t) t
    let j := (complementTable N M).look i 0
    j < M.len ∧ M.look j 0 = N-1-M.look i 0 := by
  let k := 2*t
  change i < (masks k t).length at hi
  let s := (subsets k t)[i]'(by simpa [masks] using hi)
  have hs := (mem_subsets k t s).mp (List.getElem_mem ..)
  let z := (range k) \ s
  have hz : z ∈ subsets k t := (mem_subsets k t z).mpr ⟨sdiff_subset,
    by simp [z,card_sdiff_of_subset hs.1,hs.2,k]; omega⟩
  have hz' : encode z ∈ masks k t := List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hz'
  have hs' : (grade k t).look i 0 = encode s := by
    rw [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,if_pos hi,List.getElem?_eq_getElem hi]
    simp [masks,s]
  have hz'' : (grade k t).look j 0 = encode z := by
    rw [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,if_pos hj,List.getElem?_eq_getElem hj,hej]
    rfl
  have hwhole (a : ℕ) : encode (range a) + 1 = 2^a := by
    induction a with
    | zero => simp [encode]
    | succ k ih => simp only [encode,sum_range_succ,pow_succ] at *; omega
  have hw := hwhole k
  have hsum : encode z + encode s = encode (range k) := sum_sdiff hs.1
  have hc : 2^k-1-(grade k t).look i 0 = (grade k t).look j 0 := by omega
  have hit := directory_hit (grade k t) hj (grade_bound k t j) (fun l hl eq => grade_unique k t l hl j hj eq)
  dsimp only
  change (complementTable (2^k) (grade k t)).look i 0 < _ ∧ _
  have he : (complementTable (2^k) (grade k t)).look i 0 = j := by
    rw [complementTable,Tape.look_tab,if_pos (show i<(grade k t).len from hi),hc,hit,Nat.add_sub_cancel]
  rw [he]
  exact ⟨hj,hc.symm⟩

abbrev Gauge := a (p w w)
abbrev Cfg := p w (p sc (p (a w) Gauge))
abbrev Row (cl : Paint) := a (c cl)
abbrev Label (cl : Paint) := a (Row cl)
abbrev Packet (t : Ty) := p Cfg t
def mode {t : Ty} : Prog false (Packet t) w := fst (.atom .fst)
def scalar {t : Ty} : Prog false (Packet t) sc := fst (snd (.atom .fst))
def perm {t : Ty} : Prog false (Packet t) (a w) := fst (snd (snd (.atom .fst)))
def gauge {t : Ty} : Prog false (Packet t) Gauge := snd (snd (snd (.atom .fst)))

def cell {cl : Paint} : Prog false (p (Packet (Row cl)) w) (c cl) :=
  let g := get (.comp (.atom .fst) gauge) (.atom .snd)
  let ix := Code.ifz (.comp (.atom .fst) mode) (.atom .snd) (fst g)
  let v := get (snd (.atom .fst)) ix
  .comp (.fork (.comp (.atom .fst) scalar)
    (.ifz (snd g) v (.comp (.fork (.atom (.cz cl)) v) (.atom (.sub cl))))) (.atom (.scale cl))
def row (cl : Paint) : Prog false (Packet (Row cl)) (Row cl) := .tab (len gauge) cell
def pickRow (cl : Paint) : Prog false (p (Packet (Label cl)) w) (Packet (Row cl)) :=
  let ix := Code.ifz (.comp (.atom .fst) mode) (.atom .snd) (get (.comp (.atom .fst) perm) (.atom .snd))
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) ix)
def label (cl : Paint) : Prog false (Packet (Label cl)) (Label cl) :=
  .tab (len perm) (.comp (pickRow cl) (row cl))
def pickLabel (cl : Paint) : Prog false (p (Packet (Bank cl)) w) (Packet (Label cl)) :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))

/-- Mode zero applies the signs only. Nonzero mode gathers complementary
rows and reads the signed transpose-gauge address. -/
def applyGauge (cl : Paint) : Prog false (Packet (Bank cl)) (Bank cl) :=
  .tab (len (.atom .snd)) (.comp (pickLabel cl) (label cl))

def value (m : ℕ) (c : ℂ) (G : Tape (ℕ×ℕ)) (U : Tape ℂ) (x : ℕ) :=
  let p := G.look x (0,0)
  let v := U.look (if m=0 then x else p.1) 0
  c*(if p.2=0 then v else -v)

def image (m : ℕ) (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U : Data) : Data :=
  Tape.tab U.len fun l => Tape.tab P.len fun i => Tape.tab G.len
    (value m c G ((U.look l (Tape.empty _)).look (if m=0 then i else P.look i 0) (Tape.empty _)))

theorem applyGauge_ok (cl : Paint) (m : ℕ) (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U : Data) :
    (run (applyGauge cl) ((m,c,P,G),U)).OK (image m c P G U)
      (250*(U.len+1)*(P.len+1)*(G.len+1)) (U.len+P.len+G.len+2) := by
  let cap := U.len+P.len+G.len+2
  let cfg : Cfg.T := (m,c,P,G)
  have hrow (X : Tape ℂ) : (run (row cl) (cfg,X)).OK (Tape.tab G.len (value m c G X)) (155*(G.len+1)) cap := by
    have hc (i : ℕ) (_ : i < G.len) : (run (cell (cl:=cl)) ((cfg,X),i)).OK (value m c G X i) 140 cap := by
      by_cases hm : m=0 <;> by_cases hs : (G.look i (0,0)).2=0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [cell,mode,scalar,gauge,fst,snd,get,cfg,value,Code.run,Atom.run,Bill.one,Bill.pay,
          Bill.pass,Ty.blank,hm,hs,cap]
    have hb := Bill.tab_ok (fun _ => 140) G.len cap (0:ℂ) (by dsimp [cap]; omega) hc
    have hl : (run (len gauge : Prog false (Packet (Row cl)) w) (cfg,X)).OK G.len 11 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,gauge,snd,cfg,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,cap]
      omega
    exact ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hlabel (X : Tape (Tape ℂ)) : (run (label cl) (cfg,X)).OK
      (Tape.tab P.len fun i => Tape.tab G.len (value m c G (X.look (if m=0 then i else P.look i 0) (Tape.empty _))))
      (195*(P.len+1)*(G.len+1)) cap := by
    have hi (i : ℕ) : (run (pickRow cl) ((cfg,X),i)).OK
        (cfg,X.look (if m=0 then i else P.look i 0) (Tape.empty _)) 30 cap := by
      by_cases h : m=0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [pickRow,mode,perm,fst,snd,get,cfg,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,Ty.blank,h]
    have hr (i : ℕ) (_ : i < P.len) := seq (hi i) (hrow _)
    have hb := Bill.tab_ok (fun _ => 30+155*(G.len+1)+1) P.len cap (Tape.empty ℂ) (by dsimp [cap]; omega) hr
    have hl : (run (len perm : Prog false (Packet (Label cl)) w) (cfg,X)).OK P.len 11 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,perm,fst,snd,cfg,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,cap]
      omega
    exact ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; ring_nf; omega) le_rfl
  have hi (i : ℕ) : (run (pickLabel cl) ((cfg,U),i)).OK (cfg,U.look i (Tape.empty _)) 18 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [pickLabel,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hr (i : ℕ) (_ : i < U.len) := seq (hi i) (hlabel _)
  have hb := Bill.tab_ok (fun _ => 18+195*(P.len+1)*(G.len+1)+1) U.len cap (Tape.empty _) (by dsimp [cap]; omega) hr
  have hl : (run (len (.atom .snd) : Prog false (Packet (Bank cl)) w) (cfg,U)).OK U.len 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,cfg,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,cap]
    omega
  exact ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; ring_nf; omega) le_rfl

open MiddleGradeTraversalRAM

abbrev Tail := p sc (p (a w) Gauge)
abbrev Input (cl : Paint) := p (p w Tail) (Bank cl)

def preArgs {cl : Paint} : Prog false (Input cl) (Packet (Bank cl)) :=
  .fork (.fork (.atom (.lit 0)) (.fork (.atom .cone) (snd (snd (.atom .fst))))) (.atom .snd)

def postArgs {cl : Paint} : Prog false (p Tail (Acc cl)) (Packet (Bank cl)) :=
  .fork (.fork (.atom (.lit 1)) (.atom .fst)) (snd (.atom .snd))

/-- The `MiddleBatch.transform` data path, with its supplied physical gauge
and final scale. The only open port is the existing grade-boundary router. -/
def transform (cl : Paint) : Code false (PortB cl) (Input cl) (Bank cl) :=
  let pre := Code.comp (.importClosed preArgs) (.importClosed (applyGauge cl))
  let inner := Code.comp (.fork (.comp (.atom .fst) (.atom .fst)) pre) (traversal cl)
  .comp (.fork (.comp (.atom .fst) (.atom .snd)) inner)
    (.comp (.importClosed postArgs) (.importClosed (applyGauge cl)))

theorem oseq {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem opair {r : Port} {s t u : Ty} (h : Handler r) {f : Code false r s t} {g : Code false r s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

/-- Charge both complete gauge passes around the very same execution
of the grade traversal on the chirped input. -/
theorem transform_ok (cl : Paint) (route : Handler (PortB cl)) (t : ℕ) (s : ℂ) (P : Tape ℕ)
    (G : Tape (ℕ×ℕ)) (U Y : Data) (c : ℂ) (work cap : ℕ)
    (h1 : U.len+P.len+G.len+2 ≤ cap) (h2 : Y.len+P.len+G.len+2 ≤ cap)
    (ht : ((traversal cl).run route (t,image 0 1 P G U)).OK (c,Y) work cap) :
    ((transform cl).run route ((t,s,P,G),U)).OK (image 1 s P G Y)
      (work + 250*(U.len+1)*(P.len+1)*(G.len+1) +
        250*(Y.len+1)*(P.len+1)*(G.len+1) + 60) cap := by
  let x : (Input cl).T := ((t,s,P,G),U)
  have hpre : (run (preArgs (cl:=cl)) x).OK ((0,1,P,G),U) 16 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [preArgs,snd,x,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
  have hpost : (run (postArgs (cl:=cl)) ((s,P,G),c,Y)).OK ((1,s,P,G),Y) 12 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [postArgs,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
    omega
  have p := oseq route (f:=.importClosed preArgs) (g:=.importClosed (applyGauge cl))
    (hpre.pay (t:=1) (Nat.zero_le cap))
    (((applyGauge_ok cl 0 1 P G U).mono le_rfl h1).pay (t:=1) (Nat.zero_le cap))
  have ht' : ((Code.comp (.atom .fst) (.atom .fst) : Code false (PortB cl) (Input cl) w).run route x).OK t 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hinner := oseq route (opair route ht' p) ht
  have htail : ((Code.comp (.atom .fst) (.atom .snd) : Code false (PortB cl) (Input cl) Tail).run route x).OK
      (s,P,G) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have post := oseq route (f:=.importClosed postArgs) (g:=.importClosed (applyGauge cl))
    (hpost.pay (t:=1) (Nat.zero_le cap))
    (((applyGauge_ok cl 1 s P G Y).mono le_rfl h2).pay (t:=1) (Nat.zero_le cap))
  exact (oseq route (opair route htail hinner) post).mono (by omega) le_rfl


/-- Form the scalar power of two by repeated charged doubling. -/
def twoPower : Prog false w sc :=
  let acc : Prog false (p w (p w sc)) sc := snd (.atom .snd)
  .loop (.atom .id) (.atom .cone) (.comp (.fork acc acc) (.atom (.add .scalar)))

theorem twoPower_ok (e cap : ℕ) (he : e ≤ cap) : (run twoPower e).OK ((2:ℂ)^e) (15*(e+1)) cap := by
  let acc : Prog false (p w (p w sc)) sc := snd (.atom .snd)
  let body : Prog false (p w (p w sc)) sc := .comp (.fork acc acc) (.atom (.add .scalar))
  have step (i : ℕ) (_ : i<e) : (run body (e,i,(2:ℂ)^i)).OK ((2:ℂ)^(i+1)) 11 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> norm_num [body,acc,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,pow_succ]
    ring
  have hs := Bill.native_steps_ok (v:=fun i => (2:ℂ)^i) (f:=fun i z => run body (e,i,z))
    (fun _ => 11) e cap he step
  rw [pow_zero] at hs
  have h := ((Bill.one_ok e cap).pass (f:=fun n => (Bill.one (1:ℂ)).pass
    (fun z => Bill.steps z (fun i z => run body (e,i,z)) n))
    ((Bill.one_ok (1:ℂ) cap).pass hs)).pay (t:=1) (Nat.zero_le cap)
  exact h.mono (by simp; omega) le_rfl

abbrev ScaleArgs := p (p w w) sc
def denominator : Prog false ScaleArgs sc :=
  .ifz (op .mod (fst (.atom .fst)) (.atom (.lit 2))) (.atom .snd)
    (.comp (.fork (.atom (.cz .scalar)) (.atom .snd)) (.atom (.sub .scalar)))

/-- Compute the exact executable final factor from the grade t, the exponent
`A*f/2`, and the traversal's returned coefficient. -/
def finalScale : Prog false ScaleArgs sc :=
  .comp (.fork (.comp (snd (.atom .fst)) twoPower) (.comp denominator (.atom .inv))) (.atom (.scale .scalar))

theorem finalScale_ok (t e : ℕ) :
    (run finalScale ((t,e),coefficient t t)).OK ((2:ℂ)^e / (t.factorial:ℂ)^2)
      (15*(e+1)+40) (t+e+3) := by
  let cap := t+e+3
  let x : ScaleArgs.T := ((t,e),coefficient t t)
  have he : (run (snd (.atom .fst) : Prog false ScaleArgs w) x).OK e 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hn := seq he (twoPower_ok e cap (by dsimp [cap]; omega))
  have hd : (run denominator x).OK ((t.factorial:ℂ)^2) 20 cap := by
    by_cases ht : t%2=0
    · have hp : (-1:ℂ)^t = 1 := (Nat.even_iff.mpr ht).neg_one_pow
      refine ⟨?_,?_,?_,?_⟩ <;> simp [denominator,op,fst,x,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pay,Bill.pass,ht,coefficient_top,hp,cap]
    · have hodd : Odd t := Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])
      have hp : (-1:ℂ)^t = -1 := hodd.neg_one_pow
      refine ⟨?_,?_,?_,?_⟩ <;> simp [denominator,op,fst,x,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pay,Bill.pass,ht,coefficient_top,hp,cap]
      omega
  have hnz : (t.factorial:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero t)
  have hinv : (run (.atom .inv : Prog false sc sc) ((t.factorial:ℂ)^2)).OK
      (((t.factorial:ℂ)^2)⁻¹) 1 cap := ⟨rfl,le_rfl,Nat.zero_le _,hnz⟩
  have hprod := pair hn (seq hd hinv)
  have hscale : (run (.atom (.scale .scalar) : Prog false (p sc sc) sc)
      ((2:ℂ)^e,((t.factorial:ℂ)^2)⁻¹)).OK ((2:ℂ)^e / (t.factorial:ℂ)^2) 1 cap := by
    rw [div_eq_mul_inv]
    exact ⟨rfl,le_rfl,Nat.zero_le _,trivial⟩
  exact (seq hprod hscale).mono (by omega) le_rfl


abbrev Params := p (p w w) (p (a w) Gauge)
abbrev Prepared (cl : Paint) := p Params (Bank cl)
abbrev OutputArgs (cl : Paint) := p Params (Acc cl)

def chirp {cl : Paint} : Prog false (Prepared cl) (Packet (Bank cl)) :=
  .fork (.fork (.atom (.lit 0)) (.fork (.atom .cone) (snd (.atom .fst)))) (.atom .snd)
def scaleArgs {cl : Paint} : Prog false (OutputArgs cl) ScaleArgs :=
  .fork (fst (.atom .fst)) (fst (.atom .snd))
def calibrated {cl : Paint} : Prog false (OutputArgs cl) (Packet (Bank cl)) :=
  .fork (.fork (.atom (.lit 1)) (.fork (.comp scaleArgs finalScale) (snd (.atom .fst)))) (snd (.atom .snd))

/-- With exponent `e=A*f/2` supplied as a word, the actual scalar produced
by traversal sets the readout normalization. -/
def normalized (cl : Paint) : Code false (PortB cl) (Prepared cl) (Bank cl) :=
  let pre := Code.comp (.importClosed chirp) (.importClosed (applyGauge cl))
  let inner := Code.comp (.fork (.comp (.comp (.atom .fst) (.atom .fst)) (.atom .fst)) pre) (traversal cl)
  .comp (.fork (.atom .fst) inner) (.comp (.importClosed calibrated) (.importClosed (applyGauge cl)))

theorem normalized_ok (cl : Paint) (route : Handler (PortB cl)) (t e : ℕ) (P : Tape ℕ)
    (G : Tape (ℕ×ℕ)) (U Y : Data) (work cap : ℕ)
    (h1 : U.len+P.len+G.len+2 ≤ cap) (h2 : Y.len+P.len+G.len+2 ≤ cap) (h3 : t+e+3 ≤ cap)
    (ht : ((traversal cl).run route (t,image 0 1 P G U)).OK (coefficient t t,Y) work cap) :
    ((normalized cl).run route (((t,e),P,G),U)).OK (image 1 ((2:ℂ)^e / (t.factorial:ℂ)^2) P G Y)
      (work + 250*(U.len+1)*(P.len+1)*(G.len+1) + 250*(Y.len+1)*(P.len+1)*(G.len+1)
        + 15*(e+1)+150) cap := by
  let x : (Prepared cl).T := (((t,e),P,G),U)
  let out : (OutputArgs cl).T := (((t,e),P,G),coefficient t t,Y)
  let s := (2:ℂ)^e / (t.factorial:ℂ)^2
  have hpre : (run (chirp (cl:=cl)) x).OK ((0,1,P,G),U) 12 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [chirp,snd,x,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
  have ha : (run (scaleArgs (cl:=cl)) out).OK ((t,e),coefficient t t) 8 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [scaleArgs,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hs := seq ha ((finalScale_ok t e).mono le_rfl h3)
  have hp : (run (snd (.atom .fst) : Prog false (OutputArgs cl) (p (a w) Gauge)) out).OK (P,G) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hz := pair (f:=(.atom (.lit 1) : Prog false (OutputArgs cl) w)) (x:=out)
    (Bill.word_ok (show 1 ≤ cap by omega)) (pair hs hp)
  have hdata : (run (snd (.atom .snd) : Prog false (OutputArgs cl) (Bank cl)) out).OK Y 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have ready := pair hz hdata
  have pre := oseq route (f:=.importClosed chirp) (g:=.importClosed (applyGauge cl))
    (hpre.pay (t:=1) (Nat.zero_le cap)) (((applyGauge_ok cl 0 1 P G U).mono le_rfl h1).pay (t:=1) (Nat.zero_le cap))
  have ht' : ((Code.comp (.comp (.atom .fst) (.atom .fst)) (.atom .fst) :
      Code false (PortB cl) (Prepared cl) w).run route x).OK t 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have inner := oseq route (opair route ht' pre) ht
  have both := opair route (f:=(.atom .fst : Code false (PortB cl) (Prepared cl) Params))
    (x:=x) (Bill.one_ok ((t,e),P,G) cap) inner
  have post := oseq route (f:=.importClosed calibrated) (g:=.importClosed (applyGauge cl))
    (ready.pay (t:=1) (Nat.zero_le cap)) (((applyGauge_ok cl 1 s P G Y).mono le_rfl h2).pay (t:=1) (Nat.zero_le cap))
  exact (oseq route both post).mono (by omega) le_rfl


end
end AdaptiveDFT.MiddleGaugeReadoutRAM


