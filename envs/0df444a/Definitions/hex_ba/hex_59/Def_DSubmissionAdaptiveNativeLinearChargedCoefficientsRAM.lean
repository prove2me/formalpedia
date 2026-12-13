-- Prove2me | Definitions.hex_ba.hex_59.Def_DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM
-- name    : DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:19:51.882126+00:00
-- url     : https://prove2.me/theorems/ba59e98a-3348-5bd3-8a1e-497f9d555dce
-- title:
--   D module Submission.AdaptiveNative.LinearChargedCoefficientsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_dd.hex_ae.Def_DSubmissionAdaptiveNativeLinearChargedDescriptorsRAM
import Mathlib.Algebra.Group.ForwardDiff

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Scalar tables for the charged equality rectangles

The first tape contains the product at every distance. The second contains
the Newton coefficients obtained by taking forward differences of the reversed
distance table. The Gregory–Newton formula gives the subtraction recurrence
used by the reference router. -/

namespace AdaptiveDFT.LinearChargedCoefficientsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
noncomputable section

abbrev Scalars := a sc
abbrev Data := p w Scalars
abbrev Index := p Data w
abbrev ProductStep := p Index (p w sc)
abbrev DeltaStep := p Index (p w Scalars)

def fst {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .fst)
def snd {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .snd)
def op {s : Ty} (o : NOp) (a b : Prog false s w) := Code.comp (.fork a b) (.atom (.int o))
def get {s u : Ty} (a : Prog false s (Ty.a u)) (i : Prog false s w) := Code.comp (.fork a i) (.atom .look)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def inc {s : Ty} (f : Prog false s w) := op .add f (lit 1)
def mul {s : Ty} (a b : Prog false s sc) := Code.comp (.fork a b) (.atom (.scale .scalar))
def sub {s : Ty} (a b : Prog false s sc) := Code.comp (.fork a b) (.atom (.sub .scalar))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))
theorem tab {s t : Ty} {f : Prog false s w} {g : Prog false (p s w) t}
    {x : s.T} {n c d cap : ℕ} {v : ℕ→t.T} (h : (run f x).OK n c cap) (hn : n≤cap)
    (hr : ∀ i<n, (run g (x,i)).OK (v i) d cap) :
    (run (.tab f g) x).OK (Tape.tab n v) (c+4+n*(d+4)) cap := by
  have ht := Bill.tab_ok (fun _ => d) n cap t.blank hn hr
  exact ((h.pass (f:=fun z => Bill.tab z t.blank (fun i => run g (x,i))) ht).pay (t:=1) (Nat.zero_le cap)).mono
    (by simp; ring_nf; omega) le_rfl
theorem loop {s t : Ty} {f : Prog false s w} {g : Prog false s t} {a : Prog false (p s (p w t)) t}
    {x : s.T} {n c d e cap : ℕ} {v : ℕ→t.T} (h : (run f x).OK n c cap) (hn : n≤cap)
    (hg : (run g x).OK (v 0) d cap) (hr : ∀ i<n, (run a (x,i,v i)).OK (v (i+1)) e cap) :
    (run (.loop f g a) x).OK (v n) (c+d+3+n*(e+1)) cap := by
  have hs := Bill.native_steps_ok (v:=v) (f:=fun i z => run a (x,i,z)) (fun _ => e) n cap hn hr
  let it (k : ℕ) := (run g x).pass fun z => Bill.steps z (fun i y => run a (x,i,y)) k
  exact ((h.pass (f:=it) (hg.pass hs)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

def productAt (s r : ℕ) : ℂ := ∏ h ∈ range r, (1-(s:ℂ)/(2*(h+1:ℕ):ℕ))
def P (L s : ℕ) := productAt s (L/2)
def coeff (L t : ℕ) : ℂ := ((fwdDiff (1:ℕ))^[t] (fun j => P L (L-j))) 0

theorem coeff_recurrence (L t : ℕ) :
    coeff L t=P L (L-t)-∑ j ∈ range t, (t.choose j:ℂ)*coeff L j := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun j:ℕ => P L (L-j)) t 0
  simp only [nsmul_eq_mul,Nat.cast_id,Nat.mul_one,zero_add,Finset.sum_range_succ,
    Nat.choose_self,Nat.cast_one,one_mul] at h
  unfold coeff
  linear_combination -h

def integers (L : ℕ) := Tape.tab (L+1) (fun j => (j:ℂ))
def products (L : ℕ) := Tape.tab (L+1) (P L)
def coefficients (L : ℕ) := Tape.tab (L/2+1) (coeff L)

def scalars : Prog false w Scalars := .tab (inc (.atom .id)) ((.atom .snd : Prog false (p w w) w).comp MiddleGradeInjectionRAM.integer)
def update : Prog false ProductStep sc :=
  let st := snd (fst (.atom .fst))
  let hv := fst (.atom .snd)
  let nums := snd (fst (.atom .fst))
  let j := snd (.atom .fst)
  mul (snd (.atom .snd)) (sub (.atom .cone) (mul (get nums j) ((get st (op .mul (lit 2) (inc hv))).comp (.atom .inv))))
def half : Prog false Index w := op .div (fst (.atom .fst)) (lit 2)
def polynomial : Prog false Index sc := .loop half (.atom .cone) update
def pTable : Prog false Data Scalars := .tab (inc (.atom .fst)) polynomial

def reverseCell : Prog false (p Index w) sc :=
  let d := fst (.atom .fst)
  get (snd d) (op .sub (fst d) (.atom .snd))
def initial : Prog false Index Scalars := .tab (inc (.atom .snd)) reverseCell
def diffCell : Prog false (p Scalars w) sc :=
  sub (get (.atom .fst) (inc (.atom .snd))) (get (.atom .fst) (.atom .snd))
def diff : Prog false Scalars Scalars := .tab (op .sub (.atom .len) (lit 1)) diffCell
def delta : Prog false DeltaStep Scalars := (snd (.atom .snd)).comp diff
def differences : Prog false Index Scalars := .loop (.atom .snd) initial delta
def coefficient : Prog false Index sc := differences.comp (get (.atom .id) (lit 0))
def cTable : Prog false Data Scalars := .tab (inc (op .div (.atom .fst) (lit 2))) coefficient
def buildP : Prog false w Data := (.fork (.atom .id) scalars : Prog false w Data).comp (.fork (.atom .fst) pTable)

/-- Emit both tables once, using only word operations and field arithmetic. -/
def compile : Prog false w (p Scalars Scalars) := buildP.comp (.fork (.atom .snd) cTable)

theorem scalars_ok (L c : ℕ) (hL : L+2≤c) : (run scalars L).OK (integers L) (30*(L+2)^2) c := by
  have hn : (run (inc (.atom .id) : Prog false w w) L).OK (L+1) 7 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inc,op,lit,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one]; omega
  have hr (j : ℕ) (hj : j<L+1) := (seq (f:=(.atom .snd : Prog false (p w w) w)) (x:=(L,j)) (Bill.one_ok j c)
    (MiddleGradeInjectionRAM.integer_ok j c (by omega))).mono (show 1+12*(j+1)+1≤12*(L+1)+3 by omega) le_rfl
  exact (tab hn (by omega) hr).mono (by nlinarith) le_rfl

theorem polynomial_ok (L s c : ℕ) (hs : s≤L) (hL : L+2≤c) :
    (run polynomial ((L,integers L),s)).OK (P L s) (110*(L+1)) c := by
  let x : Index.T := ((L,integers L),s)
  have hn : (run half x).OK (L/2) 10 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [half,fst,op,lit,x,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one]; omega
  have hzero : (run (.atom .cone : Prog false Index sc) x).OK (productAt s 0) 1 c := by
    rw [show productAt s 0=1 by simp [productAt]]
    exact Bill.one_ok (1:ℂ) c
  have hr (j : ℕ) (hj : j<L/2) : (run update (x,j,productAt s j)).OK (productAt s (j+1)) 95 c := by
    have hd : 2*(j+1)<L+1 := by omega
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp [update,fst,snd,op,lit,inc,mul,sub,get,integers,x,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,
        Bill.word,Bill.one,Ty.blank,Tape.look_tab,show s<L+1 by omega,hd,productAt,Finset.prod_range_succ,div_eq_mul_inv] <;> try omega
    exact_mod_cast (Nat.succ_ne_zero j)
  exact (loop hn (by omega) hzero hr).mono (by omega) le_rfl

theorem pTable_ok (L c : ℕ) (hL : L+2≤c) :
    (run pTable (L,integers L)).OK (products L) (130*(L+2)^2) c := by
  have hn : (run (inc (.atom .fst) : Prog false Data w) (L,integers L)).OK (L+1) 7 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inc,op,lit,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one]; omega
  exact (tab hn (by omega) (fun i hi => polynomial_ok L i c (by omega) hL)).mono (by nlinarith) le_rfl

def differenceTable (L t j : ℕ) := Tape.tab (t+1-j) (fun i =>
  ((fwdDiff (1:ℕ))^[j] (fun r => P L (L-r))) i)

theorem coefficient_ok (L t c : ℕ) (ht : t≤L) (hL : L+2≤c) :
    (run coefficient ((L,products L),t)).OK (coeff L t) (100*(L+2)^2) c := by
  let x : Index.T := ((L,products L),t)
  let v := differenceTable L t
  have hlen : (run (inc (.atom .snd) : Prog false Index w) x).OK (t+1) 7 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inc,op,lit,x,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one]; omega
  have hrow (i : ℕ) (_hi : i<t+1) : (run reverseCell (x,i)).OK (P L (L-i)) 25 c := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [reverseCell,fst,snd,get,op,x,products,Code.run,Atom.run,NOp.run,
      Bill.pay,Bill.pass,Bill.word,Bill.one,Ty.blank,Tape.look_tab,show L-i<L+1 by omega]; omega
  have hinit : (run initial x).OK (v 0) (7+4+(t+1)*(25+4)) c := tab hlen (by omega) hrow
  have hdelta (j : ℕ) (hj : j<t) : (run delta (x,j,v j)).OK (v (j+1)) (55*(L+1)) c := by
    let T := v j
    have hn : (run (op .sub (.atom .len) (lit 1) : Prog false Scalars w) T).OK (t-j) 8 c := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [op,lit,T,v,differenceTable,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one] <;> try omega
      change (t+1-j-1:ℕ) = t-j
      omega
    have hd (i : ℕ) (hi : i<t-j) : (run diffCell (T,i)).OK (((fwdDiff (1:ℕ))^[j+1] (fun r => P L (L-r))) i) 24 c := by
      have hi₁ : i+1<t+1-j := by omega
      have hi₀ : i<t+1-j := by omega
      refine ⟨?_,?_,?_,?_⟩ <;> simp [diffCell,inc,op,lit,get,sub,T,v,differenceTable,Code.run,Atom.run,NOp.run,
        Bill.pay,Bill.pass,Bill.word,Bill.one,Ty.blank,Tape.look_tab,hi₁,hi₀,Function.iterate_succ_apply',fwdDiff]; omega
    have hget : (run (snd (.atom .snd) : Prog false DeltaStep Scalars) (x,j,v j)).OK T 3 c := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
    have hh := seq hget (g:=diff) (tab hn (by omega) hd)
    change (run ((snd (.atom .snd) : Prog false DeltaStep Scalars).comp diff) (x,j,v j)).OK (Tape.tab (t+1-(j+1)) _) _ _
    rw [Nat.add_sub_add_right]
    exact hh.mono (by omega) le_rfl
  have hloop := loop (f:=(.atom .snd : Prog false Index w)) (x:=x) (Bill.one_ok t c) (by omega) hinit hdelta
  have hlast : (run (get (.atom .id) (lit 0) : Prog false Scalars sc) (v t)).OK (coeff L t) 6 c := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [get,lit,v,differenceTable,coeff,Tape.look_tab,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
  exact (seq (f:=differences) hloop hlast).mono (by nlinarith [Nat.mul_le_mul_right (55*(L+1)+1) ht]) le_rfl

theorem compile_ok (L : ℕ) : (run compile L).OK (products L,coefficients L) (400*(L+2)^3) (L+2) := by
  let c := L+2
  have hp := seq (pair (f:=(.atom .id : Prog false w w)) (x:=L) (Bill.one_ok L c) (scalars_ok L c le_rfl))
    (pair (f:=(.atom .fst : Prog false Data w)) (Bill.one_ok L c) (pTable_ok L c le_rfl))
  have hn : (run (inc (op .div (.atom .fst) (lit 2)) : Prog false Data w) (L,products L)).OK (L/2+1) 15 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [inc,op,lit,c,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
  have hr := tab hn (by dsimp [c]; omega) (fun t ht => coefficient_ok L t c (by omega) le_rfl)
  exact (seq (f:=buildP) hp (g:=.fork (.atom .snd) cTable) (pair (Bill.one_ok (products L) c) hr)).mono
    (by have hh := Nat.mul_le_mul_right (100*(L+2)^2+4) (show L/2+1≤L+1 by omega); nlinarith) le_rfl

def polynomialInMatches (L : ℕ) : Polynomial ℂ :=
  ∏ h ∈ range (L/2), (1-(Polynomial.C (L:ℂ)-Polynomial.X)*Polynomial.C (((2*(h+1):ℕ):ℂ)⁻¹))

theorem eval_matches (L j : ℕ) (hj : j≤L) :
    (polynomialInMatches L).eval (j:ℂ)=P L (L-j) := by
  simp [polynomialInMatches,P,productAt,Polynomial.eval_prod,Nat.cast_sub hj,div_eq_mul_inv]

theorem degree_matches (L : ℕ) : (polynomialInMatches L).natDegree≤L/2 := by
  unfold polynomialInMatches
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (L/2), 1 := by
      apply Finset.sum_le_sum
      intro i _
      compute_degree
    _ = _ := by simp

/-- Coefficients above the retained part of the table vanish throughout
the physically relevant interval of equality counts. -/
theorem coeff_zero (L t : ℕ) (ht : L/2<t) (hL : t≤L) : coeff L t=0 := by
  have hdiff := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P:=polynomialInMatches L) ((degree_matches L).trans_lt ht)) (0:ℂ)
  change ((fwdDiff (1:ℂ))^[t] (polynomialInMatches L).eval) 0=0 at hdiff
  rw [coeff,fwdDiff_iter_eq_sum_shift,←hdiff,fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro j hj
  have hjL : j≤L := by have := mem_range.mp hj; omega
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one,zero_add,eval_matches _ _ hjL]

theorem charged_value (L e : ℕ) (he : e≤L) :
    ∑ j ∈ range (L/2+1), (e.choose j:ℂ)*coeff L j = P L (L-e) := by
  have hh := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun j:ℕ => P L (L-j)) e 0
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one,zero_add] at hh
  rw [hh]
  change (∑ j ∈ range (L/2+1), (e.choose j:ℂ)*coeff L j) = ∑ j ∈ range (e+1), (e.choose j:ℂ)*coeff L j
  by_cases h : e≤L/2
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : e+1≤L/2+1)) _ (by intros; rfl)
    intro j hj
    have hlt : e<j := by have := (Finset.mem_sdiff.mp hj).2; simp at this; omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : L/2+1≤e+1)) _ (by intros; rfl)
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_sdiff.mp hj
    simp only [mem_range,not_lt] at hj₁ hj₂
    simp [coeff_zero L j (by omega) (by omega)]

theorem P_zero (L : ℕ) : P L 0=1 := by simp [P,productAt]
theorem P_even (L s : ℕ) (hs : 0<s) (hL : s≤L) (he : Even s) : P L s=0 := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := by exact ⟨a-1,by omega⟩
  have hj : j∈range (L/2) := mem_range.mpr (by omega)
  have hden : ((2*(j+1):ℕ):ℂ)≠0 := by exact_mod_cast (show 2*(j+1)≠0 by omega)
  apply Finset.prod_eq_zero hj
  rw [show s=2*(j+1) by omega]
  rw [div_self hden,sub_self]

/-- Numerical identity of one pair after sharing its charged support
rows and assigning its unique odd free contribution. -/
theorem pencil_identity (L s : ℕ) (hs : s≤L) :
    (∑ j ∈ range (L/2+1), ((L-s).choose j:ℂ)*coeff L j) +
      (if Odd s then -P L s else 0) = if s=0 then 1 else 0 := by
  rw [charged_value L (L-s) (Nat.sub_le ..),Nat.sub_sub_self hs]
  by_cases hz : s=0
  · simp [hz,P_zero]
  · by_cases ho : Odd s
    · simp [hz,ho]
    · simp [hz,ho,P_even L s (by omega) hs (Nat.not_odd_iff_even.mp ho)]


abbrev Layer := LinearChargedDescriptorsRAM.Layer
abbrev Weighted := p sc Layer
abbrev Cache := p (p Scalars Scalars) (a Layer)
def weightedLayer : Prog false (p Cache w) Weighted :=
  .fork (get (snd (fst (.atom .fst))) (.atom .snd)) (get (snd (.atom .fst)) (.atom .snd))
def collect : Prog false Cache (p Scalars (a Weighted)) :=
  .fork (fst (.atom .fst)) (.tab ((.atom .snd : Prog false Cache (a Layer)).comp (.atom .len)) weightedLayer)

/-- Each charged layer shares a single Newton scalar. Also retain the
distance table for the negative weights of the free layers. -/
def prepared : Prog false LinearChargedDescriptorsRAM.Config (p Scalars (a Weighted)) :=
  (Code.fork ((.atom .fst : Prog false LinearChargedDescriptorsRAM.Config w).comp compile)
    LinearChargedDescriptorsRAM.compile).comp collect

def weighted (q L : ℕ) := Tape.tab (L/2+1) (fun t => (coeff L t,LinearChargedDescriptorsRAM.layer q L t))

theorem prepared_ok (q L : ℕ) (hq : 0<q) :
    (run prepared (L,q)).OK (products L,weighted q L)
      (400*(L+2)^3+LinearChargedDescriptorsRAM.work q L+40*(L+2)) (LinearChargedDescriptorsRAM.cap q L) := by
  let c := LinearChargedDescriptorsRAM.cap q L
  have hc : L+2≤c := by dsimp [c,LinearChargedDescriptorsRAM.cap]; omega
  let cache : Cache.T := ((products L,coefficients L),LinearChargedDescriptorsRAM.family q L)
  have hinit := pair (seq (f:=(.atom .fst : Prog false LinearChargedDescriptorsRAM.Config w)) (x:=(L,q))
    (Bill.one_ok L c) ((compile_ok L).mono le_rfl hc)) (LinearChargedDescriptorsRAM.compile_ok q L hq)
  have hsize : (run ((.atom .snd : Prog false Cache (a Layer)).comp (.atom .len)) cache).OK (L/2+1) 3 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word,cache,
      LinearChargedDescriptorsRAM.family]; omega
  have hrow (t : ℕ) (ht : t<L/2+1) : (run weightedLayer (cache,t)).OK
      (coeff L t,LinearChargedDescriptorsRAM.layer q L t) 24 c := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [weightedLayer,fst,snd,get,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,
      cache,coefficients,LinearChargedDescriptorsRAM.family,Tape.look_tab,ht,Ty.blank]
  have hprod : (run (fst (.atom .fst) : Prog false Cache Scalars) cache).OK (products L) 3 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  exact (seq hinit (g:=collect) (pair hprod (tab hsize (by omega) hrow))).mono (by omega) le_rfl


end
end AdaptiveDFT.LinearChargedCoefficientsRAM


