-- Prove2me | Definitions.hex_64.hex_48.Def_DSubmissionAdaptiveNativeFlatLabelConvolutionRAM
-- name    : DSubmissionAdaptiveNativeFlatLabelConvolutionRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:13:27.029398+00:00
-- url     : https://prove2.me/theorems/64486014-95e0-59b0-a700-d5fdec94604e
-- title:
--   D module Submission.AdaptiveNative.FlatLabelConvolutionRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_98.hex_b8.Def_DSubmissionAdaptiveNativeAdaptiveLinearCover

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Flat, strided XOR convolution across kernel labels

Rows are contiguous, with physical address `label * V + column`.
The two unnormalized label Walsh transforms use the existing direct RAM
butterfly. A scalar spectrum, already divided by the number of labels,
is read once per occupied data entry in between.
-/

namespace AdaptiveDFT.FlatLabelConvolutionRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover AdaptiveSignedRoutingRAM.Butterfly
noncomputable section

abbrev Input (cl : Paint) := p (p w w) (p (a sc) (a (c cl)))
abbrev Payload (cl : Paint) := a (c cl)
def fst {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .fst)
def snd {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .snd)
def get {s t : Ty} (a : Prog false s (Ty.a t)) (i : Prog false s w) := Code.comp (.fork a i) (.atom .look)
theorem seq_ok {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair_ok {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

def inputOfPass {cl : Paint} : Prog false (Input cl) (DirectInput cl) :=
  .fork (fst (.atom .fst)) (.fork (snd (.atom .fst)) (snd (.atom .snd)))
def directPass (cl : Paint) : Prog false (Input cl) (Payload cl) :=
  .comp inputOfPass direct

abbrev Point (cl : Paint) := p (Input cl) w
def entry (cl : Paint) : Prog false (Point cl) (c cl) :=
  let args : Prog false (Point cl) (Input cl) := .atom .fst
  let columnWidth := snd (fst args)
  let label := Code.comp (.fork (.atom .snd) columnWidth) (.atom (.int .div))
  .comp (.fork (get (fst (snd args)) label) (get (snd (snd args)) (.atom .snd))) (.atom (.scale cl))
def multiply (cl : Paint) : Prog false (Input cl) (Payload cl) :=
  .tab (.comp (snd (.atom .snd)) (.atom .len)) (entry cl)

def withPayload {cl : Paint} (f : Prog false (Input cl) (Payload cl)) : Prog false (Input cl) (Input cl) :=
  .fork (.atom .fst) (.fork (fst (.atom .snd)) f)

/-- The full fixed code has no recursive port. -/
def mix (cl : Paint) : Prog false (Input cl) (Payload cl) :=
  .comp (withPayload (directPass cl)) (.comp (withPayload (multiply cl)) (directPass cl))

def weighted (V : ℕ) (spec X : Tape ℂ) :=
  Tape.tab X.len fun i => spec.look (i/V) 0 * X.look i 0

def result (ell V : ℕ) (spec X : Tape ℂ) :=
  iterLayers V (weighted V spec (iterLayers V X ell)) ell

theorem withPayload_ok {cl : Paint} (f : Prog false (Input cl) (Payload cl))
    (ell V : ℕ) (spec X Y : Tape ℂ) (w cap : ℕ)
    (h : (run f ((ell,V),spec,X)).OK Y w cap) :
    (run (withPayload f) ((ell,V),spec,X)).OK ((ell,V),spec,Y) (w+6) cap := by
  let x : (Input cl).T := ((ell,V),spec,X)
  have hs : (run (fst (.atom .snd) : Prog false (Input cl) (a sc)) x).OK spec 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [fst,Code.run,Atom.run,Bill.pass,Bill.pay,Bill.one]
  exact (pair_ok (f:=(.atom .fst : Prog false (Input cl) (p Ty.w Ty.w))) (x:=x)
    (Bill.one_ok (ell,V) cap) (pair_ok hs h)).mono (by omega) le_rfl

theorem directPass_ok (cl : Paint) (ell V : ℕ) (spec X : Tape ℂ) (cap : ℕ)
    (hc : X.len + V*2^ell + ell + 4 ≤ cap) :
    (run (directPass cl) ((ell,V),spec,X)).OK (iterLayers V X ell) (96*(X.len+1)*(ell+1)+15) cap := by
  have ha : (run (inputOfPass (cl:=cl)) ((ell,V),spec,X)).OK (ell,V,X) 13 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [inputOfPass,fst,snd,Code.run,Atom.run,Bill.pass,Bill.pay,Bill.one]
  exact (seq_ok ha ((direct_ok cl V X ell).mono le_rfl hc)).mono (by omega) le_rfl

theorem multiply_ok (cl : Paint) (ell V : ℕ) (spec X : Tape ℂ) (cap : ℕ)
    (hc : X.len ≤ cap) :
    (run (multiply cl) ((ell,V),spec,X)).OK (weighted V spec X) (55*(X.len+1)) cap := by
  let x : (Input cl).T := ((ell,V),spec,X)
  have hrow (i : ℕ) (hi : i < X.len) : (run (entry cl) (x,i)).OK (spec.look (i/V) 0 * X.look i 0) 40 cap := by
    have hq := Nat.div_le_self i V
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [entry,fst,snd,get,x,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,
      Bill.word]
    omega
  have ht := Bill.tab_ok (fun _ => 40) X.len cap (0:ℂ) hc hrow
  have hl : (run (.comp (snd (.atom .snd)) (.atom .len) : Prog false (Input cl) w) x).OK X.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word,hc]
  exact ((hl.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem mix_ok (cl : Paint) (ell V : ℕ) (spec X : Tape ℂ) :
    (run (mix cl) ((ell,V),spec,X)).OK (result ell V spec X)
      (300*(X.len+1)*(ell+1)) (X.len+V*2^ell+ell+4) := by
  let cap := X.len+V*2^ell+ell+4
  let F := iterLayers V X ell
  let M := weighted V spec F
  have hf : F.len = X.len := iterLayers_len ..
  have hm : M.len = X.len := hf
  have h1 := withPayload_ok _ _ _ _ _ _ _ _ (directPass_ok cl ell V spec X cap le_rfl)
  have h2 := withPayload_ok _ _ _ _ _ _ _ _ (multiply_ok cl ell V spec F cap (by dsimp [cap]; omega))
  have h3 := directPass_ok cl ell V spec M cap (by rw [hm])
  exact (seq_ok h1 (seq_ok h2 h3)).mono (by rw [hf,hm]; ring_nf; omega) le_rfl

/-- High-bit-first vector address: the leading coordinate selects one of
the two consecutive halves, and the tail indexes the selected half. -/
def pack : (n : ℕ) → Bits (Fin n) → ℕ
  | 0, _ => 0
  | n+1, u => (if u 0 = 0 then 0 else 2^n) + pack n (Fin.tail u)

@[simp] theorem pack_cons (n : ℕ) (a : Bit) (v : Bits (Fin n)) :
    pack (n+1) (Fin.cons a v) = (if a=0 then 0 else 2^n) + pack n v := by simp [pack]

theorem pack_lt (n : ℕ) (u : Bits (Fin n)) : pack n u < 2^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    have h := ih (Fin.tail u)
    rw [pack,pow_succ]
    split <;> omega

theorem exists_pack (n i : ℕ) (hi : i<2^n) : ∃ u : Bits (Fin n), pack n u=i := by
  induction n generalizing i with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    change 0=i
    simpa using (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).symm
  | succ n ih =>
    rw [pow_succ] at hi
    by_cases h : i<2^n
    · obtain ⟨u,hu⟩ := ih i h
      exact ⟨Fin.cons 0 u,by simp [hu]⟩
    · obtain ⟨u,hu⟩ := ih (i-2^n) (by omega)
      exact ⟨Fin.cons 1 u,by simp [hu]; omega⟩

/-- The character indexing is a bijection onto the contiguous physical row addresses. -/
def packEquiv (n : ℕ) : Bits (Fin n) ≃ Fin (2^n) :=
  Equiv.ofBijective (fun u => ⟨pack n u,pack_lt n u⟩) (by
    apply (Fintype.bijective_iff_surjective_and_card _).2
    refine ⟨?_,by simp [Bits,ZMod.card]⟩
    intro i
    obtain ⟨u,hu⟩ := exists_pack n i i.isLt
    exact ⟨u,Fin.ext hu⟩)

theorem low_stage (V n b a : ℕ) (X : Tape ℂ) (ha : a < V*2^n)
    (hcap : (2*b+2)*(V*2^n) ≤ X.len) :
    let s := V*2^n
    let Y := iterLayers V X n
    (iterLayers V X (n+1)).look (2*b*s+a) 0 =
      Y.look (2*b*s+a) 0 + Y.look ((2*b+1)*s+a) 0 := by
  intro s Y
  have hs : 0<s := by omega
  have hi : 2*b*s+a < Y.len := by
    rw [iterLayers_len]
    change (2*b+2)*s ≤ X.len at hcap
    rw [Nat.add_mul] at hcap
    omega
  rw [iterLayers,Tape.look_tab,if_pos hi]
  change (if ((2*b*s+a)/s)%2=0 then _ else _) = _
  have hq : (2*b*s+a)/s = 2*b := by rw [Nat.mul_comm _ s,Nat.mul_add_div hs,Nat.div_eq_of_lt ha,Nat.add_zero]
  have hz : ((2*b*s+a)/s)%2=0 := by simp [hq]
  rw [if_pos hz]
  rw [show 2*b*s+a+s = (2*b+1)*s+a by ring]

theorem high_stage (V n b a : ℕ) (X : Tape ℂ) (ha : a < V*2^n)
    (hcap : (2*b+2)*(V*2^n) ≤ X.len) :
    let s := V*2^n
    let Y := iterLayers V X n
    (iterLayers V X (n+1)).look ((2*b+1)*s+a) 0 =
      Y.look (2*b*s+a) 0 - Y.look ((2*b+1)*s+a) 0 := by
  intro s Y
  have hs : 0<s := by omega
  have hi : (2*b+1)*s+a < Y.len := by
    rw [iterLayers_len]
    change (2*b+2)*s ≤ X.len at hcap
    rw [Nat.add_mul] at hcap ⊢
    omega
  rw [iterLayers,Tape.look_tab,if_pos hi]
  change (if (((2*b+1)*s+a)/s)%2=0 then _ else _) = _
  have hq : ((2*b+1)*s+a)/s = 2*b+1 := by rw [Nat.mul_comm _ s,Nat.mul_add_div hs,Nat.div_eq_of_lt ha,Nat.add_zero]
  have hz : (((2*b+1)*s+a)/s)%2≠0 := by simp [hq]
  rw [if_neg hz]
  rw [show (2*b+1)*s+a-s = 2*b*s+a by rw [Nat.add_mul,one_mul]; omega]

theorem offset_lt (V j x h : ℕ) (hj : j < h) (hx : x < V) : j*V+x < V*h := by
  have hm := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  rw [Nat.mul_comm V]
  omega

/-- A completed strided block computes the finite-group Walsh character
sum independently at each physical column and for every aligned block. -/
theorem block_walsh (V n : ℕ) (X : Tape ℂ) (b x : ℕ) (hx : x<V)
    (hblock : (b+1)*(V*2^n) ≤ X.len) (t : Bits (Fin n)) :
    (iterLayers V X n).look (b*(V*2^n)+pack n t*V+x) 0 =
      walsh (fun u => X.look (b*(V*2^n)+pack n u*V+x) 0) t := by
  induction n generalizing b with
  | zero =>
    change _ = ∑ u : Bits (Fin 0), sign (dot t u) * _
    simp [pack,iterLayers,dot,sign]
  | succ n ih =>
    let s := V*2^n
    let z := Fin.tail t
    let a := pack n z*V+x
    have ha : a < s := offset_lt V _ _ _ (pack_lt n z) hx
    have h0 : (2*b+2)*s ≤ X.len := by
      convert hblock using 1
      dsimp [s]
      rw [pow_succ]
      ring
    have hlo : (2*b+1)*s ≤ X.len := (Nat.mul_le_mul_right s (by omega : 2*b+1 ≤ 2*b+2)).trans h0
    let F (u : Bits (Fin (n+1))) := X.look (b*(V*2^(n+1))+pack (n+1) u*V + x) 0
    have hF0 : (fun y => F (Fin.cons 0 y)) = (fun u => X.look ((2*b)*s+pack n u*V+x) 0) := by
      funext u
      simp only [F,pack_cons,ite_true,zero_add]
      congr 1
      dsimp [s]
      rw [pow_succ]
      ring
    have hF1 : (fun y => F (Fin.cons 1 y)) = (fun u => X.look ((2*b+1)*s+pack n u*V+x) 0) := by
      funext u
      simp only [F,pack_cons,if_neg (by decide : (1:Bit) ≠ 0)]
      congr 1
      dsimp [s]
      rw [pow_succ]
      ring
    have w0 := ih (b:=2*b) hlo z
    have w1 := ih (b:=2*b+1) (show (2*b+1+1)*s ≤ X.len by simpa [Nat.add_assoc] using h0) z
    change (iterLayers V X (n+1)).look _ 0 = walsh F t
    have et : t = Fin.cons (t 0) z := (Fin.cons_self_tail t).symm
    conv_rhs => rw [et,walsh_butterfly,hF0,hF1]
    rw [←w0,←w1]
    have bitCases : ∀ a : Bit, a=0 ∨ a=1 := by decide
    rcases bitCases (t 0) with ht | ht
    · have e : b*(V*2^(n+1))+pack (n+1) t*V+x = (2*b)*s+a := by
        simp only [pack,ht,ite_true,zero_add,pow_succ,a,s,z]
        ring
      rw [e,low_stage V n b a X ha h0]
      simp only [ht,sign,ite_true,one_mul]
      dsimp [s,a]
      rw [Nat.add_assoc,Nat.add_assoc]
    · have e : b*(V*2^(n+1))+pack (n+1) t*V+x = (2*b+1)*s+a := by
        simp only [pack,ht,if_neg (by decide : (1:Bit) ≠ 0),pow_succ,a,s,z]
        ring
      rw [e,high_stage V n b a X ha h0]
      simp only [ht,sign,if_neg (by decide : (1:Bit) ≠ 0),neg_one_mul,←sub_eq_add_neg]
      dsimp [s,a]
      rw [Nat.add_assoc,Nat.add_assoc]

/-- Full-bank specialization of the butterfly theorem. -/
theorem flat_walsh (ell V : ℕ) (X : Tape ℂ) (hX : X.len = 2^ell * V)
    (x : ℕ) (hx : x<V) (t : Bits (Fin ell)) :
    (iterLayers V X ell).look (pack ell t*V+x) 0 =
      walsh (fun u => X.look (pack ell u*V+x) 0) t := by
  simpa using block_walsh V ell X 0 x hx (by rw [hX]; simp [mul_comm]) t

/-- The actual RAM output equals convolution on the kernel bits at each
independent physical address, for the supplied normalized tap spectrum. -/
theorem mix_convolution (cl : Paint) (ell V : ℕ) (spec X : Tape ℂ) (hX : X.len = 2^ell*V)
    (mask : Bits (Fin ell) → ℂ) (hspec : ∀ u, spec.look (pack ell u) 0 =
      walsh mask u / Fintype.card (Bits (Fin ell))) (x : ℕ) (hx : x<V) (t : Bits (Fin ell)) :
    (run (mix cl) ((ell,V),spec,X)).val.look (pack ell t*V+x) 0 =
      convolution mask (fun u => X.look (pack ell u*V+x) 0) t := by
  rw [(mix_ok cl ell V spec X).result,result]
  let F := iterLayers V X ell
  let M := weighted V spec F
  have hF : F.len = 2^ell*V := (iterLayers_len ..).trans hX
  have hM : M.len = 2^ell*V := hF
  rw [flat_walsh ell V M hM x hx]
  have he (u : Bits (Fin ell)) : M.look (pack ell u*V+x) 0 = (walsh mask u / Fintype.card (Bits (Fin ell))) *
      walsh (fun v => X.look (pack ell v*V+x) 0) u := by
    have hi : pack ell u*V+x < F.len := by rw [hF,Nat.mul_comm (2^ell) V]; exact offset_lt V _ _ _ (pack_lt ell u) hx
    have hv : 0 < V := by omega
    have hd : (pack ell u*V+x)/V = pack ell u := by rw [Nat.mul_comm _ V,Nat.mul_add_div hv,Nat.div_eq_of_lt hx,Nat.add_zero]
    change (Tape.tab F.len _).look _ 0 = _
    rw [Tape.look_tab,if_pos hi,hd,hspec]
    exact congrArg _ (flat_walsh ell V X hX x hx u)
  simp_rw [he]
  exact xor_mix ..

end
end AdaptiveDFT.FlatLabelConvolutionRAM


