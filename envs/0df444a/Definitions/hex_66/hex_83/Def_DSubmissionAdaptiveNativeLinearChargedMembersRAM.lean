-- Prove2me | Definitions.hex_66.hex_83.Def_DSubmissionAdaptiveNativeLinearChargedMembersRAM
-- name    : DSubmissionAdaptiveNativeLinearChargedMembersRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:48:11.58794+00:00
-- url     : https://prove2.me/theorems/66839957-bdfa-5be1-b9f1-55d8c6675cd5
-- title:
--   D module Submission.AdaptiveNative.LinearChargedMembersRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ae.hex_91.Def_DSubmissionAdaptiveNativeLinearFreeDescriptorsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Members of a charged equality rectangle

The mask uses bit `h` for Python coordinate `h`. The two packed words use
the most significant letter first, as do the ambient label addresses. -/

namespace AdaptiveDFT.LinearChargedMembersRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
noncomputable section

def selected (mask h : ℕ) := mask/2^h%2

def weave (q mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, g, u => if selected mask n=0 then q*weave q mask n g (u/q)+u%q
    else q*weave q mask n (g/q) u+g%q

def project (q mask : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x => let d := project q mask n (x/q)
              if selected mask n=0 then (d.1,q*d.2+x%q) else (q*d.1+x%q,d.2)

def fixedCount (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if selected mask n=0 then fixedCount mask n else fixedCount mask n+1

theorem fixedCount_le (mask n : ℕ) : fixedCount mask n≤n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fixedCount]; split <;> omega

theorem digit_lt {q x d N : ℕ} (hx : x<N) (hd : d<q) : q*x+d<q*N := by
  have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hx)
  rw [Nat.mul_succ] at h
  omega

theorem weave_lt (q mask n g u : ℕ) (hq : 0<q) : weave q mask n g u < q^n := by
  induction n generalizing g u with
  | zero => simp [weave]
  | succ n ih =>
    rw [weave,pow_succ']
    split <;> exact digit_lt (ih ..) (Nat.mod_lt _ hq)

theorem project_weave (q mask n g u : ℕ) (hq : 0<q)
    (hg : g<q^(fixedCount mask n)) (hu : u<q^(n-fixedCount mask n)) :
    project q mask n (weave q mask n g u)=(g,u) := by
  induction n generalizing g u with
  | zero =>
    simp [fixedCount] at hg hu
    simp [project,hg,hu]
  | succ n ih =>
    have hc := fixedCount_le mask n
    by_cases h : selected mask n=0
    · simp only [fixedCount,h,ite_true] at hg hu
      rw [show n+1-fixedCount mask n=(n-fixedCount mask n)+1 by omega,pow_succ] at hu
      have hh := ih g (u/q) hg ((Nat.div_lt_iff_lt_mul hq).2 hu)
      simp [weave,project,h,Nat.mul_add_div hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),hh,Nat.div_add_mod]
    · simp only [fixedCount,h,ite_false,Nat.add_sub_add_right] at hg hu
      rw [pow_succ] at hg
      have hh := ih (g/q) u ((Nat.div_lt_iff_lt_mul hq).2 hg) hu
      simp [weave,project,h,Nat.mul_add_div hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),hh,Nat.div_add_mod]

theorem weave_project (q mask n x : ℕ) (hq : 0<q) (hx : x<q^n) :
    weave q mask n (project q mask n x).1 (project q mask n x).2=x := by
  induction n generalizing x with
  | zero => have : x=0 := by simpa using hx
            simp [weave,this]
  | succ n ih =>
    rw [pow_succ] at hx
    have hh := ih (x/q) ((Nat.div_lt_iff_lt_mul hq).2 hx)
    by_cases h : selected mask n=0 <;>
      simp [weave,project,h,Nat.mul_add_div hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),hh,Nat.div_add_mod]

abbrev Input := p (p w w) (p w (p w w))
def fst {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .fst)
def snd {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .snd)
def op {s : Ty} (o : NOp) (a b : Prog false s w) := Code.comp (.fork a b) (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)

def radix : Prog false Input w := fst (.atom .fst)
def stride : Prog false Input w := op .div (fst (.atom .snd)) (lit 2)
def bit : Prog false Input w := op .mod (op .div (snd (.atom .fst)) stride) (lit 2)
def fixedWord : Prog false Input w := fst (snd (.atom .snd))
def freeWord : Prog false Input w := snd (snd (.atom .snd))
def arg : Prog false Input Input :=
  .fork (.atom .fst) (.fork stride (.ifz bit
    (.fork fixedWord (op .div freeWord radix)) (.fork (op .div fixedWord radix) freeWord)))
def digit : Prog false Input w := op .mod (.ifz bit freeWord fixedWord) radix
def rebuild : Prog false (p Input w) w :=
  op .add (op .mul ((.atom .fst : Prog false (p Input w) Input).comp radix) (.atom .snd))
    ((.atom .fst : Prog false (p Input w) Input).comp digit)
def base : Prog false Input w := lit 0
def body : Code false (some (Input,w)) Input w :=
  .comp (.fork (.atom .id) (.comp (.importClosed arg) .call)) (.importClosed rebuild)

/-- A label address generated from the fixed letters and one free-word rank. -/
def member : Prog false (p w Input) w := .descend base body

set_option maxHeartbeats 4000000 in
theorem descend_ok (q mask n g u cap : ℕ) (hq : 0<q)
    (hc : 2≤cap) (hm : mask≤cap) (hN : n≤cap) (hS : 2^n≤cap) (hQ : q^n≤cap)
    (hg : g≤cap) (hu : u≤cap) :
    (depthRun (base.run ()) body.run n ((q,mask),2^n,g,u)).OK (weave q mask n g u) (175*n+4) cap := by
  induction n generalizing g u with
  | zero =>
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [depthRun,base,lit,Code.run,Atom.run,Bill.word,Bill.pay]
  | succ n ih =>
    have hp : 2^(n+1)/2=2^n := by simp [pow_succ]
    have hs : 2^n≤cap := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans hS
    have hq' : q^n≤cap := (Nat.pow_le_pow_right hq (Nat.le_succ n)).trans hQ
    have hmodG := Nat.mod_lt g hq
    have hmodU := Nat.mod_lt u hq
    have hmG := Nat.mod_le g q
    have hmU := Nat.mod_le u q
    have hm' := Nat.div_le_self mask (2^n)
    have hbit := Nat.mod_lt (mask/2^n) (by decide : 0<2)
    have hbit' : selected mask n<2 := hbit
    let g' := if selected mask n=0 then g else g/q
    let u' := if selected mask n=0 then u/q else u
    have hchild := ih g' u' (by omega) hs hq'
      (by dsimp [g']; split <;> first | assumption | exact (Nat.div_le_self ..).trans hg)
      (by dsimp [u']; split <;> first | assumption | exact (Nat.div_le_self ..).trans hu)
    let x : Input.T := ((q,mask),2^(n+1),g,u)
    let y : Input.T := ((q,mask),2^n,g',u')
    have ha : (run arg x).OK y 70 cap := by
      by_cases h : selected mask n=0 <;>
        refine ⟨?_,?_,?_,?_⟩ <;>
        simp [arg,bit,stride,radix,fixedWord,freeWord,op,fst,snd,lit,x,y,g',u',Code.run,Atom.run,
          NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,hp,show mask/2^n%2=selected mask n from rfl,h] <;>
        have hgd := Nat.div_le_self g q <;> have hud := Nat.div_le_self u q <;> omega
    have hw := weave_lt q mask (n+1) g u hq
    have hl : q*weave q mask n g' u'≤weave q mask (n+1) g u := by
      rw [weave]; split <;> simp_all [g',u']
    let d := if selected mask n=0 then u%q else g%q
    have heq : q*weave q mask n g' u'+d=weave q mask (n+1) g u := by
      rw [weave]; split <;> simp_all [d,g',u']
    have hb : (run rebuild (x,weave q mask n g' u')).OK (weave q mask (n+1) g u) 80 cap := by
      rw [←heq]
      by_cases h : selected mask n=0 <;>
        refine ⟨?_,?_,?_,?_⟩ <;>
        simp [rebuild,digit,bit,stride,radix,fixedWord,freeWord,op,fst,snd,lit,x,Code.run,Atom.run,
          NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,hp,show mask/2^n%2=selected mask n from rfl,h,d] <;> simp [d,h] at heq <;> omega
    let recFn := depthRun (base.run ()) body.run n
    have hh := (ha.pay (t:=1) (Nat.zero_le cap)).pass (f:=fun z => (recFn z).pay 1 0)
      (hchild.pay (t:=1) (Nat.zero_le cap))
    have hpair := (Bill.one_ok x cap).pass (f:=fun a =>
      ((Code.comp (.importClosed arg) (.call (s:=Input) (t:=w))).run recFn x).pass (fun b => Bill.one (a,b)))
      ((hh.pay (t:=1) (Nat.zero_le cap)).pass (Bill.one_ok (x,weave q mask n g' u') cap))
    have h := (hpair.pass (f:=fun z => (run rebuild z).pay 1 0) (hb.pay (t:=1) (Nat.zero_le cap))).pay (t:=1) (Nat.zero_le cap)
    exact (h.pay (t:=1) hN).mono (by omega) le_rfl

theorem member_ok (q mask n g u cap : ℕ) (hq : 0<q) (hc : 2≤cap) (hm : mask≤cap)
    (hN : n≤cap) (hS : 2^n≤cap) (hQ : q^n≤cap) (hg : g≤cap) (hu : u≤cap) :
    (run member (n,(q,mask),2^n,g,u)).OK (weave q mask n g u) (175*n+5) cap :=
  ((descend_ok q mask n g u cap hq hc hm hN hS hQ hg hu).pay (t:=1) hN).mono (by omega) le_rfl

end
end AdaptiveDFT.LinearChargedMembersRAM


