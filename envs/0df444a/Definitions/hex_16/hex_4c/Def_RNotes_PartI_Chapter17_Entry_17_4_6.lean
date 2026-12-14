-- Prove2me | Definitions.hex_16.hex_4c.Def_RNotes_PartI_Chapter17_Entry_17_4_6
-- name    : RNotes_PartI_Chapter17_Entry_17_4_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:01:05.594047+00:00
-- url     : https://prove2.me/theorems/164c68db-53e8-59f3-a4ab-93bc6a5a8cda
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_6
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 355 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_6 of the rnote repository at 61546221.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 17.4.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.6.
The statement is the proposition `RNotes.PartI.Chapter17.e17406` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_6

open RNotes RNotes.PartI.Chapter17

open scoped BigOperators Topology MatrixGroups ModularForm
open Filter UpperHalfPlane
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
  (eulerDisk643 hasSum_qPochInfPS_complex643 hasSum_coeff_mul643)
open RNotesQseries.PartIV.Ch19
  (qPochInfPS coeff_qPochInfPS_int_eq_pentagonalSign
    map_qPochInfPS constantCoeff_qPochInfPS)
open RNotesQseries.PartI.Ch04Franklin (pentagonalSign)

private def numerator {F : Type*} [CommRing F] (t a b s k : F) : F :=
  let p := t-a-b
  let w := (s-a-b)*t+a*b
  (p^2-w)^2-w*k*(p-k)

private lemma numerator_scale {F : Type*} [CommRing F] (u t a b s k : F) :
    numerator (u*t) (u*a) (u*b) (u*s) (u*k) =
      u^4*numerator t a b s k := by
  unfold numerator
  ring

private def normalizedN {F : Type*} [CommRing F] (q x y z w : F) : F :=
  numerator (y^7*w^2) (2*q^15*x*z^2*y^4*w^2)
    (x^2*z*y^4*w^2) (x^2*z^7+4*q^60*x^2*z*y^2*w^4)
    (2*q^5*x*z*y^5*w^2)

private def denominatorN {F : Type*} [CommRing F] (x y z w : F) : F :=
  x^4*y^18*z^4*w^8

private noncomputable def eps (F : Type*) [CommRing F] (d : ℕ) : PowerSeries F :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS F) else 1

private noncomputable def pairPS (F : Type*) [CommRing F] (d : ℕ) : PowerSeries F :=
  eps F d * eps F (119*d)

private noncomputable def Nps (F : Type*) [CommRing F] : PowerSeries F :=
  normalizedN PowerSeries.X (pairPS F 1) (pairPS F 2) (pairPS F 4) (pairPS F 8)

private noncomputable def Dps (F : Type*) [CommRing F] : PowerSeries F :=
  denominatorN (pairPS F 1) (pairPS F 2) (pairPS F 4) (pairPS F 8)

-- Executable bounded convolution, using shifts and zipWith rather than
-- repeatedly indexing both lists inside the coefficient calculation.
private def atv (a : List ℤ) (n : ℕ) : ℤ := (a[n]?).getD 0
private def mkv (f : ℕ → ℤ) : List ℤ := (List.range 289).map f
private def vecE (d : ℕ) : List ℤ :=
  mkv fun n => if d ∣ n then pentagonalSign (n/d) else 0
private def vecX (m : ℕ) : List ℤ := mkv fun n => if n=m then 1 else 0
private def vecC (c : ℤ) : List ℤ := mkv fun n => if n=0 then c else 0
private def vecAdd (a b : List ℤ) : List ℤ := List.zipWith (·+·) a b
private def vecSub (a b : List ℤ) : List ℤ := List.zipWith (·-·) a b
private def vecMul : List ℤ → List ℤ → List ℤ
  | [], b => b.map (fun _ => 0)
  | x::xs, b => List.zipWith (fun u v => x*u+v) b (0::vecMul xs b)

private lemma atv_cons_zero (a : ℤ) (as : List ℤ) : atv (a::as) 0=a := rfl
private lemma atv_cons_succ (a : ℤ) (as : List ℤ) (n : ℕ) :
    atv (a::as) (n+1)=atv as n := rfl

private lemma get_atv (a : List ℤ) (n : ℕ) (hn : n<a.length) :
    a[n]? = some (atv a n) := by
  simp [atv,List.getElem?_eq_getElem hn]

private lemma get_mkv (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 288) :
    (mkv f)[n]? = some (f n) := by
  have h : n < 289 := by omega
  simp [mkv,List.getElem?_map,List.getElem?_range h]

private lemma conv_get (a b : List ℤ) (n : ℕ) (hn : n<b.length) :
    (vecMul a b)[n]? =
      some (∑ j ∈ Finset.range (n+1), atv a j*atv b (n-j)) := by
  induction a generalizing n with
  | nil =>
      rw [vecMul,List.getElem?_map,get_atv b n hn]
      simp [atv]
  | cons x xs ih =>
      cases n with
      | zero =>
          rw [vecMul,List.getElem?_zipWith,get_atv b 0 hn,List.getElem?_cons_zero]
          simp [atv_cons_zero]
      | succ n =>
          rw [vecMul,List.getElem?_zipWith,get_atv b (n+1) hn,
            List.getElem?_cons_succ,ih n (by omega)]
          congr 1
          symm
          rw [Finset.sum_range_succ']
          simp only [atv_cons_zero,atv_cons_succ,Nat.add_sub_add_right,Nat.sub_zero]
          <;> ring

private def Represents (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ 288, a[n]? = some (p.coeff n)

private lemma rep_eps (d : ℕ) (hd : d ≠ 0) : Represents (vecE d) (eps ℤ d) := by
  intro n hn
  rw [vecE,get_mkv _ _ hn]
  simp only [eps,dif_pos hd,PowerSeries.coeff_expand,
    coeff_qPochInfPS_int_eq_pentagonalSign]

private lemma rep_Xpow (m : ℕ) : Represents (vecX m) (PowerSeries.X^m) := by
  intro n hn
  rw [vecX,get_mkv _ _ hn,PowerSeries.coeff_X_pow]

private lemma rep_C (c : ℤ) : Represents (vecC c) (PowerSeries.C c) := by
  intro n hn
  rw [vecC,get_mkv _ _ hn,PowerSeries.coeff_C]

private lemma rep_add {a b : List ℤ} {p r : PowerSeries ℤ}
    (ha : Represents a p) (hb : Represents b r) : Represents (vecAdd a b) (p+r) := by
  intro n hn
  rw [vecAdd,List.getElem?_zipWith,ha n hn,hb n hn,map_add]

private lemma rep_sub {a b : List ℤ} {p r : PowerSeries ℤ}
    (ha : Represents a p) (hb : Represents b r) : Represents (vecSub a b) (p-r) := by
  intro n hn
  rw [vecSub,List.getElem?_zipWith,ha n hn,hb n hn,map_sub]

private lemma rep_mul {a b : List ℤ} {p r : PowerSeries ℤ}
    (ha : Represents a p) (hb : Represents b r) : Represents (vecMul a b) (p*r) := by
  intro n hn
  have hlen : n<b.length := (List.getElem?_eq_some_iff.mp (hb n hn)).choose
  rw [conv_get a b n hlen]
  congr 1
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  simp [atv,ha j (hj'.trans hn),hb (n-j) ((Nat.sub_le n j).trans hn)]

private def v_e1 : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private noncomputable def p_e1 : PowerSeries ℤ := eps ℤ 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e1 : vecE 1 = v_e1 := by
  decide +kernel
private theorem rep_e1 : Represents v_e1 p_e1 := by
  rw [← check_e1]
  exact rep_eps 1 (by decide)

private def v_e2 : List ℤ := [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e2 : PowerSeries ℤ := eps ℤ 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e2 : vecE 2 = v_e2 := by
  decide +kernel
private theorem rep_e2 : Represents v_e2 p_e2 := by
  rw [← check_e2]
  exact rep_eps 2 (by decide)

private def v_e4 : List ℤ := [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e4 : PowerSeries ℤ := eps ℤ 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e4 : vecE 4 = v_e4 := by
  decide +kernel
private theorem rep_e4 : Represents v_e4 p_e4 := by
  rw [← check_e4]
  exact rep_eps 4 (by decide)

private def v_e8 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e8 : PowerSeries ℤ := eps ℤ 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e8 : vecE 8 = v_e8 := by
  decide +kernel
private theorem rep_e8 : Represents v_e8 p_e8 := by
  rw [← check_e8]
  exact rep_eps 8 (by decide)

private def v_e119 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e119 : PowerSeries ℤ := eps ℤ 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e119 : vecE 119 = v_e119 := by
  decide +kernel
private theorem rep_e119 : Represents v_e119 p_e119 := by
  rw [← check_e119]
  exact rep_eps 119 (by decide)

private def v_e238 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e238 : PowerSeries ℤ := eps ℤ 238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e238 : vecE 238 = v_e238 := by
  decide +kernel
private theorem rep_e238 : Represents v_e238 p_e238 := by
  rw [← check_e238]
  exact rep_eps 238 (by decide)

private def v_e476 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e476 : PowerSeries ℤ := eps ℤ 476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e476 : vecE 476 = v_e476 := by
  decide +kernel
private theorem rep_e476 : Represents v_e476 p_e476 := by
  rw [← check_e476]
  exact rep_eps 476 (by decide)

private def v_e952 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_e952 : PowerSeries ℤ := eps ℤ 952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_e952 : vecE 952 = v_e952 := by
  decide +kernel
private theorem rep_e952 : Represents v_e952 p_e952 := by
  rw [← check_e952]
  exact rep_eps 952 (by decide)

private def v_j1 : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 1, 0, 0, -1, 0, -2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private noncomputable def p_j1 : PowerSeries ℤ := p_e1 * p_e119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j1 : vecMul v_e1 v_e119 = v_j1 := by
  decide +kernel
private theorem rep_j1 : Represents v_j1 p_j1 := by
  rw [← check_j1]
  exact rep_mul rep_e1 rep_e119

private def v_j2 : List ℤ := [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
private noncomputable def p_j2 : PowerSeries ℤ := p_e2 * p_e238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2 : vecMul v_e2 v_e238 = v_j2 := by
  decide +kernel
private theorem rep_j2 : Represents v_j2 p_j2 := by
  rw [← check_j2]
  exact rep_mul rep_e2 rep_e238

private def v_j4 : List ℤ := [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_j4 : PowerSeries ℤ := p_e4 * p_e476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j4 : vecMul v_e4 v_e476 = v_j4 := by
  decide +kernel
private theorem rep_j4 : Represents v_j4 p_j4 := by
  rw [← check_j4]
  exact rep_mul rep_e4 rep_e476

private def v_j8 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_j8 : PowerSeries ℤ := p_e8 * p_e952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j8 : vecMul v_e8 v_e952 = v_j8 := by
  decide +kernel
private theorem rep_j8 : Represents v_j8 p_j8 := by
  rw [← check_j8]
  exact rep_mul rep_e8 rep_e952

private def v_x5 : List ℤ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_x5 : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_x5 : vecX 5 = v_x5 := by
  decide +kernel
private theorem rep_x5 : Represents v_x5 p_x5 := by
  rw [← check_x5]
  exact rep_Xpow 5

private def v_x15 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_x15 : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ 15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_x15 : vecX 15 = v_x15 := by
  decide +kernel
private theorem rep_x15 : Represents v_x15 p_x15 := by
  rw [← check_x15]
  exact rep_Xpow 15

private def v_x60 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_x60 : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_x60 : vecX 60 = v_x60 := by
  decide +kernel
private theorem rep_x60 : Represents v_x60 p_x60 := by
  rw [← check_x60]
  exact rep_Xpow 60

private def v_c2 : List ℤ := [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_c2 : PowerSeries ℤ := PowerSeries.C 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_c2 : vecC 2 = v_c2 := by
  decide +kernel
private theorem rep_c2 : Represents v_c2 p_c2 := by
  rw [← check_c2]
  exact rep_C 2

private def v_c4 : List ℤ := [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_c4 : PowerSeries ℤ := PowerSeries.C 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_c4 : vecC 4 = v_c4 := by
  decide +kernel
private theorem rep_c4 : Represents v_c4 p_c4 := by
  rw [← check_c4]
  exact rep_C 4

private def v_j2p2 : List ℤ := [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 2, 0, 2, 0, -2, 0, 2, 0, 1, 0, 2, 0, 0, 0, 2, 0, -2, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, -2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 2, 0, 0, 0, -4, 0, 0, 0, 0, 0, -2,
    0, -1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -1, 0, -2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, -2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, -4, 0, -2, 0, -6, 0, 4, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, -2, 0, -4, 0, -8, 0, 2, 0, -6, 0, 0, 0, 0, 0, 6, 0, 2, 0, -1, 0, 2, 0, 4, 0, 2, 0, 0]
private noncomputable def p_j2p2 : PowerSeries ℤ := p_j2 * p_j2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2p2 : vecMul v_j2 v_j2 = v_j2p2 := by
  decide +kernel
private theorem rep_j2p2 : Represents v_j2p2 p_j2p2 := by
  rw [← check_j2p2]
  exact rep_mul rep_j2 rep_j2

private def v_j2p3 : List ℤ := [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -23, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -22, 0, 0, 0, -15, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, -39, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_j2p3 : PowerSeries ℤ := p_j2 * p_j2p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2p3 : vecMul v_j2 v_j2p2 = v_j2p3 := by
  decide +kernel
private theorem rep_j2p3 : Represents v_j2p3 p_j2p3 := by
  rw [← check_j2p3]
  exact rep_mul rep_j2 rep_j2p2

private def v_j2p4 : List ℤ := [1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9, 0, 0, 0, 14, 0, -16, 0, -10, 0, -4, 0, 0, 0, -8, 0, 14, 0, 20, 0, 2, 0, 0, 0, -11, 0, 20, 0, -32, 0, -16, 0, 0, 0, -4, 0, 14, 0, 8, 0, -9, 0, 20, 0, 26, 0, 0, 0, 2, 0, -28, 0, 0, 0, -16, 0, 16, 0, -28, 0, -22, 0, 0, 0, 14, 0, 16, 0, 0, 0, 40, 0, 0, 0, -28, 0, 26, 0, 32, 0, -17, 0, 0, 0, -32, 0, -16, 0, -22, 0, 0, 0, -10, 0, 32, 0, -34, 0, -8, 0, 14, 0, 0, 0, 45, 0, -4, 0, 38, 0,
    8, 0, 0, 0, 0, 0, -34, 0, -8, 0, 38, 0, 0, 0, -22, 0, -56, 0, 2, 0, -28, 0, 0, 0, 0, 0, -10, 0, 20, 0, 64, 0, -40, 0, -20, 0, 44, 0, 0, 0, 32, 0, 0, 0, 40, 0, 0, 0, 8, 0, -23, 0, 0, 0, -46, 0, -40, 0, 16, 0, 16, 0, 0, 0, -16, 0, -46, 0, 0, 0, -32, 0, 0, 0, 26, 0, 20, 0, -10, 0, 32, 0, 25, 0, 44, 0, 18, 0, -40, 0, 0, 0, 0, 0, 38, 0, 0, 0, 50, 0, -56, 0, 0, 0, 8, 0, 0, 0, -80, 0, -22, 0, -4, 0, -64, 0, 36, 0, 18, 0, 4, 0, 16, 0, -12, 0, -6, 0, -44, 0, 2, 0, -36, 0,
    64, 0, 96, 0, 44, 0, 0, 0, 32, 0, 0, 0, -16, 0, -60, 0, -46, 0, 44, 0, -109, 0, 172, 0, 6, 0, 56, 0, 16]
private noncomputable def p_j2p4 : PowerSeries ℤ := p_j2p2 * p_j2p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2p4 : vecMul v_j2p2 v_j2p2 = v_j2p4 := by
  decide +kernel
private theorem rep_j2p4 : Represents v_j2p4 p_j2p4 := by
  rw [← check_j2p4]
  exact rep_mul rep_j2p2 rep_j2p2

private def v_j2p7 : List ℤ := [1, 0, -7, 0, 14, 0, 7, 0, -49, 0, 21, 0, 35, 0, 41, 0, -49, 0, -133, 0, 98, 0, -21, 0, 126, 0, 112, 0, -176, 0, -105, 0, -126, 0, 140, 0, -35, 0, 147, 0, 259, 0, 98, 0, -420, 0, -224, 0, 238, 0, -455, 0, 273, 0, -14, 0, 322, 0, 406, 0, -35, 0, -7, 0, -637, 0, -196, 0, 245, 0, -181, 0, -574, 0, 462, 0, 147, 0, 924, 0, 217, 0, -329, 0, -140, 0, -7, 0, -371, 0, -777, 0, 588, 0, -560, 0, -196, 0, -489, 0, 1246, 0, 791, 0, 238, 0, 539, 0,
    -511, 0, -819, 0, 112, 0, 924, 0, -1295, 0, -875, 0, 133, 0, -665, 0, -28, 0, 889, 0, -105, 0, 2093, 0, -770, 0, 1120, 0, 336, 0, -1351, 0, 14, 0, -630, 0, 1400, 0, -483, 0, -1813, 0, -1820, 0, 749, 0, -560, 0, 1071, 0, 1008, 0, 602, 0, 777, 0, 637, 0, -651, 0, 125, 0, 1162, 0, 126, 0, -1274, 0, -378, 0, 7, 0, -980, 0, 154, 0, -2800, 0, -1421, 0, 1078, 0, 1841, 0, 315, 0, 980, 0, 756, 0, 2653, 0, -3374, 0, 476, 0, 1190, 0, 644, 0, 2429, 0, -1317, 0, -1631, 0,
    -2009, 0, 574, 0, -2898, 0, 679, 0, -931, 0, -1778, 0, 413, 0, 2912, 0, 637, 0, -21, 0, 280, 0, 1470, 0, 1547, 0, -1386, 0, 168, 0, 1771, 0, -1099, 0, 2989, 0, 455, 0, -1505, 0, -3241, 0, -2730, 0, -448, 0, -2471, 0, 0, 0, 77, 0, 3920, 0, -3605, 0, 3206, 0, 2107, 0, -1085, 0, -2646, 0, 350, 0, 1078, 0, 4865, 0, 2828, 0, -1008, 0, 1106]
private noncomputable def p_j2p7 : PowerSeries ℤ := p_j2p3 * p_j2p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2p7 : vecMul v_j2p3 v_j2p4 = v_j2p7 := by
  decide +kernel
private theorem rep_j2p7 : Represents v_j2p7 p_j2p7 := by
  rw [← check_j2p7]
  exact rep_mul rep_j2p3 rep_j2p4

private def v_j8p2 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2]
private noncomputable def p_j8p2 : PowerSeries ℤ := p_j8 * p_j8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j8p2 : vecMul v_j8 v_j8 = v_j8p2 := by
  decide +kernel
private theorem rep_j8p2 : Represents v_j8p2 p_j8p2 := by
  rw [← check_j8p2]
  exact rep_mul rep_j8 rep_j8

private def v_tt : List ℤ := [1, 0, -7, 0, 14, 0, 7, 0, -51, 0, 35, 0, 7, 0, 27, 0, 48, 0, -168, 0, 14, 0, -110, 0, 275, 0, 343, 0, -379, 0, -90, 0, -426, 0, 84, 0, 303, 0, 467, 0, 240, 0, -553, 0, 85, 0, -400, 0, -51, 0, -644, 0, 936, 0, 124, 0, -539, 0, 1302, 0, -281, 0, 310, 0, -779, 0, 287, 0, -1409, 0, -636, 0, 705, 0, -336, 0, 2, 0, 1449, 0, 3851, 0, -567, 0, -1498, 0, -2477, 0, -1428, 0, -1610, 0, 2753, 0, -1126, 0, -1337, 0, 3207, 0, 653, 0, 3494, 0, -1195,
    0, 516, 0, -2402, 0, -1216, 0, -1782, 0, 643, 0, -308, 0, 1781, 0, -618, 0, -6382, 0, 4956, 0, 2503, 0, -306, 0, 1086, 0, 2014, 0, -1715, 0, 4095, 0, -1111, 0, -1746, 0, -5016, 0, 1946, 0, 1440, 0, -6102, 0, -5851, 0, -1227, 0, 8064, 0, -226, 0, 9135, 0, 348, 0, 299, 0, -287, 0, 2662, 0, 307, 0, 4646, 0, -9464, 0, -6135, 0, -1727, 0, -16344, 0, 6687, 0, 5771, 0, 2288, 0, 1596, 0, 3733, 0, 2294, 0, 5513, 0, 462, 0, 8316, 0, -6905, 0, -6392, 0, 870, 0, 2275, 0,
    -8637, 0, -1904, 0, 947, 0, -719, 0, 4788, 0, -6800, 0, 329, 0, -888, 0, 6814, 0, -16368, 0, 3993, 0, 5110, 0, 10503, 0, 10644, 0, 2427, 0, -8598, 0, 7429, 0, -2517, 0, -1072, 0, -7590, 0, -11181, 0, 27126, 0, -9853, 0, -12248, 0, -18833, 0, -392, 0, -196, 0, -2690, 0, 2160, 0, -488, 0, 2492, 0, 22686, 0, 11326, 0, 17825, 0, 3117, 0, 1244, 0, -16289, 0, -19759, 0, 9975, 0, 7784, 0, -10755, 0, 3742]
private noncomputable def p_tt : PowerSeries ℤ := p_j2p7 * p_j8p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_tt : vecMul v_j2p7 v_j8p2 = v_tt := by
  decide +kernel
private theorem rep_tt : Represents v_tt p_tt := by
  rw [← check_tt]
  exact rep_mul rep_j2p7 rep_j8p2

private def v_j4p2 : List ℤ := [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, -2, 0,
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0]
private noncomputable def p_j4p2 : PowerSeries ℤ := p_j4 * p_j4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j4p2 : vecMul v_j4 v_j4 = v_j4p2 := by
  decide +kernel
private theorem rep_j4p2 : Represents v_j4p2 p_j4p2 := by
  rw [← check_j4p2]
  exact rep_mul rep_j4 rep_j4

private def v_aas1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_aas1 : PowerSeries ℤ := p_c2 * p_x15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_aas1 : vecMul v_c2 v_x15 = v_aas1 := by
  decide +kernel
private theorem rep_aas1 : Represents v_aas1 p_aas1 := by
  rw [← check_aas1]
  exact rep_mul rep_c2 rep_x15

private def v_aas2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 0, 0, 2, 0, 2, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 2, 2, 0, 0, -2, 0, -4,
    0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 2, 2, 0, 0, -2, 0, 0, 0, -2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private noncomputable def p_aas2 : PowerSeries ℤ := p_aas1 * p_j1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_aas2 : vecMul v_aas1 v_j1 = v_aas2 := by
  decide +kernel
private theorem rep_aas2 : Represents v_aas2 p_aas2 := by
  rw [← check_aas2]
  exact rep_mul rep_aas1 rep_j1

private def v_aas3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 0, -4, 6, 4, 2, -2, -2, 2, -4, 2, -6, -4, -4, 6, 2, -2, 8, 6, -2, -2, 4, -8, 8, 2, 0, -2, -4, -6, -6, -8, 4, 6, -6, 0, 0, 10, 4, 0, -6, 4, -2, 8, 2, 0, 2, 6, 0, -4, 4, -2, -4, -8, -10, 4, 0, -14, 6, -8, 6, 2, 10, 4, -10, -2, -2, -6, 8, -2, 6, 8, 2, 8, -2, -4, 6, 16, -4, -6, 0, 2, -8, 0, -2, -2, -12, 4, -8, 0, 0, -2, -2, 8, 8, -12, -4, -2, -8, 4, 2, -4, 2, 4, -4, -4, 10, 6, 8, -6,
    6, 4, 18, 0, 12, 2, -16, -10, -10, 8, 12, -8, 4, -6, -4, -10, 8, -6, -6, 20, -4, 10, -12, -2, -8, -12, 6, -8, -10, 0, 2, 4, -4, -8, -8, 2, -4, 10, 6, 18, 12, 0, 2, 14, 8, 2, -8, 0, -12, -8, 10, 10, -14, 2, 0, -2, -6, -4, -4, 0, 10, 4, 8, 2, 16, 0, 14, -20, 0, -6, -4, -16, 2, 4, -4, -6, -4, -16, 10, -12, -14, 4, -16, -6, 24, -8, -10, 6, 6, 20, 0, 2, -6, 2, -2, 12, -4, 22, 2, 4, 6, -4, 4, -8, 10, 4, -6, 14, -4, 6, -12, 10, -2, 20, -4, -8, -2, -16, 18, 6, -8, -32,
    -2, -18, -14, 12, 12, 12, -16, -20, -2, 4, -14, -12, 10, -4, 12, 4, -12, 6, 4, 12, 20, -4, 10, 10, -8, -18, 2, -12, -4, 22, -2, 0, 10, 22, -2, 10, -14, -12, -4, -20, -2]
private noncomputable def p_aas3 : PowerSeries ℤ := p_aas2 * p_j4p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_aas3 : vecMul v_aas2 v_j4p2 = v_aas3 := by
  decide +kernel
private theorem rep_aas3 : Represents v_aas3 p_aas3 := by
  rw [← check_aas3]
  exact rep_mul rep_aas2 rep_j4p2

private def v_aas4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -10, 8, 8, 2, 32, -38, -52, 12, -12, 64, 30, 12, 8, -54, 78, -102, -110, 0, 20, 46, -30, 162, -84, 172, 270, -192, -182, -204, -20, -90, 98, 30, 26, -82, 28, 170, -210, 478, 114, -36, 2, -12, -34, -172, -252, -270, 304, -428, -168, -76, 172, 372, 546, -56, -574, 482, 354, 432, -300, -96, 20, -444, -408, 240, -544, 260, 440, -660, 442, -540, 50, -502, -224, 128, 548, 842, 236, 568,
    638, -70, -594, -26, -364, 118, -658, 230, -212, -382, -516, 228, -8, -526, 176, -658, -288, 340, 1916, -144, -578, 132, 360, -208, 520, 792, 758, -1132, 26, 242, -772, 1732, -950, -166, 74, -342, -658, -408, -1884, 296, 1036, -294, -788, -628, 334, -540, 1160, 522, 128, 756, 1000, 924, 838, -130, -12, -766, 2526, -1640, -1818, -776, -674, 782, -264, 1928, -1152, 444, 236, -808, -1048, 278, 184, -2322, -2192, 518, 266, 2462, -278, 528, 1032, -1510, -540, 644,
    1632, 912, 1464, -1340, 1730, -336, -72, 226, 180, -530, 2478, 478, -1404, -302, -1124, -1828, -3292, -140, -622, 84, 930, 240, -288, -884, -1844, 1780, 388, 1544, 132, -646, 1490, 1598, -1006, 2104, -1458, -1596, 360, -604, 2558, -94, 618, -1178, 1014, -210, -348, 1822, 768, 536, 1046, -2632, 776, 452, 752, -268, -2564, -1864, 1606, -1344, -4744, -2384, 638, -184, -1820, 448, 1374, -1088, 446, 3502, -2412, 3358, -1908, 3586, 2218, 1940, 668, 1864, -456, -2392,
    3128, -1826, -32, -144, 2596, -1382, -3726, 4860, 984, -1122, 1548, -2958, -1752, -5620, -1344, -5156, 3726, 1488, 2128, -1970, -1380, 560, -1744, 1318, -936, 416, -534, 2884, 886, 4174, -1082, 3724, 486, -5234]
private noncomputable def p_aas4 : PowerSeries ℤ := p_aas3 * p_j2p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_aas4 : vecMul v_aas3 v_j2p4 = v_aas4 := by
  decide +kernel
private theorem rep_aas4 : Represents v_aas4 p_aas4 := by
  rw [← check_aas4]
  exact rep_mul rep_aas3 rep_j2p4

private def v_aa : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -10, 8, 8, 2, 32, -38, -56, 16, 8, 48, 14, 8, -56, 22, 180, -124, -76, -136, -48, 20, -78, 308, -184, 360, 482, -240, -236, -304, 96, -436, 86, -190, -438, 438, 440, 558, -92, 350, 110, -464, -572, 424, 178, -200, 200, -942, -220, -116, 228, -242, -88, 204, 1142, -44, -924, 1378, 814, 112, -756, -464, -1336, 1236, 434, 214, -274, -1034, 408, -1518, -902, -86, 2626, -2660, -268, -912,
    622, 3550, -288, 3030, 84, 1276, 1124, 266, -2544, -1524, -994, -3060, -2588, 310, -510, 1424, 1518, -1604, 3864, -2980, -2516, 1724, 2892, 1506, 722, 1268, 958, 84, 2462, -452, -5572, -1328, 2336, 258, -936, 3060, -1408, -3432, -4040, 2478, -460, 846, -2104, -922, 3454, 100, 276, 272, -1028, -2276, 3324, -2584, 500, 948, 6516, -1334, 558, 2280, -424, 1624, -472, 856, 5688, -5512, -7860, 1524, -7312, 5916, -4532, 3972, -532, -3584, 1172, -4338, -972, -930, -4282,
    298, 3630, 6954, 4232, -1776, 1692, -3234, 15618, -3810, -6594, -4246, 5314, 982, 4982, 11134, -2040, 12, -6426, 492, -1370, 702, -7744, -10174, 36, -9392, -13344, 3932, -7300, 5046, 12374, -2890, -7186, 8670, 13748, 8828, 1458, 3830, 4684, -9754, -2600, 5848, 4200, 4836, 1966, -7444, -4730, -1196, -6750, -4320, 5238, -11184, 8564, -3866, 4864, 3068, -6712, 716, 1382, -1268, 4892, 9008, -6968, 1288, 4708, -9258, -17154, 3562, -14236, -6346, -4550, 13158, 13174,
    3458, -1074, -600, 3962, 8022, -13530, 4982, 15280, 13968, 2190, -788, -1768, -9498, 11354, -5920, 9618, -11932, 13066, -12380, -5128, -10680, -3738, 13502, -216, -2676, 3696, -22740, -13090, 3244, 122, -1860, -29544, 10060, 10944, 9218, -9384, 12944, 5048, -12500, -13182, -2504, -5564, 24416, 26942, 24996, 3102, 16442, -4202, 1986]
private noncomputable def p_aa : PowerSeries ℤ := p_aas4 * p_j8p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_aa : vecMul v_aas4 v_j8p2 = v_aa := by
  decide +kernel
private theorem rep_aa : Represents v_aa p_aa := by
  rw [← check_aa]
  exact rep_mul rep_aas4 rep_j8p2

private def v_j1p2 : List ℤ := [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2, -2, 2, 1, 2, 0, 2, -2, -2, 2, 0, -2, 0, -4, 0, 0, 0, 1, -2, 0, 0, 2, 0, 2, 2, 1, -2, 0, 2, 2, 0, 0, -2, 0, -2, 0, -2, 2, 0, -4, 0, 0, -2, -1, 2, 0, 2, 0, 0, 0, -2, 2, 4, 1, 0, 0, 2, -2, 2, -2, 0, 0, 2, 0, -2, 0, -2, -2, 0, -2, 0, 0, 0, 2, -2, -1, -2, -2, 4, 0, 0, 2, 0, 2, 0, 0, 0, 3, -2, 0, 0, 4, 0, 4, 0, -4, -2, -6, 4, 0, 2, 4, 0, 0, -2, -4,
    -8, 2, -6, 0, 0, 6, 2, -1, 2, 4, 2, 0, -2, -6, 4, -6, 0, -2, 2, -2, 4, 5, -2, -2, 4, 0, 8, 0, 2, 0, -2, 4, 0, 2, -4, -2, -6, -8, 0, 4, 0, -6, -4, -2, 0, 6, 0, 2, 0, 4, -8, 1, 6, 0, 0, 8, 4, -6, 2, -4, 0, 0, -2, 8, -4, -10, 0, 1, 0, -2, 6, -4, 4, 2, 0, -4, -4, 6, 0, 4, 2, 0, 4, 2, 0, -2, -4, 4, 2, 4, 2, -10, -4, -2, -2, 0, -2, 0, 0, 0, -8, 3, 0, 2, -8, -7, 2, 5, -2, -1, 4, 2, 0, 8, 2, -1, 2, 2, -2, 0, 8, 0, 2, 0, -2, 6, 4, -6, 6, 1, 0, -4, 0, 2, 2, -7, -8, -4, -8,
    2, 0, -6, 6, 0, 0, 4, 0, -6, -2, -1, 2, 0, -4, -4, 4, 0]
private noncomputable def p_j1p2 : PowerSeries ℤ := p_j1 * p_j1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j1p2 : vecMul v_j1 v_j1 = v_j1p2 := by
  decide +kernel
private theorem rep_j1p2 : Represents v_j1p2 p_j1p2 := by
  rw [← check_j1p2]
  exact rep_mul rep_j1 rep_j1

private def v_bbs1 : List ℤ := [1, -2, -1, 2, 0, 4, -1, -2, -4, -2, 4, -2, 1, 2, 4, -2, 4, 0, -4, 0, -3, -4, -4, 4, 0, 2, 0, 6, 0, -2, -1, 4, 4, 4, -4, -8, 4, -6, 0, -2, -8, 0, 7, -2, 4, -2, 4, 0, 0, 6, 4, 0, -4, 0, 0, 0, 1, 6, -4, -4, -8, 2, -4, -4, 0, -2, -4, 6, 0, 2, 4, 8, 1, -2, 0, 0, 4, -4, 4, 2, 4, -6, 0, 2, 0, 4, -8, -10, 8, -8, -1, -4, 4, -2, -4, 4, -8, -6, 4, 6, 8, 6, 4, -4, -4, 6, 0, 8, 0, 4, -1, 0, -8, -4, 4, -2, -8, 8, 4, 0, 8, -2, -16, -4, -16, 10, 0,
    -2, 4, -4, 8, -6, -3, -12, 8, -6, 4, 10, 8, 8, 8, 12, -4, 0, -4, -4, -8, 0, 4, -2, -4, -6, 0, -2, 12, -8, 9, -4, 0, 14, 0, -6, 0, -10, 8, -18, 0, -4, -12, -6, -12, 12, 4, 0, -8, 8, -20, 14, 16, 16, 4, 10, 11, 6, 8, 8, -16, 8, 0, -10, -28, 2, -4, 6, 8, -12, 4, -16, -8, -2, 8, 0, 0, -4, -12, 10, 32, -18, 16, 2, -1, -18, 0, 6, -12, 8, 24, 8, -12, -22, -12, -8, 16, 4, -12, -8, -12, 2, -4, 6, 12, 22, 8, 0, 8, 14, -16, -12, -9, -14, 10, 26, 16, 16, -23, 4, 28, -2, -16,
    -4, -1, -12, -4, -8, -8, 6, -4, -16, -5, 8, -8, -4, -4, -8, 16, -24, 0, 0, 5, -12, -16, -20, 25, 22, -8, 24, 16, 16, 4, 6, -27, 14, 4, -2, 28, 0, 12, -6, -8]
private noncomputable def p_bbs1 : PowerSeries ℤ := p_j1p2 * p_j4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_bbs1 : vecMul v_j1p2 v_j4 = v_bbs1 := by
  decide +kernel
private theorem rep_bbs1 : Represents v_bbs1 p_bbs1 := by
  rw [← check_bbs1]
  exact rep_mul rep_j1p2 rep_j4

private def v_bbs2 : List ℤ := [1, -2, -5, 10, 6, -8, 5, -30, -13, 40, 19, 32, -37, -18, -1, -72, 47, -28, -7, 100, 78, -10, -103, 68, -66, -24, -32, -112, -36, -12, 261, 42, 74, 90, -20, -218, -83, 156, -171, 102, -201, -88, 98, -62, 20, 90, 116, 292, 278, -348, -17, -92, 301, -142, -474, -36, -122, 46, -42, 180, -359, 132, 255, 62, 255, 502, -60, -22, 9, -380, 301, -526, -270, -118, 266, 110, -169, -26, 140, -532, -379, 316, -223, 372, 660, 734, -137, 172, -107,
    -10, -283, 630, -164, -972, -320, -558, 800, -628, 149, 468, -578, -460, -19, 92, 566, 294, 273, -458, 649, 660, -65, 574, -696, 536, -156, -200, -503, -260, -213, 278, -435, 12, -107, -1026, 244, 462, -5, -182, -405, -466, 1251, -594, -450, 584, 1464, 78, 1024, 160, -493, -148, 538, 442, -474, 1434, -1472, -1676, -1245, -108, 27, -322, -184, 88, 993, 696, -964, -64, -193, 376, -1196, 922, 1194, -446, 1363, -94, -435, -458, 859, 382, 973, -786, 1174, -906, 1118,
    -738, -942, -606, -1786, 2092, -851, 742, -60, -412, -630, -1668, -1924, -612, 949, 1110, 2, 928, -141, -62, 499, 1684, 480, 682, -1412, 158, 3951, -270, 1306, 166, -820, -702, -2126, -2, -828, -2150, -591, -334, -2159, 870, 3277, -1172, 1129, -1686, 1350, -984, -1578, 1976, 1783, -160, -485, 468, -510, -1144, 835, 384, -2304, 730, -2113, 1386, -1733, 2582, 520, 3338, 2550, -376, -83, -152, -246, 494, 860, -2046, 611, -742, -941, -808, 621, -3134, -423, -276,
    -2221, -4096, 2277, 646, 1002, -634, 1316, -3106, -1503, 1712, -1564, 2808, 3621, 3470, 2712, -244, -2765, 3610, -1062, -1214, -2781, 4570, 3757, -216, 630, 1770, -2666, -1128, -766, -1978, -2093, -4400, -2628, -1950, -2736, 30, 4550]
private noncomputable def p_bbs2 : PowerSeries ℤ := p_bbs1 * p_j2p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_bbs2 : vecMul v_bbs1 v_j2p4 = v_bbs2 := by
  decide +kernel
private theorem rep_bbs2 : Represents v_bbs2 p_bbs2 := by
  rw [← check_bbs2]
  exact rep_mul rep_bbs1 rep_j2p4

private def v_bb : List ℤ := [1, -2, -5, 10, 6, -8, 5, -30, -15, 44, 29, 12, -49, -2, -11, -12, 72, -106, -40, 26, 146, 34, -106, 242, -145, -12, -47, -324, -143, 10, 478, -82, 134, 244, 84, -20, -157, 146, -587, -224, -200, -264, 165, 738, 353, -264, 0, 50, 493, -254, -216, 170, 264, -532, -128, -654, -275, 850, -230, 14, -953, 642, 802, 368, -335, 684, 177, -1076, 143, -154, 1044, 80, 1, -1800, 488, -568, 762, 796, -2421, 1002, -677, -588, -589, 500, 702, 1204,
    105, 2208, 2292, 150, -398, -92, -1215, -3480, -826, -2308, 339, -30, 1457, 338, -2243, 568, 2514, -578, -1011, 2954, -156, -1106, 3958, 2450, 632, -1222, -4374, 668, -1147, 2328, -2028, -1422, -605, -2562, 1206, -1168, -762, 1960, 1108, 2, -91, -58, 3686, -3378, 2250, 1350, -114, -2312, -189, 1208, 2995, 732, -2601, -20, -534, 1180, -3268, 6118, -3550, 1066, -1592, -4662, 886, -30, -1729, -844, -483, 1538, 5080, -3470, -4162, 484, 3581, -322, 2244, -436, 4545,
    -4536, 4229, 5644, 3414, 1420, -7989, -2442, -2022, 748, -624, -1372, 3235, -2254, 569, 3376, -10828, 4722, -189, -1288, -6111, -864, -448, -9442, 3036, 4472, -1611, 2820, 3398, 2952, 15165, 7072, -814, 1540, 2116, -5074, -1939, 1644, -376, -2118, 34, 178, -2789, -11280, -8187, -13250, -6524, 436, 5689, 2788, 11745, 3292, -2692, -1230, -5116, 12164, 5291, 5770, -4344, 4996, 6510, 4134, -7696, -5276, 5063, -4606, -16446, 3238, -227, -754, 908, 11924, -8923, -2856,
    6118, 354, 17575, -6954, 11419, -12042, -4488, -10302, -2126, 1120, 237, 3214, 6030, -16380, -10311, -2184, 8180, -654, -1691, 16024, -6864, 2274, -2692, 4428, 3542, 9680, -18372, 6680, 2056, 9172, 10072, 3430, 3078, 4380, -14526, 1866, -10731, -5342, 10019, 5650, 9880, -19162, 18605, 2150, 6529, -14140, -7435, -27624, -15952, -10338, -12797, 3768, 2262]
private noncomputable def p_bb : PowerSeries ℤ := p_bbs2 * p_j8p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_bb : vecMul v_bbs2 v_j8p2 = v_bb := by
  decide +kernel
private theorem rep_bb : Represents v_bb p_bb := by
  rw [← check_bb]
  exact rep_mul rep_bbs2 rep_j8p2

private def v_j4p3 : List ℤ := [1, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_j4p3 : PowerSeries ℤ := p_j4 * p_j4p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j4p3 : vecMul v_j4 v_j4p2 = v_j4p3 := by
  decide +kernel
private theorem rep_j4p3 : Represents v_j4p3 p_j4p3 := by
  rw [← check_j4p3]
  exact rep_mul rep_j4 rep_j4p2

private def v_j4p4 : List ℤ := [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5, 0, 0, 0, -4, 0, 0, 0, -10, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, -16, 0, 0, 0, -10, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 14, 0, 0, 0, 20, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 20, 0, 0, 0, -32, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 14, 0, 0, 0, 8, 0, 0, 0, -9, 0, 0, 0, 20, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -28, 0, 0, 0, 0,
    0, 0, 0, -16, 0, 0, 0, 16, 0, 0, 0, -28, 0, 0, 0, -22, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 0, -28, 0, 0, 0, 26, 0, 0, 0, 32, 0, 0, 0, -17, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, -16, 0, 0, 0, -22, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 32, 0, 0, 0, -34, 0, 0, 0, -8, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 45, 0, 0, 0, -4, 0, 0, 0, 38, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 0, 0, -8, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0,
    -22, 0, 0, 0, -56, 0, 0, 0, 2]
private noncomputable def p_j4p4 : PowerSeries ℤ := p_j4p2 * p_j4p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j4p4 : vecMul v_j4p2 v_j4p2 = v_j4p4 := by
  decide +kernel
private theorem rep_j4p4 : Represents v_j4p4 p_j4p4 := by
  rw [← check_j4p4]
  exact rep_mul rep_j4p2 rep_j4p2

private def v_j4p7 : List ℤ := [1, 0, 0, 0, -7, 0, 0, 0, 14, 0, 0, 0, 7, 0, 0, 0, -49, 0, 0, 0, 21, 0, 0, 0, 35, 0, 0, 0, 41, 0, 0, 0, -49, 0, 0, 0, -133, 0, 0, 0, 98, 0, 0, 0, -21, 0, 0, 0, 126, 0, 0, 0, 112, 0, 0, 0, -176, 0, 0, 0, -105, 0, 0, 0, -126, 0, 0, 0, 140, 0, 0, 0, -35, 0, 0, 0, 147, 0, 0, 0, 259, 0, 0, 0, 98, 0, 0, 0, -420, 0, 0, 0, -224, 0, 0, 0, 238, 0, 0, 0, -455, 0, 0, 0, 273, 0, 0, 0, -14, 0, 0, 0, 322, 0, 0, 0, 406, 0, 0, 0, -35, 0, 0, 0, -7, 0,
    0, 0, -637, 0, 0, 0, -196, 0, 0, 0, 245, 0, 0, 0, -181, 0, 0, 0, -574, 0, 0, 0, 462, 0, 0, 0, 147, 0, 0, 0, 924, 0, 0, 0, 217, 0, 0, 0, -329, 0, 0, 0, -140, 0, 0, 0, -7, 0, 0, 0, -371, 0, 0, 0, -777, 0, 0, 0, 588, 0, 0, 0, -560, 0, 0, 0, -196, 0, 0, 0, -489, 0, 0, 0, 1246, 0, 0, 0, 791, 0, 0, 0, 238, 0, 0, 0, 539, 0, 0, 0, -511, 0, 0, 0, -819, 0, 0, 0, 112, 0, 0, 0, 924, 0, 0, 0, -1295, 0, 0, 0, -875, 0, 0, 0, 133, 0, 0, 0, -665, 0, 0, 0, -28, 0, 0, 0, 889, 0, 0,
    0, -105, 0, 0, 0, 2093, 0, 0, 0, -770, 0, 0, 0, 1120, 0, 0, 0, 336, 0, 0, 0, -1351, 0, 0, 0, 14, 0, 0, 0, -630, 0, 0, 0, 1400]
private noncomputable def p_j4p7 : PowerSeries ℤ := p_j4p3 * p_j4p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j4p7 : vecMul v_j4p3 v_j4p4 = v_j4p7 := by
  decide +kernel
private theorem rep_j4p7 : Represents v_j4p7 p_j4p7 := by
  rw [← check_j4p7]
  exact rep_mul rep_j4p3 rep_j4p4

private def v_sa : List ℤ := [1, -2, -1, 2, -6, 16, 5, -14, 5, -44, 1, 28, 35, 30, -39, 12, -68, 70, 28, -86, -58, -126, 126, 26, 195, 84, -103, 44, 25, -150, -250, 126, -190, 140, 84, -44, -157, 170, 417, -224, 108, -240, 137, -110, 489, 320, -504, -166, -395, -798, -208, 746, -124, 348, 68, 490, 381, 434, -126, -314, -561, -62, 494, -1008, 485, 212, 473, -756, -213, -746, -32, 480, -311, 424, -364, 464, 462, -604, -77, 1866, -265, 772, -541, 180, 1286, -252,
    -1711, -1120, -1092, 310, 758, -1412, -1187, -800, 2286, -532, 1703, 226, 1065, 250, 1, 1104, -330, -450, -1411, -2094, 80, 2262, -14, 2914, -348, 178, 966, -1052, -4083, -728, 336, -14, -1837, 214, 618, -2056, 1066, 2224, -2496, -22, 3081, -658, 2830, 1022, 3382, -2674, 726, -192, 959, -472, -3069, 1204, -157, -2044, 2690, -380, -2980, -1058, -5802, 1538, -432, 2442, 2130, -686, -1941, 3196, 2141, 3250, -2344, -566, -1854, -5412, -111, 2670, 3728, -1324, 1545,
    3096, -3163, 28, 4910, 500, 4295, 2710, -1134, -7684, 3028, -2964, -1217, -4014, -5059, -224, -1292, -2142, -4341, 1392, 3233, -2248, 2828, 406, 4200, 6560, -371, 8340, -4710, 3344, -2527, -3544, 174, 660, -1848, 2518, -511, 740, -1192, -4142, -4374, 4498, 8495, 2144, -4135, -1290, -3140, -5916, 1777, 2236, 4221, -6348, 5124, -4542, 4724, -4404, -1429, -8990, -1284, 6316, -10, -4426, 316, 52, 2535, 2282, -5626, 702, 4297, 6686, -4192, 14084, 7117, 3360, -2046,
    1130, -2929, 3174, 1151, 9758, -9536, 698, -3438, -4648, -6751, -15898, 730, -18244, 77, -1848, -5932, -7838, 7169, 22232, 7580, 5906, -100, -7452, 4386, -704, 3068, 4800, 9736, 6356, -10008, -2530, 58, -10436, -2586, -3854, -2435, 11274, 11535, -4614, 13872, -1474, -2915, 2006, -15567, -5084, -795, 10672, 6188, -490, 2511, -13704, -16310]
private noncomputable def p_sa : PowerSeries ℤ := p_j1p2 * p_j4p7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sa : vecMul v_j1p2 v_j4p7 = v_sa := by
  decide +kernel
private theorem rep_sa : Represents v_sa p_sa := by
  rw [← check_sa]
  exact rep_mul rep_j1p2 rep_j4p7

private def v_j8p4 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 16]
private noncomputable def p_j8p4 : PowerSeries ℤ := p_j8p2 * p_j8p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j8p4 : vecMul v_j8p2 v_j8p2 = v_j8p4 := by
  decide +kernel
private theorem rep_j8p4 : Represents v_j8p4 p_j8p4 := by
  rw [← check_j8p4]
  exact rep_mul rep_j8p2 rep_j8p2

private def v_sbs1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_sbs1 : PowerSeries ℤ := p_c4 * p_x60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sbs1 : vecMul v_c4 v_x60 = v_sbs1 := by
  decide +kernel
private theorem rep_sbs1 : Represents v_sbs1 p_sbs1 := by
  rw [← check_sbs1]
  exact rep_mul rep_c4 rep_x60

private def v_sbs2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -8, -4, 8, 4, 8, -8, 0, -8, -8, 4, 0, 0, 8, 12, -8, 8, 0, 0, -8, -8, 0, 0, -8, -4, 0, 8, 8, -8, 8, 4, 8, 0, 8, -8, -8, 8, 0, -8, 0, -16, 0, 0, 0, 4, -8, 0, 0, 8, 0, 8, 8, 4, -8, 0, 8, 8, 0, 0, -8, 0, -8, 0, -8, 8, 0, -16, 0, 0, -8, -4, 8, 0, 8, 0, 0, 0,
    -8, 8, 16, 4, 0, 0, 8, -8, 8, -8, 0, 0, 8, 0, -8, 0, -8, -8, 0, -8, 0, 0, 0, 8, -8, -4, -8, -8, 16, 0, 0, 8, 0, 8, 0, 0, 0, 12, -8, 0, 0, 16, 0, 16, 0, -16, -8, -24, 16, 0, 8, 16, 0, 0, -8, -16, -32, 8, -24, 0, 0, 24, 8, -4, 8, 16, 8, 0, -8, -24, 16, -24, 0, -8, 8, -8, 16, 20, -8, -8, 16, 0, 32, 0, 8, 0, -8, 16, 0, 8, -16, -8, -24, -32, 0, 16, 0, -24, -16, -8, 0, 24, 0, 8, 0, 16, -32, 4, 24, 0, 0, 32, 16, -24, 8, -16, 0, 0, -8, 32, -16, -40, 0, 4, 0, -8, 24, -16,
    16, 8, 0, -16, -16, 24, 0, 16, 8, 0, 16, 8, 0, -8, -16, 16, 8, 16, 8, -40, -16, -8, -8, 0]
private noncomputable def p_sbs2 : PowerSeries ℤ := p_sbs1 * p_j1p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sbs2 : vecMul v_sbs1 v_j1p2 = v_sbs2 := by
  decide +kernel
private theorem rep_sbs2 : Represents v_sbs2 p_sbs2 := by
  rw [← check_sbs2]
  exact rep_mul rep_sbs1 rep_j1p2

private def v_sbs3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -8, -4, 8, 0, 16, -4, -8, -16, -8, 16, -8, 4, 8, 16, -8, 16, 0, -16, 0, -12, -16, -16, 16, 0, 8, 0, 24, 0, -8, -4, 16, 16, 16, -16, -32, 16, -24, 0, -8, -32, 0, 28, -8, 16, -8, 16, 0, 0, 24, 16, 0, -16, 0, 0, 0, 4, 24, -16, -16, -32, 8, -16, -16, 0, -8,
    -16, 24, 0, 8, 16, 32, 4, -8, 0, 0, 16, -16, 16, 8, 16, -24, 0, 8, 0, 16, -32, -40, 32, -32, -4, -16, 16, -8, -16, 16, -32, -24, 16, 24, 32, 24, 16, -16, -16, 24, 0, 32, 0, 16, -4, 0, -32, -16, 16, -8, -32, 32, 16, 0, 32, -8, -64, -16, -64, 40, 0, -8, 16, -16, 32, -24, -12, -48, 32, -24, 16, 40, 32, 32, 32, 48, -16, 0, -16, -16, -32, 0, 16, -8, -16, -24, 0, -8, 48, -32, 36, -16, 0, 56, 0, -24, 0, -40, 32, -72, 0, -16, -48, -24, -48, 48, 16, 0, -32, 32, -80, 56,
    64, 64, 16, 40, 44, 24, 32, 32, -64, 32, 0, -40, -112, 8, -16, 24, 32, -48, 16, -64, -32, -8, 32, 0, 0, -16, -48, 40, 128, -72, 64, 8, -4, -72, 0, 24, -48, 32, 96, 32, -48, -88, -48, -32, 64, 16, -48, -32, -48, 8, -16]
private noncomputable def p_sbs3 : PowerSeries ℤ := p_sbs2 * p_j4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sbs3 : vecMul v_sbs2 v_j4 = v_sbs3 := by
  decide +kernel
private theorem rep_sbs3 : Represents v_sbs3 p_sbs3 := by
  rw [← check_sbs3]
  exact rep_mul rep_sbs2 rep_j4

private def v_sbs4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -8, -12, 24, 4, 8, 8, -64, -12, 0, 56, 40, -36, 64, -36, -24, -20, -48, -64, 16, 116, -80, 52, 64, 92, 8, -20, -16, -160, -64, -56, 72, -36, 136, -48, -152, 88, 120, 124, 64, -72, -16, 244, -232, -56, -136, -76, 40, -80, -16, -100, 48, 120, 72, -100, 192,
    92, 120, -4, 144, -108, -112, -88, -136, 236, -72, -196, 24, 20, -232, 164, -104, -104, -304, 88, 168, 192, 392, 236, -40, -184, 184, -56, -16, -140, 216, -88, -368, 4, 72, -96, 144, -364, 112, -208, -152, 40, -320, 524, 208, 48, -96, 124, -112, 88, 272, -36, -80, 484, -136, 76, 32, -176, -200, 4, 296, -40, -200, -516, -40, 36, -56, -592, -72, 60, 32, 160, 488, 264, 48, -72, 8, -352, 424, 252, 152, 4, 0, 24, -376, 392, -464, 372, -8, -28, 64, 288, -216, -376, -80,
    -364, 8, -88, 80, 120, -616, -268, 56, -124, 16, 184, 96, 652, -168, 60, 32, 180, 856, -632, 824, -144, 136, 468, 144, -368, -512, -600, -72, -268, 128, 152, -64, -336, 120, 116, -184, -84, -384, 672, -552, 280, 104, 1436, -560, -132, -304, -1188, -392, -284, 176, -112, 120, 408, 776, -64, -16, 740, 248, -80, 416, -396, 568, 148, 1128, 432, -256, 812, -1344, -1668, 8, -292, -360, 144, -160, -1340, -96, 432, -192, 20]
private noncomputable def p_sbs4 : PowerSeries ℤ := p_sbs3 * p_j2p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sbs4 : vecMul v_sbs3 v_j2p2 = v_sbs4 := by
  decide +kernel
private theorem rep_sbs4 : Represents v_sbs4 p_sbs4 := by
  rw [← check_sbs4]
  exact rep_mul rep_sbs3 rep_j2p2

private def v_sb : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -8, -12, 24, 4, 8, 8, -64, -28, 32, 104, -56, -52, 32, -68, 232, 36, -64, -312, -96, 268, -320, 212, 32, 180, 136, 252, 192, -664, 448, -272, -744, -560, 48, 412, 144, 652, 688, 124, 32, 140, -896, -348, 176, 364, -1736, -120, 816, 980, 704, -1116, 64,
    -1236, 408, -192, 1152, -248, 1328, 200, -1920, 732, 352, 1648, -1200, -916, -1016, 2872, -1112, -968, 312, -1424, -872, -2188, -832, -772, 3160, 2988, 2448, -860, 760, 3100, 520, -1732, 3072, -3168, -4848, -1712, -3008, 3308, -936, -2872, 960, 56, 960, 3384, 1768, -2952, -2128, 3344, -4112, 4396, 1680, 4932, 1400, -2456, 4416, -760, -5808, -4812, 1352, -5268, 1584, -3152, 2736, 1448, 744, -2068, 3720, -3728, 1272, 4404, -1048, 6468, -1512, 132, -11344, 160, -536,
    3564, -3032, -6080, 6336, 10212, -432, 2844, 2384, -1932, -2192, -1100, 6416, -1340, 1360, -1948, -9216, 948, 1600, -13372, -1824, -5332, 7280, 3992, -736, -2536, -9520, 8816, 4224, -6396, 11784, 4868, -256, 60, 11048, 4820, -7176, 3608, -5504, 2852, -2400, -1416, 6200, 7404, -4104, -5116, -8664, -14020, -5312, -2984, -12288, 11760, -6560, 6812, -9192, -3564, 16296, 3524, 10200, -12344, 480, 14120, 4640, 3636, 21384, 1432, 5368, -15232, 10040, -13136, -6296,
    -10512, -10960, -2676, -5888, -16212, 432, 13932, 5192, 23140, 5080, 6436, -11816, 13348, -11808, -10444, 6144, 4296, -22640, 13452, -8736, 1764, -5552, -15276, -4680, -3212, -128, -12184, 17904, 31408, 23256, -15412]
private noncomputable def p_sb : PowerSeries ℤ := p_sbs4 * p_j8p4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_sb : vecMul v_sbs4 v_j8p4 = v_sb := by
  decide +kernel
private theorem rep_sb : Represents v_sb p_sb := by
  rw [← check_sb]
  exact rep_mul rep_sbs4 rep_j8p4

private def v_ss : List ℤ := [1, -2, -1, 2, -6, 16, 5, -14, 5, -44, 1, 28, 35, 30, -39, 12, -68, 70, 28, -86, -58, -126, 126, 26, 195, 84, -103, 44, 25, -150, -250, 126, -190, 140, 84, -44, -157, 170, 417, -224, 108, -240, 137, -110, 489, 320, -504, -166, -395, -798, -208, 746, -124, 348, 68, 490, 381, 434, -126, -314, -557, -70, 482, -984, 489, 220, 481, -820, -241, -714, 72, 424, -363, 456, -432, 696, 498, -668, -389, 1770, 3, 452, -329, 212, 1466, -116, -1459,
    -928, -1756, 758, 486, -2156, -1747, -752, 2698, -388, 2355, 914, 1189, 282, 141, 208, -678, -274, -1047, -3830, -40, 3078, 966, 3618, -1464, 242, -270, -644, -4275, 424, 88, 1314, -1637, -1706, 1350, -1704, 2714, 1024, -3412, -1038, 5953, -1770, 1862, 1334, 1958, -3546, -1462, -1024, 187, 2688, -81, 3652, -1017, -1284, 5790, 140, -4712, 2014, -8970, -3310, -2144, -566, 5438, -1622, -4813, 4156, 2197, 4210, 1040, 1202, -4806, -7540, 3233, -1442, 8124, 356, 6477,
    4496, -5619, 4444, 4150, -5308, -517, 4062, -6402, -6100, -124, -228, 231, -3270, -7127, 3496, -5020, -870, 63, 344, 9701, -3760, 2960, -10938, 4360, 6024, 3193, 5308, -10790, 9680, 7685, -3976, 3018, 3044, -3780, 326, -1611, 7156, -2532, -2782, -6322, -4718, 9443, 3744, -17507, -3114, -8472, 1364, 5769, 1500, 1685, -15868, 13940, -318, -1672, 7380, 3439, -9246, -1224, 17364, 4810, -11602, 3924, -5452, 5387, -118, -7042, 6902, 11701, 2582, -9308, 5420, -6903,
    -1952, -5030, -11158, 8831, -3386, 7963, 566, -13100, 16994, 86, 5552, -19095, -15418, 14850, -13604, 3713, 19536, -4500, -2470, -8063, 32272, -5556, -390, -10612, -18412, 1710, -6592, -13144, 5232, 23668, 11548, 13132, 2550, 6494, -22252, 10762, -15662, -12879, 17418, 15831, -27254, 27324, -10210, -1151, -3546, -30843, -9764, -4007, 10544, -5996, 17414, 33919, 9552, -31722]
private noncomputable def p_ss : PowerSeries ℤ := p_sa + p_sb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_ss : vecAdd v_sa v_sb = v_ss := by
  decide +kernel
private theorem rep_ss : Represents v_ss p_ss := by
  rw [← check_ss]
  exact rep_add rep_sa rep_sb

private def v_j2p5 : List ℤ := [1, 0, -5, 0, 5, 0, 10, 0, -15, 0, -6, 0, -5, 0, 25, 0, 15, 0, -20, 0, 9, 0, -45, 0, -5, 0, 25, 0, 20, 0, 10, 0, 15, 0, 20, 0, -50, 0, -35, 0, -30, 0, 55, 0, -50, 0, 15, 0, 80, 0, 1, 0, 50, 0, -35, 0, -45, 0, -15, 0, 5, 0, -50, 0, -25, 0, -55, 0, 85, 0, 51, 0, 50, 0, 10, 0, -40, 0, 65, 0, 10, 0, -10, 0, -115, 0, 50, 0, -115, 0, -100, 0, 85, 0, 80, 0, -30, 0, 5, 0, 20, 0, 45, 0, 70, 0, 65, 0, 45, 0, -55, 0, -100, 0, -45, 0, 10, 0, -115,
    0, 109, 0, -160, 0, 55, 0, -20, 0, -70, 0, 110, 0, -20, 0, 105, 0, 185, 0, 70, 0, -130, 0, -85, 0, 65, 0, 60, 0, -50, 0, -1, 0, -130, 0, 10, 0, -55, 0, -165, 0, -110, 0, 165, 0, 15, 0, 55, 0, -30, 0, 160, 0, 45, 0, -60, 0, 90, 0, -5, 0, 10, 0, 100, 0, 165, 0, -155, 0, 60, 0, -230, 0, -145, 0, -55, 0, -45, 0, 35, 0, 100, 0, -90, 0, -120, 0, 35, 0, 60, 0, 15, 0, 65, 0, -60, 0, 115, 0, 105, 0, 191, 0, 160, 0, -55, 0, -180, 0, 5, 0, 120, 0, -145, 0, -130, 0, -165, 0,
    300, 0, -205, 0, 60, 0, -70, 0, -110, 0, -240, 0, -75, 0, 135, 0, -115, 0, 170, 0, 185, 0, 136, 0, 215, 0, -5, 0, -220, 0, -35, 0, 85, 0, 40, 0, 40, 0, 225, 0, 130, 0, -185, 0, 345, 0, -210, 0, -370, 0, -100]
private noncomputable def p_j2p5 : PowerSeries ℤ := p_j2p2 * p_j2p3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_j2p5 : vecMul v_j2p2 v_j2p3 = v_j2p5 := by
  decide +kernel
private theorem rep_j2p5 : Represents v_j2p5 p_j2p5 := by
  rw [← check_j2p5]
  exact rep_mul rep_j2p2 rep_j2p3

private def v_kks1 : List ℤ := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private noncomputable def p_kks1 : PowerSeries ℤ := p_c2 * p_x5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_kks1 : vecMul v_c2 v_x5 = v_kks1 := by
  decide +kernel
private theorem rep_kks1 : Represents v_kks1 p_kks1 := by
  rw [← check_kks1]
  exact rep_mul rep_c2 rep_x5

private def v_kks2 : List ℤ := [0, 0, 0, 0, 0, 2, -2, -2, 0, 0, 2, 0, 2, 0, 0, 0, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 2, 2, 0, 0, -2, 0, -4, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0,
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 2, 2, 0, 0, -2, 0, 0, 0, -2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0]
private noncomputable def p_kks2 : PowerSeries ℤ := p_kks1 * p_j1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_kks2 : vecMul v_kks1 v_j1 = v_kks2 := by
  decide +kernel
private theorem rep_kks2 : Represents v_kks2 p_kks2 := by
  rw [← check_kks2]
  exact rep_mul rep_kks1 rep_j1

private def v_kks3 : List ℤ := [0, 0, 0, 0, 0, 2, -2, -2, 0, -2, 4, 2, 2, -2, 0, 2, -2, -2, -2, 0, -4, 2, 0, 0, 2, 4, -2, 0, 2, 0, 2, 0, 2, 2, -2, -6, 0, -2, 2, -2, -2, 0, 0, 0, 2, -4, 0, 2, 0, 2, 0, 2, 0, 0, 2, 4, 2, 0, -2, 2, -6, 0, 2, 0, -2, -2, 0, 2, 0, 0, -4, 0, -2, -2, 0, -4, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, -2, 2, 0, 4, -2, 0, 4, -2, -4, 0, 2, 2, 0, 4, -2, -2, -2, -2, 0, 0, 0, -2, 0, -6, -2, 0, -2, 2, 2, 0, 2, 0, 2, 0, -2, -4, 2, -4, 6, 4, 0, 0, -4, 2, -2, 2,
    0, -2, 8, 2, 2, 0, 6, -2, 0, 0, -2, -4, -2, 2, 0, 0, -4, 0, -4, -4, 0, 4, 0, 2, -2, 0, 0, 6, 0, 0, -4, 2, -4, 2, 0, -4, 0, -2, -2, -2, -2, -4, -2, 0, 4, 0, 6, 6, -4, 2, 2, 2, 6, -4, -2, 2, 6, 0, 2, 0, 2, 4, -2, -2, 0, -2, -2, 4, 0, -4, -2, 0, 0, 2, -2, -2, -2, -4, -2, -6, 2, 6, 4, -2, -2, 0, -8, -2, 0, 2, 0, -2, 0, -2, 4, 0, 8, 2, 0, 2, 0, -4, 0, -2, -2, 2, 0, 6, 6, 0, 2, -4, -4, 0, 6, -4, -8, -2, 2, 0, -2, -2, 6, 4, -2, 2, 0, 4, 0, 0, -6, 8, -6, -2, 0, -2, 0, 0,
    2, 2, 8, 0, -2, -2, 4, 4, -8, -4, 0, 2, 6, 6, -12, 0, 0, 0]
private noncomputable def p_kks3 : PowerSeries ℤ := p_kks2 * p_j4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_kks3 : vecMul v_kks2 v_j4 = v_kks3 := by
  decide +kernel
private theorem rep_kks3 : Represents v_kks3 p_kks3 := by
  rw [← check_kks3]
  exact rep_mul rep_kks2 rep_j4

private def v_kks4 : List ℤ := [0, 0, 0, 0, 0, 2, -2, -12, 10, 18, -6, 22, -38, -72, 40, 20, 60, 30, -22, 42, -108, 20, -72, -178, 122, 120, 82, -86, 144, 42, -8, 216, -320, -246, -204, 78, 44, -30, 282, 118, 0, -142, 328, -132, 262, 158, -378, 124, -414, -216, -260, -198, 108, 678, -278, -414, 380, 458, 576, -220, 200, -420, 274, 288, -66, -540, -604, 288, -830, -404, 348, 140, 86, 798, -498, 620, -144, -692, 464, 156, 838, -118, 864, 244, -78, -288, -542, -1390,
    -588, 78, 20, -120, -258, 474, -720, -290, 834, 1704, -848, 42, -420, 682, 540, 144, 1538, -688, 180, -82, -246, -720, 498, 122, -1656, -1184, 486, -1080, 1060, -696, -90, 1924, -1422, -576, -574, 284, 478, 1822, -240, 452, -550, 708, 1130, 960, 706, -1096, 360, 1316, -48, -2368, -616, -972, -660, 1010, -650, -3912, 218, 242, 970, -968, 3270, 1844, -1916, 536, -1960, 800, -498, -52, -588, 1878, 1508, 542, 1534, 808, 32, 602, -1680, -442, -340, 1296, 320, -1336,
    -1540, -1016, -144, -2658, 1150, 340, -140, -614, 832, -2160, 252, -2836, 1082, 104, -252, 2370, 866, 4778, -836, -860, -1580, 576, 2698, 2154, 1316, 1246, -2884, 164, 466, -1084, 378, -2186, -4348, 2642, -2558, -610, 1588, -2818, 1728, 578, 1448, -2622, 2086, 1882, -1246, -3854, -1838, 2036, 188, -1788, 1406, 1078, -170, -2378, 1444, 960, -44, 2426, 1654, -138, 828, 4122, 2780, 1474, 1072, -892, -2204, -1728, -2284, 2464, -3024, 322, -3062, 2016, -4400, -2836,
    -524, -944, -1728, -708, 3026, -4864, 4748, 460, -850, 1742, 1082, -4634, -3682, 544, 2102, 2794, 8224, 3652, -192, -3968, 4496, -1368, 1068, 1160, 624, 6130, -2410, -2980, 2984, -502, -5280, 1398, -9802, -1376, -3338, 2470, -1974, -290, 2690, 3008, 2814, 112, -1434]
private noncomputable def p_kks4 : PowerSeries ℤ := p_kks3 * p_j2p5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_kks4 : vecMul v_kks3 v_j2p5 = v_kks4 := by
  decide +kernel
private theorem rep_kks4 : Represents v_kks4 p_kks4 := by
  rw [← check_kks4]
  exact rep_mul rep_kks3 rep_j2p5

private def v_kk : List ℤ := [0, 0, 0, 0, 0, 2, -2, -12, 10, 18, -6, 22, -38, -76, 44, 44, 40, -6, -10, -2, -32, 162, -150, -206, -8, 42, 132, -192, 398, 78, 92, 528, -604, -480, -358, 252, -212, -276, 448, -108, 648, 308, 604, -96, -224, 148, -1042, -688, 230, 620, -582, -98, -356, 348, 192, -462, 790, 684, 410, 418, -186, -1768, 1540, 1048, -608, -1590, -836, 484, -266, 84, -264, 1156, -1894, 78, -618, 20, 1670, 2046, -936, -1328, 1578, -362, 4476, -2470, 2276,
    1820, -2806, -1364, -3284, -1536, -3144, -894, -1836, 1358, 1270, 1770, 3322, 4352, -1458, 1580, -1244, -3966, 4282, 3124, 2090, -4712, 560, 2100, -1976, -4004, -154, -3088, -5072, 1708, 1738, 492, 1978, -1694, -1708, 300, 3154, 3622, -1044, 2592, -3046, 6042, -2600, -6508, 4370, 4006, -478, 198, -1174, -660, 272, -360, 3510, -3226, -236, -7272, 1808, 1338, 1122, -1182, -5226, -5952, 966, -1958, 6014, 2802, -1164, 12250, -11616, 3284, -754, 2316, -236, -2236,
    6016, 13350, 4262, -7504, -324, 3160, -3910, -1724, -1904, -11568, -2292, -4676, 6734, -3844, 10754, -7244, -4374, -2192, -5920, 716, -6418, -1064, -3500, 15724, -1046, -15404, 12264, 19808, 6674, 14132, 490, 4448, -5824, 4768, 5102, -6302, -5674, -9424, -15114, -2572, 7838, -7258, 1134, -2556, -12710, -7318, 376, -10716, 4542, 9900, 2506, 10184, 7400, 1504, 5036, -14388, 4570, 8728, 356, -376, 11940, 3972, -9386, -11840, -2814, 2070, -1108, -2724, -7328, 23036,
    -738, 3850, -5396, 9286, 6142, -1930, 2456, -9410, -5992, 14694, 1328, -16410, -18998, -7632, -11812, 3464, 4650, 7122, 2174, -18346, 3448, -11258, 13840, -27954, 37768, 29994, -7430, -9036, -6582, -906, -1608, -5136, 15156, 6696, 6222, 25876, -9072, 10842, 2690, 12816, -22548, -7280, -14662, 12466, 9062, 17026, 10304, -11704, -14868, -23596, -29472, -1484, -14432, -17740, -40104, 6380, 6264, -15660, 54528, 3972, 14678]
private noncomputable def p_kk : PowerSeries ℤ := p_kks4 * p_j8p2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_kk : vecMul v_kks4 v_j8p2 = v_kk := by
  decide +kernel
private theorem rep_kk : Represents v_kk p_kk := by
  rw [← check_kk]
  exact rep_mul rep_kks4 rep_j8p2

private def v_pa : List ℤ := [1, 0, -7, 0, 14, 0, 7, 0, -51, 0, 35, 0, 7, 0, 27, -2, 50, 10, -176, -8, 12, -32, -72, 56, 259, -8, 295, -14, -387, 56, -112, -180, -302, 76, 220, 48, 283, 78, 159, 184, -120, -482, -313, 236, 389, -96, 36, -86, 139, 438, -1082, -440, 378, 92, -226, -110, -75, 572, 878, -178, -81, -200, 1252, 220, -663, -228, 529, 88, -1613, -1142, -592, 924, -673, -814, -448, 756, 466, 1336, 213, -434, 3637, 274, 467, -408, 20, 902, -2391, -2626, 1232,
    268, -698, -622, -797, 288, -4156, -84, -2613, -1124, 2941, 2544, 2177, 994, 6554, 2588, -1505, 510, -908, -1518, -798, -3864, 1764, 2516, -3506, -2892, -863, -722, -1576, -958, 1697, -2462, -166, 5572, -5054, -2336, 4698, 936, -557, 1408, 3126, 4040, -1392, 460, 1168, 2104, -793, -3454, 3995, -276, -1383, 1028, 530, -3324, -2432, -500, 998, -6516, 2774, -558, -8382, 424, -7475, 472, -2083, -5688, 13576, 7860, -1750, 7312, 3219, 4532, -3624, 532, 3883, -1172,
    4051, 972, 3592, 4282, 9, -3630, -2308, -4232, -7688, -1692, -2901, -15618, 2083, 6594, -12098, -5314, 5705, -4982, -5363, 2040, 2276, 6426, 1104, 1370, 3031, 7744, 12468, -36, 14905, 13344, -3470, 7300, 3270, -12374, -4015, 7186, -15062, -13748, -7958, -1458, -1555, -4684, 1117, 2600, -7752, -4200, -3889, -1966, 6725, 4730, 5984, 6750, -2480, -5238, 11513, -8564, 2978, -4864, 3746, 6712, -17084, -1382, 5261, -4892, -3898, 6968, 9215, -4708, 19902, 17154, -1135,
    14236, -2252, 4550, -5729, -13174, -5975, 1074, -472, -3962, -15612, 13530, -16163, -15280, 13158, -2190, -9065, 1768, -2750, -11354, -12913, -9618, 11540, -13066, 12184, 5128, 7990, 3738, -11342, 216, 2188, -3696, 25232, 13090, 19442, -122, 13186, 29544, 7765, -10944, -6101, 9384, -11700, -5048, -3789, 13182, -17255, 5564, -14441, -26942, -17212, -3102, -27197, 4202, 1756]
private noncomputable def p_pa : PowerSeries ℤ := p_tt - p_aa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_pa : vecSub v_tt v_aa = v_pa := by
  decide +kernel
private theorem rep_pa : Represents v_pa p_pa := by
  rw [← check_pa]
  exact rep_sub rep_tt rep_aa

private def v_pp : List ℤ := [0, 2, -2, -10, 8, 8, 2, 30, -36, -44, 6, -12, 56, 2, 38, 10, -22, 116, -136, -34, -134, -66, 34, -186, 404, 4, 342, 310, -244, 46, -590, -98, -436, -168, 136, 68, 440, -68, 746, 408, 80, -218, -478, -502, 36, 168, 36, -136, -354, 692, -866, -610, 114, 624, -98, 544, 200, -278, 1108, -192, 872, -842, 450, -148, -328, -912, 352, 1164, -1756, -988, -1636, 844, -674, 986, -936, 1324, -296, 540, 2634, -1436, 4314, 862, 1056, -908, -682,
    -302, -2496, -4834, -1060, 118, -300, -530, 418, 3768, -3330, 2224, -2952, -1094, 1484, 2206, 4420, 426, 4040, 3166, -494, -2444, -752, -412, -4756, -6314, 1132, 3738, 868, -3560, 284, -3050, 452, 464, 2302, 100, -1372, 6740, -4292, -4296, 3590, 934, -466, 1466, -560, 7418, -3642, -890, 1282, 4416, -604, -4662, 1000, -1008, 1218, 1048, 1064, -4504, 836, -6618, 4548, -7582, 4366, 4104, -9268, 454, -5746, 1316, -1600, -7226, 8496, 11330, 2412, 6828, -362, 4854,
    -5868, 968, -662, 3364, -178, -4672, 178, 2862, 7998, -1188, -286, -4980, -7064, -320, -6136, -13364, 1514, 3218, -1270, -10036, 5894, -3694, 748, 2904, 2724, 15868, -1932, -3102, 4642, 4924, 9070, -2988, -260, 6272, -2656, 5760, 1154, -7300, -2076, 5542, -14686, -11630, -7992, -1636, 1234, 6596, 9304, 15850, -1228, -4636, -9578, -4754, -5020, 1438, 8676, 7980, 2636, -17402, 6222, -14334, 7322, -9860, -2764, 2578, -9388, 3894, 198, -286, 12548, 3730, 9442, -3954,
    18994, 5230, 7788, 17092, -8370, 4196, -23304, -6220, -17394, 13116, 4016, 6340, -13486, 12410, -16400, -18494, 7128, 14190, 1246, 3952, -10930, -10700, -11222, -25642, 18404, -15340, 14876, 700, 4448, -5942, 7030, -6464, 132, -12868, 15160, 9660, 16364, -4502, 27712, 27678, 18496, -5602, -16120, 3734, -21580, 14114, -22394, 11032, -23784, 19704, -7006, 682, -1260, 7236, -14400, 434, -506]
private noncomputable def p_pp : PowerSeries ℤ := p_pa - p_bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_pp : vecSub v_pa v_bb = v_pp := by
  decide +kernel
private theorem rep_pp : Represents v_pp p_pp := by
  rw [← check_pp]
  exact rep_sub rep_pa rep_bb

private def v_ab : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -6, -16, 58, 34, -182, 34, 26, -156, 1044, -28, -1916, -74, -258, 1526, 3976, -254, -5078, -6118, 5508, 4886, -520, 2600, -15086, 102, 16216, 17480, -8612, -37208, 24946, -20916, -1800, 29578, -54218, 30908, 50326, 95934, -84494, -103026, 74326, -120292, 84690, -41984, -76718, -38390, 110044, 469020, -228356, 94170, 28878, -320952, -179906, -251746, 92778, -373822, 577260, 383526, -130760,
    428580, 305568, 289114, -870886, -170128, -361770, -825918, -182762, 171400, 397712, 526564, 1554556, -214446, -904316, -60982, 829682, 326784, -963312, -927560, -193784, 30926, -242448, 876642, -1051300, 29944, 1070718, -131594, -1340834, 773336, 3328676, 1375820, -894130, -2593294, 392834, -1463330, -813492, -550992, -207178, -1067506, 2696542, 358104, -4557568, 5748234, 2099730, 5483048, -5978498, -5522490, 1076132, -830196, 2470400, -2761322, 3662928,
    -4267588, 6651298, 1169390, -1117042, 5859646, 800452, -4558610, -11315534, -10197468, -2380912, 10488240, -5284330, 7725206, 5805952, 10798476, 4040972, -1805450, 441960, 1573410, 1642866, -16114976, 3602934, -24320940, 10139166, 14980304, -8856006, -12313756, -3749932, 1312102, -12281908, 19089090, 10955480, 21033616, -6560344, 985456, 9203714, 2540290, -6048446, 6224294, -17785094, -26287290, 23324518, -11454524, 7837014, -11199000, -988162, 3746610, -29259472,
    -23468374, 22945512, 11835804, -7401192, 23181320, 19852566, 4797176, 5789240, 38798982, 1120608, 26688462, -9998034, -27899594, -32060622, -62166650, 22206540, -2756964, -53413360, -17754250, 6308704, 29039996, 16337558, 44239892, 32425076, -12615208, -28674318, -25625220, 54658492, 3762570, 48952262, 14860072, -3911230, -3328894, -9113534, -5625572, -86588574, -30632898, -18393680, 2898026, -7602004, -36905598, 55449794, 67561170, -74321696, 75852898, -73458,
    -31813436, -25191414, 42194832, 85589870, -26061014, 44438492, -87760080, -28708910, 5107700, 27758582, -39332990, -10536562, -29818124, 124628726, 18828096, -8822404, 5547544, -108078554, 64877620, -109233664, 1615692, 94238780, -29010868, -143251600, 34200582, 33579608, 87215566, -15457330, 14267332, -56478436, 46665550, 77332682, -42815076, 60978084, -85015396, 68257218, -79974772, -16762258, -43763424, 176982512, 31039624, -34257642, -9000324, 25519034,
    -39853638, -213769374, -125821840, 105143114, 86481392, 15835834, -9457952, -74806988, 340691648, -154666066, 235746100, -170227526, -227918316, -10109536, -136275840, 108043452, -94439390, 73291668, 33486952, -192529856, 104627298, 392777260, 60718546, 64495760, -131108528, 267508468]
private noncomputable def p_ab : PowerSeries ℤ := p_aa * p_bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_ab : vecMul v_aa v_bb = v_ab := by
  decide +kernel
private theorem rep_ab : Represents v_ab p_ab := by
  rw [← check_ab]
  exact rep_mul rep_aa rep_bb

private def v_wa : List ℤ := [1, -2, -1, 2, -6, 16, 5, -14, 5, -44, 1, 28, 35, 30, -39, 10, -66, 80, 20, -94, -60, -158, 164, 82, 179, 76, -151, 30, 17, -94, -272, -54, -66, 216, 220, 4, -177, 248, 109, -40, -252, -722, 377, 126, 793, 224, -68, -252, -205, -360, -646, 306, -682, 440, -282, 380, 845, 1006, -550, -492, -357, -270, 1424, -764, 605, -8, 723, -732, -445, -1856, 116, 1348, -1741, -358, -544, 1452, 962, 668, -1625, 1336, -211, 726, 705, -196, 2984, 786,
    -1373, -3554, 904, 1026, 1398, -2778, -5297, -464, -332, -472, 1079, -210, 923, 2826, 1665, 1202, 2382, 2314, -1357, -3320, -1464, 1560, 2570, -246, 1516, 2758, -1994, -3536, -5781, -298, -1180, 356, -1721, -4168, 1802, 3868, 4042, -1312, -3670, -102, 2893, -362, 5294, 5374, -520, -3086, -2308, 1080, 1109, -766, -181, 3376, -1289, -256, 8066, -3184, -2128, 1514, -9918, -9826, -810, -1124, 3158, -1198, -6437, 4628, 1341, -1478, 6552, 9062, -6330, -228, -2683, 3090,
    4152, 888, 10061, 3324, -1281, 5416, 5080, -1026, -815, 432, -13356, -10332, 1652, -1920, 3465, -18888, -3317, 10090, -774, -6184, -919, -4638, -1433, -1720, 2948, -4512, 3868, 7394, 2491, 13052, -616, 9644, 17077, 9368, -914, 10344, -8826, -12048, 1279, 14342, -11202, -16530, -15150, -6176, 5613, -940, -7753, -514, -14320, -2836, 933, -466, 9129, -11138, 15136, 6432, 2648, 2142, 14623, -17810, 2642, 12500, 1742, -4890, 3208, -6834, 6655, -5010, -16050, 13870,
    10413, -2126, -50, 22574, -10465, 12284, 1316, -6608, -4327, -16560, 4505, 1640, -12500, 13032, -7936, 19082, -24077, -30698, 882, -15794, 4501, 21304, 4998, -13824, -2143, 22654, 6376, -13456, 1768, -13284, 12390, -2854, -26646, 5448, 26344, 7852, 35872, 15640, 3250, -22374, 12622, 13882, -22939, 6474, 6613, -17870, 14380, -15258, 11349, 9636, -28339, -4200, -28423, -16398, -30992, 14312, 17477, 13754, -33708]
private noncomputable def p_wa : PowerSeries ℤ := p_ss - p_aa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_wa : vecSub v_ss v_aa = v_wa := by
  decide +kernel
private theorem rep_wa : Represents v_wa p_wa := by
  rw [← check_wa]
  exact rep_sub rep_ss rep_aa

private def v_wb : List ℤ := [0, 0, 4, -8, -12, 24, 0, 16, 20, -88, -28, 16, 84, 32, -28, 22, -138, 186, 60, -120, -206, -192, 270, -160, 324, 88, -104, 354, 160, -104, -750, 28, -200, -28, 136, 24, -20, 102, 696, 184, -52, -458, 212, -612, 440, 488, -68, -302, -698, -106, -430, 136, -946, 972, -154, 1034, 1120, 156, -320, -506, 596, -912, 622, -1132, 940, -692, 546, 344, -588, -1702, -928, 1268, -1742, 1442, -1032, 2020, 200, -128, 796, 334, 466, 1314, 1294, -696,
    2282, -418, -1478, -5762, -1388, 876, 1796, -2686, -4082, 3016, 494, 1836, 740, -180, -534, 2488, 3908, 634, -132, 2892, -346, -6274, -1308, 2666, -1388, -2696, 884, 3980, 2380, -4204, -4634, -2626, 848, 1778, -1116, -1606, 596, 5036, 4804, -3272, -4778, -104, 2984, -304, 1608, 8752, -2770, -4436, -2194, 3392, 1298, -1974, -3176, 2644, 1312, -236, 8600, -4364, 1140, -4604, -6368, -10892, 782, 3538, 2272, -1168, -4708, 5472, 1824, -3016, 1472, 12532, -2168, -712,
    -6264, 3412, 1908, 1324, 5516, 7860, -5510, -228, 1666, -2446, 7174, 2874, -11334, -11080, 2276, -548, 230, -16634, -3886, 6714, 10054, -10906, -730, -3350, 4678, -856, 3396, 4930, 832, 2922, 4102, 10232, -4014, 6692, 1912, 2296, -100, 8804, -10942, -6974, 3218, 12698, -10826, -14412, -15184, -6354, 8402, 10340, 434, 12736, -7796, -3272, -4756, -3254, -2616, -14430, 17828, 7662, 7764, -10022, 9332, -23580, 6986, 7504, -4768, -9024, 10904, -1558, 1592, -404, 396,
    10632, 10640, -1372, -958, 10650, -1542, 15140, -4802, -6962, -21902, -9606, -6914, 13682, -8012, 23334, -5810, 17962, -24314, -33912, -5148, 586, 14812, 23488, -3182, -13170, -452, 6630, 13240, -15730, 4460, -17712, 8848, -12534, -8274, -1232, 24288, -1320, 25800, 12210, 172, -26754, 27148, 12016, -12208, 11816, -3406, -23520, 4500, 3904, -7256, 7486, -34868, 9940, -20988, 11226, -15040, 24650, 30274, 9986, -35970]
private noncomputable def p_wb : PowerSeries ℤ := p_wa - p_bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_wb : vecSub v_wa v_bb = v_wb := by
  decide +kernel
private theorem rep_wb : Represents v_wb p_wb := by
  rw [← check_wb]
  exact rep_sub rep_wa rep_bb

private def v_wt : List ℤ := [0, 0, 4, -8, -40, 80, 140, -264, -120, 80, -456, 1432, 1312, -2704, -1260, -626, 42, 5592, 3218, -4410, -9126, 4646, 8370, -4836, 2212, -16076, -8136, 20738, 25286, 4730, -49024, 33198, 11690, -37042, 20096, -92214, -18720, 60160, 146926, 13490, -148440, 140200, -56488, 41664, -31198, -237516, -121076, -141962, 493422, -42788, -10538, 375458, -14366, 150362, -296602, -60804, -631022, -176136, 358238, -291258, 244936, 39908, 633808,
    121054, 105582, 402464, -360234, -546470, -462570, 263030, -156500, 326818, -129056, -530644, -447476, 224070, 873014, -70560, -453394, 684894, 1666774, -716288, 336304, -213036, -966396, -311770, 117240, -789946, -2207806, 651304, 927112, 1739672, -1032128, 942970, 503084, -1165778, 399364, 1881776, -88430, -1867470, 2590690, -3668696, 1534120, -2295348, 2556358, 2431446, -3321334, 2130546, -2744628, 2327920, -5510182, 2069354, -5618210, -2231872, 4777300,
    2105718, 6062726, -939624, 3732082, 5698610, 5977596, -12629820, 1268900, -6022734, -844532, 238236, -1888398, -582278, -10841962, 6463202, -8940548, 2889354, -11792058, 19677636, 3733160, -3525992, 19255838, 11746834, 9252028, -21111372, 3583184, -12226134, 14078080, -11730186, -8702078, -9287920, -8353602, 16476172, -96258, -21001104, -31108926, 29793228, -3827372, 11373170, -5931428, 33568622, 14380780, -10984736, 18037580, 36760, 9352882, -16225738, 22674490,
    -18104894, 3686902, -7088614, -15528306, -54703436, -18517866, 20130504, -8043330, -10108906, -32745560, 72898726, 11120240, 6074764, 1249992, 14485968, 16540562, -15073912, 37303616, 21585618, 20695384, -10826598, -29659490, -48693214, -21897662, 11244650, -6918880, -56080164, -33177456, 72410362, 58477008, -44644292, -27570982, 25053756, -17216224, -43867808, 22972214, 66934508, 34415396, 7137222, 27534614, -25050080, -14403042, -31169762, -41071714, -10184428,
    6983410, 131303290, -39578876, -67576530, -47944676, 84853606, 94695678, -96663290, -100975432, 6703822, 59722690, -24872196, 115580086, 28135872, -57025862, -158466754, -3879068, -3299952, 36579338, 71627556, -47609662, 23383678, -10704442, 89136148, -20026098, -83367312, -46224432, 210031320, 29147890, -73389268, -43878780, 84345748, 95708572, -103529164, -16471896, 3478042, 9400592, -163975806, 54687310, 94731556, -29043148, -115248710, -102777330, -146245628,
    48848860, 109135260, 42954678, -41315484, -52501674, 187821656, 110588372, -126561608, -55721530, 218920132, -212731994, -61535778, 128568002, 395834200, 205118490, -108277504, -206309874, 54654552, 165664740, -281356032, -62614234, -196458180, -96129158, -11395252, 45614120, -315690208, -54062484, 69753342, 91930876, -164305600, -157796400, 256952286, 25994824, -9234418, 267779924, 653150152, -220014724]
private noncomputable def p_wt : PowerSeries ℤ := p_wb * p_tt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_wt : vecMul v_wb v_tt = v_wt := by
  decide +kernel
private theorem rep_wt : Represents v_wt p_wt := by
  rw [← check_wt]
  exact rep_mul rep_wb rep_tt

private def v_ww : List ℤ := [0, 0, 4, -8, -40, 80, 140, -264, -120, 80, -456, 1432, 1312, -2704, -1260, -624, 36, 5576, 3276, -4376, -9308, 4680, 8396, -4992, 3256, -16104, -10052, 20664, 25028, 6256, -45048, 32944, 6612, -43160, 25604, -87328, -19240, 62760, 131840, 13592, -132224, 157680, -65100, 4456, -6252, -258432, -122876, -112384, 439204, -11880, 39788, 471392, -98860, 47336, -222276, -181096, -546332, -218120, 281520, -329648, 354980, 508928, 405452,
    215224, 134460, 81512, -540140, -798216, -369792, -110792, 420760, 710344, -259816, -102064, -141908, 513184, 2128, -240688, -815164, -141024, 1484012, -544888, 734016, 313528, 588160, -526216, -787076, -850928, -1378124, 978088, -36200, 812112, -1225912, 973896, 260636, -289136, -651936, 1911720, 982288, -1999064, 1249856, -2895360, 4862796, -919528, 1662228, -161848, -2928500, 667216, -3558120, 1776928, -5717360, 1001848, -2921668, -1873768, 219732, 7853952,
    8162456, 4543424, -2246416, 176120, 7053728, -13460016, 3739300, -8784056, 2818396, -4029352, 4762900, 587112, -11959004, 12322848, -8140096, -1669256, -23107592, 9480168, 1352248, 6962248, 13971508, 19472040, 15057980, -10312896, 7624156, -14031584, 14520040, -10156776, -7059212, -25402896, -4750668, -7844768, 10042908, -6020800, -39964932, 17479472, -7577304, 12685272, -18213336, 52657712, 25336260, 10048880, 11477236, 1022216, 18556596, -13685448, 16626044,
    -11880600, -14098192, -33375904, 7796212, -66157960, -10680852, 8931504, -9031492, -6362296, -62005032, 49430352, 34065752, 17910568, -6151200, 37667288, 36393128, -10276736, 43092856, 60384600, 21815992, 15861864, -39657524, -76592808, -53958284, -50922000, 15287660, -58837128, -86590816, 54656112, 64785712, -15604296, -11233424, 69293648, 15208852, -56483016, -5702104, 41309288, 89073888, 10899792, 76486876, -10190008, -18314272, -34498656, -50185248, -15810000,
    -79605164, 100670392, -57972556, -64678504, -55546680, 47948008, 150145472, -29102120, -175297128, 82556720, 59649232, -56685632, 90388672, 70330704, 28564008, -184527768, 40559424, -91060032, 7870428, 76735256, -19851080, -15949312, -21241004, 59318024, 104602628, -64539216, -55046836, 215578864, -78930664, -8511648, -153112444, 85961440, 189947352, -132540032, -159723496, 37678624, 42980200, -76760240, 39229980, 108998888, -85521584, -68583160, -25444648,
    -189060704, 109826944, 24119864, 111211896, -121290256, -69263932, 144058232, 287570884, -95521984, -89979172, 209919808, -187212960, -101389416, -85201372, 270012360, 310261604, -21796112, -190474040, 45196600, 90857752, 59335616, -217280300, 39287920, -266356684, -239313568, 35504584, -451966048, 53980968, -24686048, 165222544, -130818648, -350326256, 361579584, 418772084, 51484128, 332275684, 522041624, 47493744]
private noncomputable def p_ww : PowerSeries ℤ := p_wt + p_ab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_ww : vecAdd v_wt v_ab = v_ww := by
  decide +kernel
private theorem rep_ww : Represents v_ww p_ww := by
  rw [← check_ww]
  exact rep_add rep_wt rep_ab

private def v_ppp2 : List ℤ := [0, 0, 4, -8, -36, 72, 100, -184, 16, -176, -536, 1432, 716, -1008, 172, -3408, -768, 3520, 2000, 3904, -4772, 928, -952, -5880, 8416, -16800, 2372, 144, 6700, 31832, -22820, 53872, -29692, -28184, 8408, -136040, 51512, -63344, 102636, 123880, -17316, 255696, -184908, 101320, -207372, -253440, 11420, -539456, 362208, -141352, 519824, 683224, 62268, 679232, -770700, -58016, -815480, -905816, -268428, -593384, 957988, 207144, 1347892,
    905392, 351112, 769656, -703600, -975088, -1629952, -1073336, -227416, 76768, 605072, 1431728, 410080, 325256, -215420, -234312, -394320, 173392, 587584, -1265816, 1281548, -188728, 2031772, -692480, -1722244, 201104, -2018704, -608744, -1857800, 1993616, -56648, 3157048, 715096, -809048, -1393212, 750424, 1931624, -1554608, 776700, -2652768, 6451044, -7590896, 4827348, 1728848, -444000, 5832520, -10801316, 1928296, -11603496, 1477840, -3620904, -3622416, -629844,
    5700792, 15703760, 7181784, 7581056, 11130136, 4973008, -15719832, -4198756, -27785288, 5406268, -14508432, 4662904, 10193032, -7337016, 21519704, -14604512, 6558552, -31977848, 13861040, -6773400, 276952, 6893688, 20066640, 52668072, -1327368, 16328384, -16524784, 614832, -36875496, -5621452, -21176712, -15975012, -8380896, 597520, -19523408, -23098896, 26123144, -12183240, 24134408, -44363440, 74783752, 37929156, 20447728, 26282328, 12633728, 42927420,
    -41596552, -8285316, -27992920, -17837784, -22857312, 11431472, -78724752, -37516036, -39276408, 28166156, -6144032, -58581960, 128773888, -1401516, 6529864, -18323168, 30266200, 95037228, -24274528, 32586152, 47483256, 38051332, 62832872, -5034364, -14800808, -142102464, -95423792, -49746700, -172468952, -68866288, 72745176, 119403872, 50571928, 6810116, 105673840, 76220200, -114584824, -73732484, 39644872, 51171936, -14883712, 103801076, -27673552, 101233992,
    -28197872, -2960516, -11357832, -279882716, 150480272, -30126728, 9347368, -92645744, 102780336, 107754416, -194623384, -46411872, 117813352, 11173252, -7346736, -72050712, 86062536, 210785884, -206125856, 121451936, -243027712, -52398088, -10970760, 5550256, 92470408, -78861924, 151962784, 221900640, -178700088, -72002048, 251340584, -37274156, 69741216, -248715552, 321119696, 9148176, -275165776, -78987072, -71378504, 119884104, -33068384, -122118120, 114074256,
    -22698708, 40812544, 49466780, -185693848, -109382052, -189916456, 151013188, -387141456, 136670176, 302693480, 431161780, -118826728, 30581124, 304894520, 31862740, -56490920, -591779908, 432050672, 183983168, -19143568, 191589320, -47088560, 109042044, 7213784, -464956648, 279570792, -597281456, 18396680, -213113204, -794220264, 118906824, -222177440, 416212240, -426134896, -170015232, 454936728, 483567400, 217763520, 85345420, 789146568, 982113808]
private noncomputable def p_ppp2 : PowerSeries ℤ := p_pp * p_pp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_ppp2 : vecMul v_pp v_pp = v_ppp2 := by
  decide +kernel
private theorem rep_ppp2 : Represents v_ppp2 p_ppp2 := by
  rw [← check_ppp2]
  exact rep_mul rep_pp rep_pp

private def v_dd : List ℤ := [0, 0, 0, 0, 4, -8, -40, 80, 136, -256, -80, 0, -596, 1696, 1432, -2784, -804, -2056, -1276, 8280, 4536, -3752, -9348, -888, 5160, -696, 12424, -20520, -18328, 25576, 22228, 20928, -36304, 14976, -17196, -48712, 70752, -126104, -29204, 110288, 114908, 98016, -119808, 96864, -201120, 4992, 134296, -427072, -76996, -129472, 480036, 211832, 161128, 631896, -548424, 123080, -269148, -687696, -549948, -263736, 603008, -301784, 942440, 690168,
    216652, 688144, -163460, -176872, -1260160, -962544, -648176, -633576, 864888, 1533792, 551988, -187928, -217548, 6376, 420844, 314416, -896428, -720928, 547532, -502256, 1443612, -166264, -935168, 1052032, -640580, -1586832, -1821600, 1181504, 1169264, 2183152, 454460, -519912, -741276, -1161296, 949336, 444456, -473156, 242592, 1588248, -6671368, 3165120, 1890696, 2484500, 5165304, -7243196, 151368, -5886136, 475992, -699236, -1748648, -849576, -2153160,
    7541304, 2638360, 9827472, 10954016, -2080720, -2259816, -7938056, -19001232, 2587872, -10479080, -99996, 9605920, 4621988, 9196856, -6464416, 8227808, -8870256, 4380872, -8125648, -6685296, -7077820, 594600, 37610092, 8985528, 8704228, -2493200, -13905208, -26718720, 1437760, 4226184, -11224344, -536128, -9445388, -13502608, 16866036, 8643672, -4605936, 11449136, -26150104, 22126040, 12592896, 10398848, 14805092, 11611512, 24370824, -27911104, -24911360,
    -16112320, -3739592, 10518592, 3635260, -12566792, -26835184, -48207912, 37197648, 218264, 3423072, 79343536, -35467268, -11380704, -12171968, -7401088, 58644100, -13997792, -10506704, -12901344, 16235340, 46971008, 34623160, 61792000, -88144180, -44501792, -65034360, -113631824, 17724528, 18089064, 54618160, 66176224, 18043540, 36380192, 61011348, -58101808, -68030380, -1664416, -37901952, -25783504, 27314200, -17483544, 119548264, 6300784, 47224732, 4452168,
    -200277552, 49809880, 27845828, 74025872, -37099064, 54832328, -42391056, -165521264, 128885256, 35256632, -48475980, 49338896, -162439384, 15731832, 182221876, -21598088, 80892512, -151967680, -60268516, -87706016, 25401336, 108419720, -57620920, 92644760, 117298012, -114160872, -16955212, 35761720, 41656508, 78252864, -95603108, 235158256, -180799176, -142625744, 80736424, -109057128, 76903904, 43691856, -161348100, 5075368, 62822876, 109395704, 74911428,
    3366856, -219208996, -214036320, 39801292, -265851200, 205934108, 158635248, 143590896, -23304744, 120560296, 94974712, 219075700, 44898496, -506578536, 162038312, -126278436, 2652544, 382063360, -92285160, 18184292, -52121832, -247676348, 240282872, -330924772, 257710248, -248617788, -342254216, 64925856, -197491392, 250989696, -295316248, 180311024, 93357144, 64795316, 166279392, -246930264, 267104944, 934620064]
private noncomputable def p_dd : PowerSeries ℤ := p_ppp2 - p_ww
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_dd : vecSub v_ppp2 v_ww = v_dd := by
  decide +kernel
private theorem rep_dd : Represents v_dd p_dd := by
  rw [← check_dd]
  exact rep_sub rep_ppp2 rep_ww

private def v_pk : List ℤ := [0, 2, -2, -10, 8, 6, 4, 42, -46, -62, 12, -34, 94, 78, -6, -34, -62, 122, -126, -32, -102, -228, 184, 20, 412, -38, 210, 502, -642, -32, -682, -626, 168, 312, 494, -184, 652, 208, 298, 516, -568, -526, -1082, -406, 260, 20, 1078, 552, -584, 72, -284, -512, 470, 276, -290, 1006, -590, -962, 698, -610, 1058, 926, -1090, -1196, 280, 678, 1188, 680, -1490, -1072, -1372, -312, 1220, 908, -318, 1304, -1966, -1506, 3570, -108, 2736, 1224,
    -3420, 1562, -2958, -2122, 310, -3470, 2224, 1654, 2844, 364, 2254, 2410, -4600, 454, -6274, -5446, 2942, 626, 5664, 4392, -242, 42, -2584, 2268, -1312, -2512, -2780, -2310, 1286, 6826, 5940, -5268, -1454, -3542, -1526, 2158, 4010, -200, -4526, 3118, -3248, -6888, 6636, -5108, 2134, 7974, -4930, 3412, -3164, -1088, 2456, 5076, -876, -4302, -2510, 2218, 1454, 8320, -744, -5842, -286, -5436, 9774, -1630, 3400, 6062, -15282, -2348, -4582, -10934, 10016, -10510, 9250,
    9014, 2648, 9064, -6378, -8496, -10130, 8472, -338, 204, 3732, -2948, 2082, 14430, 10290, 3488, -7020, -1136, -17818, 6924, -1762, -11172, 7434, 2502, 5148, -8972, 9394, -19418, 1794, 18308, -9540, -3940, -8606, -17234, 4152, 476, 14894, -7756, -5362, 12574, 3018, 15184, 16268, -4728, -9914, 12800, -15820, -9074, 4718, 5682, 858, 17312, 4762, 5950, -3734, -14820, -16978, -6258, -10056, 15826, 4106, -748, 2280, -17026, -5718, -18306, 16708, 1980, 50, 508, -8280,
    6618, 7526, -23322, 13286, -120, 14838, -13240, 12852, 7160, 5332, 26502, -2378, -10498, -24632, 10190, 1604, 20748, 15828, 2876, -18136, 5288, -18574, -148, 3680, 25448, -12594, 31906, -48698, -40694, -3792, -16606, 24986, -14434, 16484, 5836, -10708, -12638, 808, -32340, 9204, -23710, 12470, -3156, 38912, 2778, 42374, 15212, 9434, -22628, -26424, 15438, -6712, 37710, 7078, 12516, -9352, 37444, 33098, -5698, -7524, 22896, -68928, -3538, -15184]
private noncomputable def p_pk : PowerSeries ℤ := p_pp - p_kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_pk : vecSub v_pp v_kk = v_pk := by
  decide +kernel
private theorem rep_pk : Represents v_pk p_pk := by
  rw [← check_pk]
  exact rep_sub rep_pp rep_kk

private def v_rhss1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 8, -24, -112, 376, 592, -2336, -1176, 6320, -1112, 88, 8360, -46776, -9056, 109824, -1472, -19312, -21600, -325640, 26856, 572896, 246952, -307736, -549016, -375312, -70976, 1567664, 1095232, -2779640, -1262376, 1481416, 2031112, 1689976, -1072328, -3155312, -6489272, 7726304, 8033736, -13940872, 232704, 4472472, 7466760, 10487480, -2338280, -18487848, -41004024, 44940072, 24993032, -45694624, 6097872, -14518832,
    50181664, 32891880, 55062152, -55177912, -195267376, 136933016, -31804512, -81646456, 19425304, 12965392, 168823960, 1709096, 356132152, -234060048, -316125904, 263534776, -310075944, -135796104, -374259296, 256781560, 131416984, 136043776, 1171213384, -262667512, 57495904, -81156800, -479775568, -817935328, -838852248, 629890016, -806415224, 316295120, 1103637152, 834484224, 1267942568, 234702616, 58301752, -1523895896, -1007026248, -413858952, -1467673784,
    -961506304, 658451560, 2128388544, 1604569864, 75420920, -196053728, -29598816, 483528376, 143973480, -1914077704, -887441416, -1645546728, 1918703920, 2541686272, -1511860272, 576165272, 279347536, -273191856, -4258667744, -827850880, 1824655808, 1628515648, 2618309328, 408549912, 125818928, -260275720, 2890042224, 34675800, -4259041176, -5781773120, 4852914048, -5143073304, -3056472064, 3473746944, 1362180656, 14094808640, -5078059272, 3256282664, -8995938656,
    -1168425792, 1331967880, -8328152928, 4717878848, -13143826304, 13278560600, -597425504, 8253220624, 15842061296, 10176569136, 7453313736, -19601647864, -33095796584, -10902748320, 3015616488, -20087267744, 9351657968, 2161108896, 28957058944, 6630996000, 38473081656, 1743306144, -15634223288, 14126108280, -35854057848, -3474033520, -67938393064, 62585608360, 10608469160, 3160113976, 16859911080, -1932215400, -8143231360, -87497003688, 31519546208, -51404340296,
    53308143016, -10888579096, 12118045536, 7766959864, 46314758664, 90128730224, 37600214712, -27450039184, -133404747040, 88645813072, -71234007448, 36662235360, -92502980376, 88241018136, -19564491648, -123154255016, 5284779432, -105362629624, 117704064712, -109539078768, 171371360424, -102511841960, 34658163208, 140129198096, 161693356720, -24343074264, 59375535352, 207783142976, -131043560752, -32593765600, -402602441432, 239157805200, -217714083528,
    -34296317856, -278568617968, -95868652696, 74657842760, -94829111016, 530613050360, -207276962736, 308734741672, -140298109520, 143698762040, -227033686224, 88296208056, 427856367544, 334232569840, 5566008, -354889564776, 564403936336, -212894532320, -198966934448, -675769071832, -153706793640, -777415122936, -239140431888, -176227127352, 149674615376, 446938413968, 228200044384, 1101830710888, -623166168456, 352377862184, 248117076936, 838928370512,
    -352513774016, 175129432096, 947776400040, -608204444120, -204286205064, -775080665632, 198645840080, -326881561480, -1002824940376, -1270175660792, -201306490312, -447185197040, 715737594872, 802696209152, -263226995568, 167110246720, 225468424416, 1533351082776, -276611205936, 759667296848, 1531923109912, 665865188224, -774073165160, -1000807791248, 1360869705368, -479023301648, -1600748773144, -415593258472, -754781987328, -1482458512968, -527550981656,
    -853235393584, -379630313856, 385281552408, 212217997232, 1099134400592, -671534037128, 1111325845896, 2875233555608, 2976320388936, -375021522688, -1108720775336, 1335086944144, -1762610894904, -1390346158344, -1147831970056, 2263326262560, -456015458048, -1777503694952, -1137623904272, 139811178848]
private noncomputable def p_rhss1 : PowerSeries ℤ := p_ww * p_kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_rhss1 : vecMul v_ww v_kk = v_rhss1 := by
  decide +kernel
private theorem rep_rhss1 : Represents v_rhss1 p_rhss1 := by
  rw [← check_rhss1]
  exact rep_mul rep_ww rep_kk

private def v_rhs : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 16, -64, -256, 1280, 1408, -10624, -1024, 43520, -20832, -59328, 75776, -235264, 39200, 1214720, -741920, -1639296, 1009744, -2692928, 2950880, 12578688, -9032736, -14430336, -1796704, -9946368, 33548880, 55421376, -27555232, -91717376, -49535600, 56296128, 91753920, 143534208, -49675808, -408957504, -11901440, 372893824, 275244784, -18189440, -509676160, -446243200, -258207968, 1436904768, 935172992,
    -2093763200, 191580544, 404594752, 311092864, 1405941632, -2120498656, -2862274688, -2394932064, 9110714624, 4489610224, -8896583552, 2261420512, -6608141440, 5228149120, 10433646848, -5944237824, -14814242944, -29266954800, 42512687808, 15985718464, -6464786944, 30520487392, -53793404096, 13933107296, 4646744576, 9185225552, -59269660672, -106651847648, 158511316992, -39200305008, 91954450688, 92870378752, -126211477120, 101818181472, -97302635712, 151179042080,
    -388937139072, -279911553152, 292426765056, -270475890752, 610315822080, 186707815776, 177161431552, 51486685408, -212646501632, 511994734256, -1395223801792, -79035511456, -393285220864, -795076395184, 1021599880960, 222340208736, 1857330803200, 31735476320, 1150533011136, 625531904160, -2527557740288, -155787039872, -2905520398976, -1397432012384, -752518965120, 1214459313680, 3395563534848, 390854562432, 4518229154560, 616585409200, 93483862336, 321053049696,
    -4774894512512, -4106582407360, -6416563931776, -269205804544, 2072695898368, 3178151991872, 7103859975552, 2846031396256, 4749706242752, 643274517456, -2918827207360, -4788745113760, -8753822541056, -2095483418032, -3208523058752, 761750344032, 4263546973056, 2156765222176, 11332400503936, 4712105182112, -1094830171136, -2839412979264, -9840635459904, -7283479871488, -4356562120640, 4479225203680, 6272348379776, 5644598816832, 11102050590464, -3883412923504,
    -6891514908992, 1236170771360, -7091274459968, -791360889776, -17882472936896, -4868840118016, 9249048807616, -1376023114992, 44126597763776, 6525840342496, 5178360038400, 3687388644624, -29176699269248, -13831577557504, -50970628866368, 8320951430128, -10094816271616, 8220168746272, 41083094509440, -3258189138800, 66128460930304, 11399724116032, 33314672177920, -1166496231456, -87638932285184, -30388100825024, -107588160322688, -54786368742160, 30349998903424,
    51509948136640, 131324476878528, 71722883922688, 67922300995712, -19857261833728, -13958557396992, 13308175267360, -167678383664256, -68472925167840, -179463654283456, -43592211437296, 101033456033216, 91648693650944, 284467890028288, 38723177959216, 103919018419840, -63327002062528, -191953947325376, -148349149087744, -137944274990976, 38775797411424, -59652538806464, 206633696667248, 91046095702784, 20978148300224, 203421185063936, -27966335053248,
    -49191256831104, -41583365101312, -368168640097536, -184867519895296, -94203615498816, 115681674614848, 524511573029248, 173550060206928, 195374281659328, -304273770475040, -171899092406976, -119141251661424, -126650545995648, 164161423941664, -234813700956096, 195712402677184, -152681640388224, 174308315315840, 574346130606336, -28681779263888, 183858718158464, -38456873327328, -1024026912756992, -275264614386976, -303690312577280, -152131044362080,
    530035077825984, 166736088614400, 931307625030144, -179511439525120, 648980355769152, 30470536095744, 266370129606848, 379578184977792, -1263923945222144, -285050885878304, -2389109193796672, -288777488409888, 714987969307264, 876590529411520, 1967247812678784, 717341405436736, 271624890341952, -755539058996992, -535332824935296, -837970624842080, -634910325627840, -532963171743088, -1647881911945344, -180251896248160, 1705465919087104, 1739074799458160,
    4548759732808768, 437675046133152, -647458944898048, -1887215443288736, -4487011340206784, -524322919239680, -2754704199098112, 1348210097988736, 942249494450112, 2393063367864640, 826111164528448, -972177672062720, 3117239412963968, -2512364796929792, 1343443944344000, 181104469595120, -3944231269368832, 19822550887104, 338971272752448, 2061891128693488, 5636815059248320, 1027629068150688, 641436413524672, -4888151906757136, -7587608154021632, -716353616235584,
    -305214117066176, 4591916489529856, -340172469723520, 163174878370752, -2141528156085056, -21262928289760]
private noncomputable def p_rhs : PowerSeries ℤ := p_rhss1 * p_pk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_rhs : vecMul v_rhss1 v_pk = v_rhs := by
  decide +kernel
private theorem rep_rhs : Represents v_rhs p_rhs := by
  rw [← check_rhs]
  exact rep_mul rep_rhss1 rep_pk

private def v_ddp2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 16, -64, -256, 1280, 1408, -10624, -1024, 43520, -20832, -59328, 75776, -235264, 39200, 1214720, -741920, -1639296, 1009744, -2692928, 2950880, 12578688, -9032736, -14430336, -1796704, -9946368, 33548880, 55421376, -27555232, -91717376, -49535600, 56296128, 91753920, 143534208, -49675808, -408957504, -11901440, 372893824, 275244784, -18189440, -509676160, -446243200, -258207968, 1436904768, 935172992,
    -2093763200, 191580544, 404594752, 311092864, 1405941632, -2120498656, -2862274688, -2394932064, 9110714624, 4489610224, -8896583552, 2261420512, -6608141440, 5228149120, 10433646848, -5944237824, -14814242944, -29266954800, 42512687808, 15985718464, -6464786944, 30520487392, -53793404096, 13933107296, 4646744576, 9185225552, -59269660672, -106651847648, 158511316992, -39200305008, 91954450688, 92870378752, -126211477120, 101818181472, -97302635712, 151179042080,
    -388937139072, -279911553152, 292426765056, -270475890752, 610315822080, 186707815776, 177161431552, 51486685408, -212646501632, 511994734256, -1395223801792, -79035511456, -393285220864, -795076395184, 1021599880960, 222340208736, 1857330803200, 31735476320, 1150533011136, 625531904160, -2527557740288, -155787039872, -2905520398976, -1397432012384, -752518965120, 1214459313680, 3395563534848, 390854562432, 4518229154560, 616585409200, 93483862336, 321053049696,
    -4774894512512, -4106582407360, -6416563931776, -269205804544, 2072695898368, 3178151991872, 7103859975552, 2846031396256, 4749706242752, 643274517456, -2918827207360, -4788745113760, -8753822541056, -2095483418032, -3208523058752, 761750344032, 4263546973056, 2156765222176, 11332400503936, 4712105182112, -1094830171136, -2839412979264, -9840635459904, -7283479871488, -4356562120640, 4479225203680, 6272348379776, 5644598816832, 11102050590464, -3883412923504,
    -6891514908992, 1236170771360, -7091274459968, -791360889776, -17882472936896, -4868840118016, 9249048807616, -1376023114992, 44126597763776, 6525840342496, 5178360038400, 3687388644624, -29176699269248, -13831577557504, -50970628866368, 8320951430128, -10094816271616, 8220168746272, 41083094509440, -3258189138800, 66128460930304, 11399724116032, 33314672177920, -1166496231456, -87638932285184, -30388100825024, -107588160322688, -54786368742160, 30349998903424,
    51509948136640, 131324476878528, 71722883922688, 67922300995712, -19857261833728, -13958557396992, 13308175267360, -167678383664256, -68472925167840, -179463654283456, -43592211437296, 101033456033216, 91648693650944, 284467890028288, 38723177959216, 103919018419840, -63327002062528, -191953947325376, -148349149087744, -137944274990976, 38775797411424, -59652538806464, 206633696667248, 91046095702784, 20978148300224, 203421185063936, -27966335053248,
    -49191256831104, -41583365101312, -368168640097536, -184867519895296, -94203615498816, 115681674614848, 524511573029248, 173550060206928, 195374281659328, -304273770475040, -171899092406976, -119141251661424, -126650545995648, 164161423941664, -234813700956096, 195712402677184, -152681640388224, 174308315315840, 574346130606336, -28681779263888, 183858718158464, -38456873327328, -1024026912756992, -275264614386976, -303690312577280, -152131044362080,
    530035077825984, 166736088614400, 931307625030144, -179511439525120, 648980355769152, 30470536095744, 266370129606848, 379578184977792, -1263923945222144, -285050885878304, -2389109193796672, -288777488409888, 714987969307264, 876590529411520, 1967247812678784, 717341405436736, 271624890341952, -755539058996992, -535332824935296, -837970624842080, -634910325627840, -532963171743088, -1647881911945344, -180251896248160, 1705465919087104, 1739074799458160,
    4548759732808768, 437675046133152, -647458944898048, -1887215443288736, -4487011340206784, -524322919239680, -2754704199098112, 1348210097988736, 942249494450112, 2393063367864640, 826111164528448, -972177672062720, 3117239412963968, -2512364796929792, 1343443944344000, 181104469595120, -3944231269368832, 19822550887104, 338971272752448, 2061891128693488, 5636815059248320, 1027629068150688, 641436413524672, -4888151906757136, -7587608154021632, -716353616235584,
    -305214117066176, 4591916489529856, -340172469723520, 163174878370752, -2141528156085056, -21262928289760]
private noncomputable def p_ddp2 : PowerSeries ℤ := p_dd * p_dd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_ddp2 : vecMul v_dd v_dd = v_ddp2 := by
  decide +kernel
private theorem rep_ddp2 : Represents v_ddp2 p_ddp2 := by
  rw [← check_ddp2]
  exact rep_mul rep_dd rep_dd

private def v_answer : List ℤ := List.replicate 289 0
private noncomputable def p_answer : PowerSeries ℤ := p_ddp2 - p_rhs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem check_answer : vecSub v_ddp2 v_rhs = v_answer := by
  decide +kernel
private theorem rep_answer : Represents v_answer p_answer := by
  rw [← check_answer]
  exact rep_sub rep_ddp2 rep_rhs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma p_answer_eq : p_answer = Nps ℤ := by
  simp only [p_answer, p_ddp2, p_rhs, p_rhss1, p_pk, p_dd, p_ppp2, p_ww, p_wt, p_wb, p_wa, p_ab, p_pp, p_pa, p_kk, p_kks4, p_kks3, p_kks2, p_kks1, p_j2p5, p_ss, p_sb, p_sbs4, p_sbs3, p_sbs2, p_sbs1, p_j8p4, p_sa, p_j4p7, p_j4p4, p_j4p3, p_bb, p_bbs2, p_bbs1, p_j1p2, p_aa, p_aas4, p_aas3, p_aas2, p_aas1, p_j4p2, p_tt, p_j8p2, p_j2p7, p_j2p4, p_j2p3, p_j2p2, p_c4, p_c2, p_x60, p_x15, p_x5, p_j8, p_j4, p_j2, p_j1, p_e952, p_e476, p_e238, p_e119, p_e8, p_e4, p_e2, p_e1,
    Nps,normalizedN,numerator,pairPS,show (119:ℕ)*1=119 by decide,
    show (119:ℕ)*2=238 by decide,show (119:ℕ)*4=476 by decide,
    show (119:ℕ)*8=952 by decide]
  norm_num
  <;> ring

private theorem Nps_int_zero (n : ℕ) (hn : n ≤ 288) : (Nps ℤ).coeff n=0 := by
  have h := rep_answer n hn
  rw [p_answer_eq] at h
  have hn' : n < 289 := by omega
  rw [v_answer,List.getElem?_replicate_of_lt hn'] at h
  exact (Option.some.inj h).symm

private lemma map_eps (d : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (eps ℤ d) = eps ℂ d := by
  by_cases hd : d ≠ 0
  · simp only [eps,dif_pos hd,PowerSeries.map_expand,map_qPochInfPS]
  · simp [eps,hd]

private lemma map_Nps :
    PowerSeries.map (Int.castRingHom ℂ) (Nps ℤ) = Nps ℂ := by
  simp only [Nps,normalizedN,numerator,pairPS,map_mul,map_add,map_sub,map_pow,
    map_ofNat,PowerSeries.map_X,map_eps]

private lemma Nps_zero (n : ℕ) (hn : n ≤ 288) : (Nps ℂ).coeff n=0 := by
  rw [← map_Nps,PowerSeries.coeff_map,Nps_int_zero n hn,map_zero]

private lemma Dps_zero_coeff : (Dps ℂ).coeff 0=1 := by
  simp [Dps,denominatorN,pairPS,eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_qPochInfPS]

-- Analytic realization of the actual formal series.
private def Realizes (p : PowerSeries ℂ) (q a : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) a

private lemma r_X (q : ℂ) (m : ℕ) : Realizes (PowerSeries.X^m) q (q^m) := by
  unfold Realizes
  have h := hasSum_single
    (f := fun n : ℕ => ((PowerSeries.X : PowerSeries ℂ)^m).coeff n*q^n)
    m (fun n hn => by simp [PowerSeries.coeff_X_pow,hn])
  simpa [PowerSeries.coeff_X_pow] using h

private lemma r_C (q c : ℂ) : Realizes (PowerSeries.C c) q c := by
  unfold Realizes
  have h := hasSum_single
    (f := fun n : ℕ => (PowerSeries.C c).coeff n*q^n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [PowerSeries.coeff_C] using h

private lemma r_nat (q : ℂ) (n : ℕ) : Realizes (n : PowerSeries ℂ) q (n : ℂ) := by
  simpa using r_C q (n : ℂ)

private lemma r_add {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p+r) q (a+b) := by
  unfold Realizes at *
  simpa only [map_add,add_mul] using hp.add hr

private lemma r_sub {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p-r) q (a-b) := by
  unfold Realizes at *
  simpa only [map_sub,sub_mul] using hp.sub hr

private lemma r_mul {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p*r) q (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

private lemma r_pow {p : PowerSeries ℂ} {q a : ℂ}
    (hp : Realizes p q a) (n : ℕ) : Realizes (p^n) q (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using r_X q 0
  | succ n ih => simpa only [pow_succ] using r_mul ih hp

private lemma r_eps (d : ℕ) (hd : d ≠ 0) (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (eps ℂ d) q (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd h
  have hout : ∀ n ∉ Set.range g, (eps ℂ d).coeff n*q^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp only [eps,dif_pos hd,PowerSeries.coeff_expand,if_neg hnd,zero_mul]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  convert h using 1
  funext n
  change (eps ℂ d).coeff (d*n)*q^(d*n)=(qPochInfPS ℂ).coeff n*(q^d)^n
  rw [eps,dif_pos hd,PowerSeries.coeff_expand_mul,pow_mul]

private noncomputable def pairValue (q : ℂ) (d : ℕ) : ℂ :=
  eulerDisk643 (q^d)*eulerDisk643 (q^(119*d))

private lemma r_pair (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) :
    Realizes (pairPS ℂ d) q (pairValue q d) := by
  exact r_mul (r_eps d hd q hq) (r_eps (119*d) (Nat.mul_ne_zero (by decide) hd) q hq)

private lemma r_numerator {q t a b s k : ℂ} {T A B S K : PowerSeries ℂ}
    (ht : Realizes T q t) (ha : Realizes A q a) (hb : Realizes B q b)
    (hs : Realizes S q s) (hk : Realizes K q k) :
    Realizes (numerator T A B S K) q (numerator t a b s k) := by
  unfold numerator
  have hp := r_sub (r_sub ht ha) hb
  have hw := r_add (r_mul (r_sub (r_sub hs ha) hb) ht) (r_mul ha hb)
  exact r_sub (r_pow (r_sub (r_pow hp 2) hw) 2)
    (r_mul (r_mul hw hk) (r_sub hp hk))

private lemma r_N (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (Nps ℂ) q
      (normalizedN q (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)) := by
  have hx := r_pair q hq 1 (by decide)
  have hy := r_pair q hq 2 (by decide)
  have hz := r_pair q hq 4 (by decide)
  have hw := r_pair q hq 8 (by decide)
  unfold Nps normalizedN
  apply r_numerator
  · exact r_mul (r_pow hy 7) (r_pow hw 2)
  · exact r_mul (r_mul (r_mul (r_mul (r_mul (r_nat q 2) (r_X q 15)) hx)
      (r_pow hz 2)) (r_pow hy 4)) (r_pow hw 2)
  · exact r_mul (r_mul (r_mul (r_pow hx 2) hz) (r_pow hy 4)) (r_pow hw 2)
  · exact r_add (r_mul (r_pow hx 2) (r_pow hz 7))
      (r_mul (r_mul (r_mul (r_mul (r_mul (r_nat q 4) (r_X q 60))
        (r_pow hx 2)) hz) (r_pow hy 2)) (r_pow hw 4))
  · exact r_mul (r_mul (r_mul (r_mul (r_mul (r_nat q 2) (r_X q 5)) hx)
      hz) (r_pow hy 5)) (r_pow hw 2)

private lemma r_D (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (Dps ℂ) q
      (denominatorN (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)) := by
  unfold Dps denominatorN
  exact r_mul (r_mul (r_mul (r_pow (r_pair q hq 1 (by decide)) 4)
    (r_pow (r_pair q hq 2 (by decide)) 18))
    (r_pow (r_pair q hq 4 (by decide)) 4)) (r_pow (r_pair q hq 8 (by decide)) 8)

private noncomputable def phase (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ)*Complex.I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=Function.Periodic.qParam 1 z := by
  unfold phase Function.Periodic.qParam
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scaled (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=
      phase z^d*eulerDisk643 (Function.Periodic.qParam 1 z^d) := by
  have hp : Complex.exp ((Real.pi : ℂ)*Complex.I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=Function.Periodic.qParam 1 z^d := by
    unfold EtaProductPhase.q Function.Periodic.qParam
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  <;> rfl

private noncomputable def etaPair (d : ℕ) (z : ℂ) : ℂ :=
  ModularForm.eta ((d:ℂ)*z)*ModularForm.eta (((119*d:ℕ):ℂ)*z)

private lemma etaPair_value (d : ℕ) (z : ℂ) :
    etaPair d z=phase z^(120*d)*pairValue (Function.Periodic.qParam 1 z) d := by
  unfold etaPair pairValue
  rw [eta_scaled d,eta_scaled (119*d),show 120*d=d+119*d by omega,pow_add]
  ring

private def etaNumer {F : Type*} [CommRing F] (x y z w : F) : F :=
  numerator (y^7*w^2) (2*x*z^2*y^4*w^2) (x^2*z*y^4*w^2)
    (x^2*z^7+4*x^2*z*y^2*w^4) (2*x*z*y^5*w^2)

private lemma etaNumer_value (z : ℂ) :
    etaNumer (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) =
      (Function.Periodic.qParam 1 z)^600 *
        normalizedN (Function.Periodic.qParam 1 z)
          (pairValue (Function.Periodic.qParam 1 z) 1)
          (pairValue (Function.Periodic.qParam 1 z) 2)
          (pairValue (Function.Periodic.qParam 1 z) 4)
          (pairValue (Function.Periodic.qParam 1 z) 8) := by
  let q := Function.Periodic.qParam 1 z
  let x := pairValue q 1
  let y := pairValue q 2
  let v := pairValue q 4
  let w := pairValue q 8
  have h1 : etaPair 1 z=phase z^120*x := by simpa [x,q] using etaPair_value 1 z
  have h2 : etaPair 2 z=phase z^240*y := by simpa [y,q] using etaPair_value 2 z
  have h4 : etaPair 4 z=phase z^480*v := by simpa [v,q] using etaPair_value 4 z
  have h8 : etaPair 8 z=phase z^960*w := by simpa [w,q] using etaPair_value 8 z
  have hq : q=phase z^24 := (phase24 z).symm
  change etaNumer (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) =
    q^600*normalizedN q x y v w
  rw [etaNumer,h1,h2,h4,h8]
  have ht : (phase z^240*y)^7*(phase z^960*w)^2=q^150*(y^7*w^2) := by
    rw [hq]; ring
  have ha : 2*(phase z^120*x)*(phase z^480*v)^2*(phase z^240*y)^4*
      (phase z^960*w)^2=q^150*(2*q^15*x*v^2*y^4*w^2) := by
    rw [hq]; ring
  have hb : (phase z^120*x)^2*(phase z^480*v)*(phase z^240*y)^4*
      (phase z^960*w)^2=q^150*(x^2*v*y^4*w^2) := by
    rw [hq]; ring
  have hs : (phase z^120*x)^2*(phase z^480*v)^7+
      4*(phase z^120*x)^2*(phase z^480*v)*(phase z^240*y)^2*
        (phase z^960*w)^4=q^150*(x^2*v^7+4*q^60*x^2*v*y^2*w^4) := by
    rw [hq]; ring
  have hk : 2*(phase z^120*x)*(phase z^480*v)*(phase z^240*y)^5*
      (phase z^960*w)^2=q^150*(2*q^5*x*v*y^5*w^2) := by
    rw [hq]; ring
  rw [ht,ha,hb,hs,hk,numerator_scale,normalizedN] <;>
    rw [← pow_mul] <;> norm_num

private lemma etaD_value (z : ℂ) :
    denominatorN (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z)=
      (Function.Periodic.qParam 1 z)^600 *
        denominatorN (pairValue (Function.Periodic.qParam 1 z) 1)
          (pairValue (Function.Periodic.qParam 1 z) 2)
          (pairValue (Function.Periodic.qParam 1 z) 4)
          (pairValue (Function.Periodic.qParam 1 z) 8) := by
  simp only [denominatorN,etaPair_value]
  rw [← phase24 z]
  norm_num <;> ring


-- Multiplying the degree-119 residual by etaPair(2)^10 /
-- (etaPair(1)^4 * etaPair(4)^4) gives weight two.
private structure EtaRow where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  w : ℤ

private def erow : Fin 47 → EtaRow :=
  ![⟨-4, 10, -4, 0, 1⟩,
    ⟨-3, 7, -2, 0, -4⟩,
    ⟨-2, 7, -3, 0, -2⟩,
    ⟨-2, 4, 0, 0, 12⟩,
    ⟨-1, 4, -1, 0, 8⟩,
    ⟨0, 4, -2, 0, 3⟩,
    ⟨-2, 3, 3, -2, -2⟩,
    ⟨-2, 5, -3, 2, -8⟩,
    ⟨-1, 1, 2, 0, -16⟩,
    ⟨0, 1, 1, 0, -16⟩,
    ⟨1, 1, 0, 0, -8⟩,
    ⟨-1, 0, 5, -2, 4⟩,
    ⟨-1, 2, -1, 2, 16⟩,
    ⟨2, 1, -1, 0, -2⟩,
    ⟨0, 0, 4, -2, 2⟩,
    ⟨0, 2, -2, 2, 8⟩,
    ⟨0, -2, 4, 0, 24⟩,
    ⟨1, -2, 3, 0, 16⟩,
    ⟨2, -2, 2, 0, 12⟩,
    ⟨0, -3, 7, -2, -8⟩,
    ⟨0, -1, 1, 2, -32⟩,
    ⟨3, -2, 1, 0, 4⟩,
    ⟨1, -3, 6, -2, -4⟩,
    ⟨1, -1, 0, 2, -16⟩,
    ⟨4, -2, 0, 0, 1⟩,
    ⟨2, -3, 5, -2, -2⟩,
    ⟨2, -1, -1, 2, -8⟩,
    ⟨0, -4, 10, -4, 1⟩,
    ⟨0, 0, -2, 4, 16⟩,
    ⟨-1, 1, 4, -2, -2⟩,
    ⟨0, -2, 6, -2, 4⟩,
    ⟨1, -2, 5, -2, 2⟩,
    ⟨0, -1, 5, -2, 4⟩,
    ⟨-1, 3, -2, 2, -8⟩,
    ⟨0, 0, 0, 2, 16⟩,
    ⟨1, 0, -1, 2, 8⟩,
    ⟨0, 1, -1, 2, 16⟩,
    ⟨-2, 5, -1, 0, 4⟩,
    ⟨-1, 2, 1, 0, -8⟩,
    ⟨0, 2, 0, 0, -12⟩,
    ⟨-1, 3, 0, 0, -8⟩,
    ⟨-1, 5, -2, 0, 2⟩,
    ⟨1, 2, -1, 0, -2⟩,
    ⟨0, 3, -1, 0, -4⟩,
    ⟨1, -1, 2, 0, 8⟩,
    ⟨2, -1, 1, 0, 4⟩,
    ⟨1, 0, 1, 0, 8⟩]

private def drow : EtaRow := ⟨4,18,4,8,0⟩

private def exps (r : EtaRow) (d : ℕ) : ℤ :=
  if d=1 ∨ d=119 then r.a else if d=2 ∨ d=238 then r.b else
    if d=4 ∨ d=476 then r.c else if d=8 ∨ d=952 then r.d else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma divisors952 : (952:ℕ).divisors =
    {1,2,4,7,8,14,17,28,34,56,68,119,136,238,476,952} := by decide +kernel

private def charRoot (k : ℕ) (r : EtaRow) : ℚ :=
  (119:ℚ)^(k/2)*(2:ℚ)^(r.b+2*r.c+3*r.d)

private lemma cusp952_of_int (r : ℕ → ℤ) (c : ℕ)
    (h : 0 ≤ ∑ d ∈ (952:ℕ).divisors,
      (Nat.gcd c d : ℤ)^2 * r d * ((952 / d : ℕ) : ℤ)) :
    0 ≤ etaQuotientCuspOrder 952 c r := by
  unfold etaQuotientCuspOrder
  apply mul_nonneg
  · exact div_nonneg (etaQuotientCuspWidth_pos 952 c (by decide)).le (by norm_num)
  · have he :
        (∑ d ∈ (952:ℕ).divisors,
          (Nat.gcd c d : ℚ)^2 * (r d : ℚ) / (d : ℚ)) * 952 =
        ((∑ d ∈ (952:ℕ).divisors,
          (Nat.gcd c d : ℤ)^2 * r d * ((952 / d : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [Finset.sum_mul, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)] <;> ring
    have hq : (0 : ℚ) ≤
        ((∑ d ∈ (952:ℕ).divisors,
          (Nat.gcd c d : ℤ)^2 * r d * ((952 / d : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [← he] at hq
    linarith only [hq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem rowCriterion (i : Fin 47) :
    EtaQuotientCriterion 952 (exps (erow i)) 2 := by
  refine ⟨by decide,by decide,?_,⟨1,by norm_num⟩,?_,?_,
    ⟨charRoot 2 (erow i),?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 952 (exps (erow i)) 2).2
    rw [divisors952]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [divisors952]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [divisors952]
    fin_cases i <;> decide +kernel
  · rw [etaCharacterArgument, divisors952]
    fin_cases i <;> first
      | norm_num [Finset.prod_insert, exps, erow, charRoot] <;> done
      | decide +kernel
  · have h : ∀ c ∈ (952:ℕ).divisors,
        0 ≤ ∑ d ∈ (952:ℕ).divisors,
          (Nat.gcd c d : ℤ)^2 * exps (erow i) d * ((952 / d : ℕ) : ℤ) := by
      rw [divisors952]
      fin_cases i <;> decide +kernel
    intro c hc
    exact cusp952_of_int (exps (erow i)) c (h c hc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem dCriterion : EtaQuotientCriterion 952 (exps drow) 34 := by
  refine ⟨by decide,by decide,?_,⟨17,by norm_num⟩,?_,?_,
    ⟨charRoot 34 drow,?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 952 (exps drow) 34).2
    rw [divisors952]
    decide +kernel
  · unfold etaInfinityNumerator
    rw [divisors952]
    decide +kernel
  · unfold etaZeroNumerator
    rw [divisors952]
    decide +kernel
  · rw [etaCharacterArgument, divisors952]
    first
    | norm_num [Finset.prod_insert, exps, drow, charRoot] <;> done
    | decide +kernel
  · intro c _
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d _
    unfold exps
    split_ifs <;> norm_num [drow]

private noncomputable def pairMon (r : EtaRow) (a b c d : ℂ) : ℂ :=
  a^r.a*b^r.b*c^r.c*d^r.d

private lemma eta_row (r : EtaRow) (z : ℂ) :
    etaQuotient 952 (exps r) z =
      pairMon r (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) := by
  unfold etaQuotient pairMon etaPair
  rw [divisors952]
  norm_num [Finset.prod_insert,exps,mul_zpow] <;> ac_rfl

private lemma eta_drow (z : ℂ) :
    etaQuotient 952 (exps drow) z =
      denominatorN (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) := by
  rw [eta_row]
  norm_num [pairMon,drow,denominatorN]

private noncomputable def clearedMon (r : EtaRow) (a b c d : ℂ) : ℂ :=
  a^(r.a+4).toNat*b^(r.b+18).toNat*c^(r.c+4).toNat*d^(r.d+8).toNat

private lemma zpow_clear (a : ℂ) (ha : a ≠ 0) (r : ℤ) (n : ℕ)
    (h : 0 ≤ r+(n:ℤ)) : a^r*a^n=a^(r+(n:ℤ)).toNat := by
  calc
    a^r*a^n = a^(r+(n:ℤ)) := by rw [zpow_add₀ ha,zpow_natCast]
    _ = a^((r+(n:ℤ)).toNat : ℕ) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg h]

set_option maxHeartbeats 80000000 in
private lemma row_clear (i : Fin 47) (a b c d : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    pairMon (erow i) a b c d*denominatorN a b c d=
      clearedMon (erow i) a b c d := by
  have h1 : 0 ≤ (erow i).a+4 := by fin_cases i <;> decide
  have h2 : 0 ≤ (erow i).b+18 := by fin_cases i <;> decide
  have h3 : 0 ≤ (erow i).c+4 := by fin_cases i <;> decide
  have h4 : 0 ≤ (erow i).d+8 := by fin_cases i <;> decide
  unfold pairMon denominatorN clearedMon
  calc
    _ = (a^(erow i).a*a^4)*(b^(erow i).b*b^18)*
        (c^(erow i).c*c^4)*(d^(erow i).d*d^8) := by ring
    _ = _ := by
      rw [zpow_clear a ha _ 4 (by simpa using h1),
        zpow_clear b hb _ 18 (by simpa using h2),
        zpow_clear c hc _ 4 (by simpa using h3),
        zpow_clear d hd _ 8 (by simpa using h4)] <;> first
        | rfl
        | norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma cleared_sum (a b c d : ℂ) :
    (∑ i : Fin 47, ((erow i).w:ℂ)*clearedMon (erow i) a b c d)=
      etaNumer a b c d := by
  norm_num [Fin.sum_univ_succ,erow,clearedMon,etaNumer,numerator]
  <;> first
    | (norm_num [Int.toNat] <;> ring <;> done)
    | (simp only [show (2:ℤ).toNat = (2:ℕ) by rfl,
          show (3:ℤ).toNat = (3:ℕ) by rfl,
          show (4:ℤ).toNat = (4:ℕ) by rfl,
          show (5:ℤ).toNat = (5:ℕ) by rfl,
          show (6:ℤ).toNat = (6:ℕ) by rfl,
          show (7:ℤ).toNat = (7:ℕ) by rfl,
          show (8:ℤ).toNat = (8:ℕ) by rfl,
          show (9:ℤ).toNat = (9:ℕ) by rfl,
          show (10:ℤ).toNat = (10:ℕ) by rfl,
          show (11:ℤ).toNat = (11:ℕ) by rfl,
          show (12:ℤ).toNat = (12:ℕ) by rfl,
          show (14:ℤ).toNat = (14:ℕ) by rfl,
          show (15:ℤ).toNat = (15:ℕ) by rfl,
          show (16:ℤ).toNat = (16:ℕ) by rfl,
          show (17:ℤ).toNat = (17:ℕ) by rfl,
          show (18:ℤ).toNat = (18:ℕ) by rfl,
          show (19:ℤ).toNat = (19:ℕ) by rfl,
          show (20:ℤ).toNat = (20:ℕ) by rfl,
          show (21:ℤ).toNat = (21:ℕ) by rfl,
          show (22:ℤ).toNat = (22:ℕ) by rfl,
          show (23:ℤ).toNat = (23:ℕ) by rfl,
          show (25:ℤ).toNat = (25:ℕ) by rfl,
          show (28:ℤ).toNat = (28:ℕ) by rfl] <;> ring)

private lemma etaPair_ne (d : ℕ) (hd : 0 < d) (τ : ℍ) : etaPair d (τ:ℂ) ≠ 0 := by
  have h (n : ℕ) (hn : 0 < n) : (n:ℂ)*(τ:ℂ) ∈ upperHalfPlaneSet := by
    change 0 < ((n:ℂ)*(τ:ℂ)).im
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    simpa [Complex.mul_im] using mul_pos hnR τ.im_pos
  exact mul_ne_zero (ModularForm.eta_ne_zero (h d hd))
    (ModularForm.eta_ne_zero (h (119*d) (Nat.mul_pos (by decide) hd)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem etaNumer_zero (τ : ℍ) :
    etaNumer (etaPair 1 (τ:ℂ)) (etaPair 2 (τ:ℂ))
      (etaPair 4 (τ:ℂ)) (etaPair 8 (τ:ℂ))=0 := by
  classical
  choose F hF using fun i : Fin 47 =>
    etaQuotientModularCriterion 952 (exps (erow i)) 2 (rowCriterion i)
  obtain ⟨D,hD⟩ := etaQuotientModularCriterion 952 (exps drow) 34 dCriterion
  let G : ModularForm (Gamma0Real 952) 2 :=
    ∑ i : Fin 47, ((erow i).w:ℂ) • F i
  have hGD (z : ℍ) : (G.mul D) z =
      etaNumer (etaPair 1 (z:ℂ)) (etaPair 2 (z:ℂ))
        (etaPair 4 (z:ℂ)) (etaPair 8 (z:ℂ)) := by
    change G z*D z=_
    rw [hD,eta_drow]
    have hG : G z=∑ i : Fin 47, ((erow i).w:ℂ)*
        pairMon (erow i) (etaPair 1 (z:ℂ)) (etaPair 2 (z:ℂ))
          (etaPair 4 (z:ℂ)) (etaPair 8 (z:ℂ)) := by
      let evalZ : ModularForm (Gamma0Real 952) 2 →+ ℂ :=
        { toFun := fun f => f z
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change evalZ (∑ i : Fin 47, ((erow i).w:ℂ) • F i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change ((erow i).w:ℂ) * F i z = _
      rw [hF i z, eta_row]
    rw [hG,Finset.sum_mul]
    simp_rw [mul_assoc,row_clear _ _ _ _ _
      (etaPair_ne 1 (by decide) z) (etaPair_ne 2 (by decide) z)
      (etaPair_ne 4 (by decide) z) (etaPair_ne 8 (by decide) z)]
    exact cleared_sum _ _ _ _
  have hp := gamma0_one_mem_strictPeriods 952
  have hDexp : UpperHalfPlane.qExpansion 1 D =
      (PowerSeries.X:PowerSeries ℂ)^600*Dps ℂ := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := D)
      (c := fun m : ℕ => ((PowerSeries.X : PowerSeries ℂ)^600 * Dps ℂ).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro z
    rw [hD z,eta_drow,etaD_value]
    have hz : ‖Function.Periodic.qParam 1 (z:ℂ)‖<1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos
    simpa only [Realizes, smul_eq_mul] using r_mul (r_X _ 600) (r_D _ hz)
  have hGDexp : UpperHalfPlane.qExpansion 1 (G.mul D) =
      (PowerSeries.X:PowerSeries ℂ)^600*Nps ℂ := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := G.mul D)
      (c := fun m : ℕ => ((PowerSeries.X : PowerSeries ℂ)^600 * Nps ℂ).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro z
    rw [hGD z,etaNumer_value]
    have hz : ‖Function.Periodic.qParam 1 (z:ℂ)‖<1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos
    simpa only [Realizes, smul_eq_mul] using r_mul (r_X _ 600) (r_N _ hz)
  have hm := ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp G D
  rw [hGDexp,hDexp] at hm
  have hc : (PowerSeries.X:PowerSeries ℂ)^600*Nps ℂ =
      PowerSeries.X^600*(UpperHalfPlane.qExpansion 1 G*Dps ℂ) := by
    rw [hm]; ring
  have hN : Nps ℂ=UpperHalfPlane.qExpansion 1 G*Dps ℂ :=
    mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hc
  have hoD : (Dps ℂ).order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [Dps_zero_coeff]; norm_num)
  have ho : (Nps ℂ).order=(UpperHalfPlane.qExpansion 1 G).order := by
    rw [hN,PowerSeries.order_mul,hoD,add_zero]
  have horder : (289:ℕ∞) ≤ (Nps ℂ).order :=
    PowerSeries.nat_le_order (Nps ℂ) (289 : ℕ)
      (fun n hn => Nps_zero n (Nat.le_of_lt_succ hn))
  have hG0 : G=0 := by
    apply sturm_theorem 952 2 (by decide)
    intro n hn
    have hb : SturmBound 952 2=288 := by
      have hpr : Nat.primeFactors 952 = {2,7,17} := by
        first
        | decide +kernel
        | rw [show (952:ℕ)=2*(2*(2*(7*17))) by decide,
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.Prime.primeFactors (by decide : Nat.Prime 2),
            Nat.Prime.primeFactors (by decide : Nat.Prime 7),
            Nat.Prime.primeFactors (by decide : Nat.Prime 17)] <;> decide +kernel
      norm_num [SturmBound, Gamma0_index, gamma0Rad, hpr, Finset.prod_insert]
    rw [hb] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [← ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<289 by omega)) horder
  rw [← hGD τ]
  change G τ * D τ = 0
  rw [hG0] <;> change (0 : ℂ) * D τ = 0 <;> exact zero_mul _

private theorem normalized_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    normalizedN q (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)=0 := by
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hτ : Function.Periodic.qParam 1 (τ:ℂ)=q :=
    Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := etaNumer_zero τ
  rw [etaNumer_value,hτ] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hq0)


open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic (poch_cast)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants

private noncomputable abbrev E (q : ℝ) : ℝ := qPochR q q

private lemma powlt (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : q^n < 1 := pow_lt_one₀ h0.le h1 hn

private lemma Epos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E q :=
  qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

private lemma realPoch_eq (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q=qPochR a q := by
  have h := congrArg Complex.re (poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma theta_euler (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q=E (q^2)^5/(E q^2*E (q^4)^2) ∧
    thetaTwo q=2*q^((1:ℝ)/4)*E (q^4)^2/E (q^2) ∧
    thetaFour q=E q^2/E (q^2) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have h20 : 0 < q^2 := pow_pos h0 _
  have h21 := powlt q h0 h1 2 (by decide)
  have hq2 : |q^2|<1 := by simpa [abs_of_pos h20] using h21
  have he1 := Epos q h0 h1
  have he2 := Epos (q^2) h20 h21
  have he4 := Epos (q^4) (pow_pos h0 _) (powlt q h0 h1 4 (by decide))
  have hv : qPochR q (q^2)=E q/E (q^2) :=
    (eq_div_iff he2.ne').2 (qPochR_self_even_odd q hq).symm
  have hw : qPochR (-(q^2)) (q^2)=E (q^4)/E (q^2) := by
    apply (eq_div_iff he2.ne').2
    simpa only [show (q^2)^2=q^4 by ring] using qPochR_neg_mul_self (q^2) hq2
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change E (-q)*E q*E (q^4)=E (q^2)^3 at hthree
  change E (-q)=qPochR (-q) (q^2)*E (q^2) at hn
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2)=E (q^2)^2/(E q*E (q^4)) := by
    apply (eq_div_iff (mul_ne_zero he1.ne' he4.ne')).2
    apply mul_right_cancel₀ he2.ne'
    linear_combination hthree
  refine ⟨?_,?_,?_⟩
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq _ _ hq2,hu]
    change E (q^2)*(E (q^2)^2/(E q*E (q^4)))^2=_
    field_simp [he1.ne',he4.ne'] <;> ring
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq _ _ hq2,hw]
    change 2*q^((1:ℝ)/4)*E (q^2)*(E (q^4)/E (q^2))^2=_
    field_simp [he2.ne'] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq _ _ hq2,hv]
    change E (q^2)*(E q/E (q^2))^2=_
    field_simp [he2.ne'] <;> ring

private noncomputable def pairReal (q : ℝ) (d : ℕ) : ℝ :=
  E (q^d)*E ((q^119)^d)

private lemma pairReal_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : 0 < pairReal q d := by
  unfold pairReal
  exact mul_pos (Epos _ (pow_pos h0 _) (powlt q h0 h1 d hd))
    (Epos _ (pow_pos (pow_pos h0 119) d)
      (powlt _ (pow_pos h0 119) (powlt q h0 h1 119 (by decide)) d hd))

private lemma Ecast (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (E x:ℂ)=eulerDisk643 (x:ℂ) := by
  rw [show E x=qPochR x x from rfl,poch_cast x x (by simpa [abs_of_pos h0] using h1)]
  unfold qPochhammerInfinity eulerDisk643
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private lemma pair_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : (pairReal q d:ℂ)=pairValue (q:ℂ) d := by
  unfold pairReal pairValue
  rw [Complex.ofReal_mul,Ecast _ (pow_pos h0 _) (powlt q h0 h1 d hd),
    Ecast _ (pow_pos (pow_pos h0 119) d)
      (powlt _ (pow_pos h0 119) (powlt q h0 h1 119 (by decide)) d hd)]
  push_cast <;> rw [← pow_mul]

private noncomputable def ZT (q : ℝ) := thetaThree q*thetaThree (q^119)
private noncomputable def XT (q : ℝ) := thetaTwo q*thetaTwo (q^119)
private noncomputable def YT (q : ℝ) := thetaFour q*thetaFour (q^119)
private noncomputable def TT (q : ℝ) := ZT (q^2)+XT (q^2)

private lemma theta_pairs (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := pairReal q 1
    let y := pairReal q 2
    let z := pairReal q 4
    ZT q=y^5/(x^2*z^2) ∧ XT q=4*q^30*z^2/y ∧ YT q=x^2/y := by
  dsimp only
  have h1190 : 0 < q^119 := pow_pos h0 _
  have h1191 := powlt q h0 h1 119 (by decide)
  obtain ⟨h3,h2,h4⟩ := theta_euler q h0 h1
  obtain ⟨h3',h2',h4'⟩ := theta_euler (q^119) h1190 h1191
  have hroot : q^((1:ℝ)/4)*(q^119)^((1:ℝ)/4)=q^30 := by
    have h : (q^119)^((1:ℝ)/4)=q^((119:ℝ)/4) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]
      congr 1 <;> norm_num
    rw [h,← Real.rpow_add h0,
      show (1:ℝ)/4+119/4=((30:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have e1 := Epos q h0 h1
  have e2 := Epos (q^2) (pow_pos h0 _) (powlt q h0 h1 2 (by decide))
  have e4 := Epos (q^4) (pow_pos h0 _) (powlt q h0 h1 4 (by decide))
  have f1 := Epos (q^119) h1190 h1191
  have f2 := Epos ((q^119)^2) (pow_pos h1190 _) (powlt _ h1190 h1191 2 (by decide))
  have f4 := Epos ((q^119)^4) (pow_pos h1190 _) (powlt _ h1190 h1191 4 (by decide))
  refine ⟨?_,?_,?_⟩
  · unfold ZT pairReal
    rw [h3,h3']
    simp only [pow_one]
    field_simp [e1.ne',e4.ne',f1.ne',f4.ne'] <;> ring
  · unfold XT pairReal
    rw [h2,h2']
    calc
      _ = 4*(q^((1:ℝ)/4)*(q^119)^((1:ℝ)/4))*
        (E (q^4)*E ((q^119)^4))^2/(E (q^2)*E ((q^119)^2)) := by
          field_simp [e2.ne',f2.ne'] <;> ring
      _ = _ := by rw [hroot]
  · unfold YT pairReal
    rw [h4,h4']
    simp only [pow_one]
    field_simp [e2.ne',f2.ne'] <;> ring

private lemma pair_square (q : ℝ) (d : ℕ) :
    pairReal (q^2) d=pairReal q (2*d) := by
  unfold pairReal
  rw [pow_mul q 2 d,show (q^2)^119=(q^119)^2 by ring,pow_mul (q^119) 2 d]

private lemma theta_sum (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ZT q^2+XT q^2+YT q^2=2*TT q^2 := by
  have h1190 : 0 < q^119 := pow_pos h0 _
  have h1191 := powlt q h0 h1 119 (by decide)
  obtain ⟨h3,h4,h2⟩ := theta_duplication q h0 h1
  obtain ⟨h3',h4',h2'⟩ := theta_duplication (q^119) h1190 h1191
  rw [show (q^119)^2=(q^2)^119 by ring] at h3' h4' h2'
  unfold ZT XT YT TT
  simp only [ZT,XT,mul_pow,h3,h4,h2,h3',h4',h2']
  ring

private lemma positive_square_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by
  have hh : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (add_pos ha hb).ne')

private lemma positive_cube_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a^3=b^3) : a=b := by
  have hh : (a-b)*(a^2+a*b+b^2)=0 := by linear_combination h
  have hp : 0 < a^2+a*b+b^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')

private lemma K_sqrt (a : ℝ) (ha : 0 ≤ a) :
    completeEllipticK (Real.sqrt a)=K a := by
  simp only [completeEllipticK,K,Real.sq_sqrt ha]

private lemma nome_eq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ellipticNome (Real.sqrt a)=nome a := by
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha]
  rw [ellipticNome,hc,K_sqrt a ha,K_sqrt (1-a) (sub_nonneg.mpr ha1)]
  unfold ratioNome nome
  congr 1
  ring

private lemma param_theta (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let q := nome a
    0 < q ∧ q < 1 ∧
      a = (thetaTwo q/thetaThree q)^4 ∧
      1-a = (thetaFour q/thetaThree q)^4 := by
  dsimp only
  have hk0 := Real.sqrt_pos.mpr ha
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha.le ha1
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [nome_eq a ha.le ha1.le] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha.le).symm
      _ = _ := by rw [h.2.2.1]; unfold thetaModulus; ring
  · have hc := h.2.2.2.1
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl at hc
    rw [Real.sq_sqrt ha.le] at hc
    calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [hc]; unfold thetaComplement; ring


private lemma eighth_fourth (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

private theorem degree119 (a b : ℝ) (hdeg : Degree 119 a b) :
    (P a b^2-Q a b)^2=Q a b*rp (R a b) (1/3)*(P a b-rp (R a b) (1/3)) := by
  obtain ⟨ha,ha1,hb,hb1,hn⟩ := hdeg
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac⟩ := param_theta a ha ha1
  obtain ⟨_,_,hbb,hbc⟩ := param_theta b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  rw [hn] at hbb hbc
  change a=(thetaTwo q/thetaThree q)^4 at haa
  change 1-a=(thetaFour q/thetaThree q)^4 at hac
  change b=(thetaTwo (q^119)/thetaThree (q^119))^4 at hbb
  change 1-b=(thetaFour (q^119)/thetaThree (q^119))^4 at hbc
  have h1190 : 0 < q^119 := pow_pos hq0 _
  have h1191 := powlt q hq0 hq1 119 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hu2,hu3,hu4⟩ := theta_constants_pos (q^119) h1190 h1191
  have hZ0 : 0 < ZT q := mul_pos ht3 hu3
  have hX0 : 0 < XT q := mul_pos ht2 hu2
  have hY0 : 0 < YT q := mul_pos ht4 hu4
  have hab : a*b=(XT q/ZT q)^4 := by
    rw [haa,hbb]
    unfold XT ZT
    field_simp [ht3.ne',hu3.ne'] <;> ring
  have hcomp : (1-a)*(1-b)=(YT q/ZT q)^4 := by
    rw [hac,hbc]
    unfold YT ZT
    field_simp [ht3.ne',hu3.ne'] <;> ring
  have hA2 : A a b^2=XT q/ZT q := by
    unfold A rp
    rw [hab]
    exact eighth_fourth _ (div_pos hX0 hZ0)
  have hB2 : B a b^2=YT q/ZT q := by
    unfold B rp
    rw [hcomp]
    exact eighth_fourth _ (div_pos hY0 hZ0)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b=A a b*B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hsa : Real.sqrt (a*b)=(XT q/ZT q)^2 := by
    rw [hab,show (XT q/ZT q)^4=((XT q/ZT q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b))=(YT q/ZT q)^2 := by
    rw [hcomp,show (YT q/ZT q)^4=((YT q/ZT q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b^2=(1+(XT q/ZT q)^2+(YT q/ZT q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le,hsa,hsb]
  have hSrel : 2*ZT q^2*S a b^2=ZT q^2+XT q^2+YT q^2 := by
    rw [hSsq]
    field_simp [hZ0.ne'] <;> ring
  have h20 : 0 < q^2 := pow_pos hq0 _
  have h21 := powlt q hq0 hq1 2 (by decide)
  obtain ⟨h22,h23,_⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨h1192,h1193,_⟩ := theta_constants_pos ((q^2)^119)
    (pow_pos h20 _) (powlt _ h20 h21 119 (by decide))
  have hT0 : 0 < TT q := add_pos (mul_pos h23 h1193) (mul_pos h22 h1192)
  have hST : ZT q*S a b=TT q := by
    apply positive_square_eq (mul_pos hZ0 hS0) hT0
    rw [mul_pow]
    linear_combination (1/2:ℝ)*hSrel+(1/2:ℝ)*theta_sum q hq0 hq1
  let x := pairReal q 1
  let y := pairReal q 2
  let z := pairReal q 4
  let w := pairReal q 8
  have hx : 0 < x := pairReal_pos q hq0 hq1 1 (by decide)
  have hy : 0 < y := pairReal_pos q hq0 hq1 2 (by decide)
  have hz : 0 < z := pairReal_pos q hq0 hq1 4 (by decide)
  have hw : 0 < w := pairReal_pos q hq0 hq1 8 (by decide)
  obtain ⟨hZ,hX,hY⟩ := theta_pairs q hq0 hq1
  change ZT q=y^5/(x^2*z^2) at hZ
  change XT q=4*q^30*z^2/y at hX
  change YT q=x^2/y at hY
  have hA : A a b=2*q^15*x*z^2/y^3 := by
    apply positive_square_eq hA0 (by positivity)
    rw [hA2,hX,hZ]
    field_simp [hx.ne',hy.ne',hz.ne'] <;> ring
  have hB : B a b=x^2*z/y^3 := by
    apply positive_square_eq hB0 (by positivity)
    rw [hB2,hY,hZ]
    field_simp [hx.ne',hy.ne',hz.ne'] <;> ring
  obtain ⟨hZ2,hX2,_⟩ := theta_pairs (q^2) h20 h21
  rw [pair_square q 1,pair_square q 2,pair_square q 4] at hZ2
  rw [pair_square q 2,pair_square q 4] at hX2
  change ZT (q^2)=z^5/(y^2*w^2) at hZ2
  change XT (q^2)=4*(q^2)^30*w^2/z at hX2
  have hS : S a b=x^2*z^7/(y^7*w^2)+4*q^60*x^2*z*w^2/y^5 := by
    calc
      S a b=TT q/ZT q := (eq_div_iff hZ0.ne').2 (by simpa only [mul_comm] using hST)
      _ = _ := by
        unfold TT
        rw [hZ,hZ2,hX2]
        field_simp [hx.ne',hy.ne',hz.ne',hw.ne'] <;> ring
  have hR0 : 0 < R a b := by
    unfold R
    rw [hC]
    positivity
  have hroot3 : (rp (R a b) (1/3))^3=R a b := by
    unfold rp
    simpa only [Real.rpow_eq_pow,one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 3) hR0.le (by decide))
  have htar3 : (2*q^5*x*z/y^2)^3=R a b := by
    unfold R
    rw [hC,hA,hB]
    field_simp [hy.ne'] <;> ring
  have hK : rp (R a b) (1/3)=2*q^5*x*z/y^2 :=
    positive_cube_eq (Real.rpow_pos_of_pos hR0 _) (by positivity)
      (hroot3.trans htar3.symm)
  have hqC : ‖(q:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] using hq1
  have hqC0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hc := normalized_zero (q:ℂ) hqC hqC0
  rw [← pair_cast q hq0 hq1 1 (by decide),← pair_cast q hq0 hq1 2 (by decide),
    ← pair_cast q hq0 hq1 4 (by decide),← pair_cast q hq0 hq1 8 (by decide)] at hc
  have hN : normalizedN q x y z w=0 := by
    change normalizedN q (pairReal q 1) (pairReal q 2) (pairReal q 4) (pairReal q 8)=0
    unfold normalizedN numerator at hc ⊢
    dsimp only at hc ⊢
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zero, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow] using hc
  let t := y^7*w^2
  have ht : 0 < t := by dsimp [t]; positivity
  have hna : 2*q^15*x*z^2*y^4*w^2=A a b*t := by
    rw [hA]
    dsimp [t]
    field_simp [hy.ne'] <;> ring
  have hnb : x^2*z*y^4*w^2=B a b*t := by
    rw [hB]
    dsimp [t]
    field_simp [hy.ne'] <;> ring
  have hns : x^2*z^7+4*q^60*x^2*z*y^2*w^4=S a b*t := by
    rw [hS]
    dsimp [t]
    field_simp [hy.ne',hw.ne'] <;> ring
  have hnk : 2*q^5*x*z*y^5*w^2=rp (R a b) (1/3)*t := by
    rw [hK]
    dsimp [t]
    field_simp [hy.ne'] <;> ring
  change numerator t _ _ _ _=0 at hN
  rw [hna,hnb,hns,hnk] at hN
  have hf : numerator t (A a b*t) (B a b*t) (S a b*t)
      (rp (R a b) (1/3)*t)=
      t^4*((P a b^2-Q a b)^2-Q a b*rp (R a b) (1/3)*
        (P a b-rp (R a b) (1/3))) := by
    unfold numerator P Q
    rw [hC]
    ring
  rw [hf] at hN
  exact sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero _ ht.ne'))


/-- Entry 17.4.6: `e17406` holds for all parameters. -/
theorem entry_17_4_6 (a b:ℝ) : RNotes.PartI.Chapter17.e17406 a b := by
  exact degree119 a b

end RNotes.PartI.Chapter17.Entry_17_4_6


