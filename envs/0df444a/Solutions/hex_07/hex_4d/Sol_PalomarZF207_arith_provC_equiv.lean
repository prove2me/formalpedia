-- Prove2me | solution 1 for PalomarZF207.arith_provC_equiv
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T17:12:06.289362+00:00
-- url     : https://prove2.me/submissions/5284e847-8948-43d4-853d-0f5c2c37b847

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_02.hex_64.Thm_PalomarZF207_zf_beta_coding

open PalomarZF207 PalomarZF207History PalomarZF207Calc PalomarZF207Internal PalomarZF207ChiGate

namespace ArithProvCEquivProof

/-! ### Part 1: Closedness of `provCBox φ` -/

theorem bound_fNot {p n} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
theorem bound_fIff {p q n} (hp : Bound p n) (hq : Bound q n) : Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
theorem bound_fEmpty {a n} (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
theorem bound_fSucc {a b n} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
theorem bound_fPair {a b p n} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n := by
  simp [fPair, fIff, Bound]; omega
theorem bound_fOrderedPair {a b p n} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOrderedPair a b p) n :=
  ⟨bound_fPair (by omega) (by omega) (by omega),
   ⟨bound_fPair (by omega) (by omega) (by omega), bound_fPair (by omega) (by omega) (by omega)⟩⟩
theorem bound_fAt {f x y n} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n :=
  ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩
theorem bound_fFunctionOn {f d n} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n :=
  ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
    ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩⟩⟩
theorem bound_fInductive {a n} (ha : a < n) : Bound (fInductive a) n :=
  ⟨⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨bound_fSucc (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fOmega {w n} (hw : w < n) : Bound (fOmega w) n :=
  ⟨bound_fInductive hw, ⟨bound_fInductive (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fNatObject {x n} (hx : x < n) : Bound (fNatObject x) n :=
  ⟨bound_fOmega (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fAdd {a b c n} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
   bound_fFunctionOn (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
     bound_fAt (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩⟩
theorem bound_fMul {a b c n} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
   bound_fFunctionOn (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
     bound_fAt (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩⟩
theorem bound_fNum (k : Nat) {a n : Nat} (ha : a < n) : Bound (fNum k a) n := by
  induction k generalizing a n with
  | zero => exact bound_fEmpty ha
  | succ k ih => exact ⟨ih (by omega), bound_fSucc (by omega) (by omega)⟩
theorem bound_fBeta {c d i x n} (hc : c < n) (hd : d < n) (hi : i < n) (hx : x < n) : Bound (fBeta c d i x) n :=
  ⟨bound_fNatObject hc, bound_fNatObject hd, bound_fNatObject hi, bound_fNatObject hx,
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fCantor {a b z n} (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hz,
   bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega),
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcIc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
theorem bound_fCalcMc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩
theorem bound_fCalcUc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcEc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fNum 3 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcNc {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcNc b r) n :=
  ⟨bound_fNum 1 (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
theorem bound_fCalcGateG {a b c r n} (ha : a < n) (hb : b < n) (hc : c < n) (hr : r < n) : Bound (fCalcGateG a b c r) n :=
  ⟨bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
theorem bound_fCalcAxiom {r n} (hr : r < n) : Bound (fCalcAxiom r) n :=
  ⟨bound_fEmpty hr,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fNatObject (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcEc (by omega) (by omega) (by omega),
    bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
    bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩,
   ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fNot ⟨by omega, by omega⟩, bound_fNot ⟨by omega, by omega⟩,
    bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcGateG (by omega) (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩⟩

theorem bound_fArithProvC1Var : Bound fArithProvC1Var 1 :=
  ⟨bound_fNatObject (by omega),
   bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
   bound_fNatObject (by omega), bound_fSucc (by omega) (by omega),
   bound_fBeta (by omega) (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega),
    bound_fBeta (by omega) (by omega) (by omega) (by omega),
    ⟨bound_fCalcAxiom (by omega),
     ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      bound_fBeta (by omega) (by omega) (by omega) (by omega),
      bound_fBeta (by omega) (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega)⟩,
     ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega),
      bound_fBeta (by omega) (by omega) (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega)⟩⟩⟩⟩

theorem closed_provCBox (φ : Formula) : Closed (provCBox φ) :=
  ⟨bound_fNum _ (by omega), bound_fArithProvC1Var⟩

/-! ### Part 2: Semantic Equivalence of `fArithProvC1Var` with `InternalProvC` -/

section EvalEquiv

variable {V : Type} (E : V → V → Prop)

theorem eval_fEmpty {a : Nat} {s : Nat → V} : eval E (fEmpty a) s ↔ PalomarZF207History.Empty E (s a) := by
  simp [fEmpty, fNot, eval, pushValue, PalomarZF207History.Empty]

theorem eval_fSucc {a b : Nat} {s : Nat → V} : eval E (fSucc a b) s ↔ Succ E (s a) (s b) := by
  simp [fSucc, fIff, eval, pushValue, Succ, iff_iff_implies_and_implies]

theorem eval_fPair {a b p : Nat} {s : Nat → V} : eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) := by
  simp [fPair, fIff, eval, pushValue, Pair, iff_iff_implies_and_implies]

theorem eval_fOrderedPair {a b p : Nat} {s : Nat → V} :
    eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  simp [fOrderedPair, eval, eval_fPair, pushValue, OrderedPair]

theorem eval_fAt {f x y : Nat} {s : Nat → V} : eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) := by
  simp [fAt, eval, eval_fOrderedPair, pushValue, At]

theorem eval_fFunctionOn {f d : Nat} {s : Nat → V} :
    eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  simp [fFunctionOn, eval, eval_fAt, eval_fOrderedPair, pushValue, FunctionOn]

theorem eval_fInductive {a : Nat} {s : Nat → V} : eval E (fInductive a) s ↔ Inductive E (s a) := by
  simp [fInductive, eval, eval_fEmpty, eval_fSucc, pushValue, Inductive]

theorem eval_fOmega {w : Nat} {s : Nat → V} : eval E (fOmega w) s ↔ Omega E (s w) := by
  simp [fOmega, eval, eval_fInductive, pushValue, Omega]

theorem eval_fNatObject {x : Nat} {s : Nat → V} : eval E (fNatObject x) s ↔ NatObject E (s x) := by
  simp [fNatObject, eval, eval_fOmega, pushValue, NatObject]

theorem eval_fAdd {a b c : Nat} {s : Nat → V} : eval E (fAdd a b c) s ↔ PalomarZF207History.Add E (s a) (s b) (s c) := by
  simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue, PalomarZF207History.Add]

theorem eval_fMul {a b c : Nat} {s : Nat → V} : eval E (fMul a b c) s ↔ PalomarZF207History.Mul E (s a) (s b) (s c) := by
  simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, eval_fAdd, pushValue, PalomarZF207History.Mul]

theorem eval_fNum (k : Nat) {a : Nat} {s : Nat → V} : eval E (fNum k a) s ↔ Numeral E k (s a) := by
  induction k generalizing a s with
  | zero => exact eval_fEmpty E
  | succ k ih => simp [fNum, eval, ih, eval_fSucc, pushValue, Numeral]

def BetaSem (c d i x : V) : Prop :=
  NatObject E c ∧ NatObject E d ∧ NatObject E i ∧ NatObject E x ∧
  ∃ si sid m q qm, Succ E i si ∧ PalomarZF207History.Mul E si d sid ∧ Succ E sid m ∧
    PalomarZF207History.Mul E q m qm ∧ PalomarZF207History.Add E qm x c ∧ E x m

theorem eval_fBeta {c d i x : Nat} {s : Nat → V} :
    eval E (fBeta c d i x) s ↔ BetaSem E (s c) (s d) (s i) (s x) := by
  simp only [fBeta, eval, eval_fNatObject, eval_fSucc, eval_fMul, eval_fAdd, pushValue, BetaSem]

theorem eval_fCantor {a b z : Nat} {s : Nat → V} : eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  simp only [fCantor, eval, eval_fNatObject, eval_fNum, eval_fAdd, eval_fSucc, eval_fMul, pushValue, Cantor]
  constructor
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, h2, hadd, hsuc, hmul1, hmul2, hmul3, htot⟩
    exact ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tz, h2, hadd, hsuc, hmul1, hmul2, hmul3, htot, rfl⟩
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tot, h2, hadd, hsuc, hmul1, hmul2, hmul3, htot, rfl⟩
    exact ⟨ha, hb, hz, two, sum, next, prod, tb, tz, h2, hadd, hsuc, hmul1, hmul2, hmul3, htot⟩

theorem eval_fCalcIc {a b r : Nat} {s : Nat → V} : eval E (fCalcIc a b r) s ↔ CalcIc E (s a) (s b) (s r) := by
  simp [fCalcIc, eval, eval_fCantor, eval_fNum, eval_fMul, pushValue, CalcIc]

theorem eval_fCalcMc {a b r : Nat} {s : Nat → V} : eval E (fCalcMc a b r) s ↔ CalcMc E (s a) (s b) (s r) := by
  simp [fCalcMc, eval, eval_fCalcIc, eval_fSucc, pushValue, CalcMc]

theorem eval_fCalcUc {a b r : Nat} {s : Nat → V} : eval E (fCalcUc a b r) s ↔ CalcUc E (s a) (s b) (s r) := by
  simp [fCalcUc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcUc]

theorem eval_fCalcEc {a b r : Nat} {s : Nat → V} : eval E (fCalcEc a b r) s ↔ CalcEc E (s a) (s b) (s r) := by
  simp [fCalcEc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcEc]

theorem eval_fCalcNc {b r : Nat} {s : Nat → V} : eval E (fCalcNc b r) s ↔ CalcNc E (s b) (s r) := by
  simp [fCalcNc, eval, eval_fNum, eval_fCalcIc, pushValue, CalcNc]

theorem eval_fCalcRho8 {r : Nat} {s : Nat → V} : eval E (fCalcRho8 r) s ↔ ∃ a b c u, CalcRho8 E a b c u (s r) := by
  simp [fCalcRho8, eval, eval_fNatObject, eval_fCalcIc, pushValue, CalcRho8]

theorem eval_fCalcHead1 {r : Nat} {s : Nat → V} : eval E (fCalcHead1 r) s ↔ ∃ x y, CalcHead1 E x y (s r) := by
  simp [fCalcHead1, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcNc, eval_fCalcIc, pushValue, CalcHead1]

theorem eval_fCalcHead2 {r : Nat} {s : Nat → V} : eval E (fCalcHead2 r) s ↔ ∃ x y z, CalcHead2 E x y z (s r) := by
  simp [fCalcHead2, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcIc, pushValue, CalcHead2]

theorem eval_fCalcHead3 {r : Nat} {s : Nat → V} : eval E (fCalcHead3 r) s ↔ ∃ x y z, CalcHead3 E x y z (s r) := by
  simp [fCalcHead3, eval, eval_fNatObject, eval_fCalcMc, eval_fCalcEc, eval_fCalcIc, pushValue, CalcHead3]

theorem eval_fCalcHead4 {r : Nat} {s : Nat → V} : eval E (fCalcHead4 r) s ↔ ∃ x y z, CalcHead4 E x y z (s r) := by
  simp [fCalcHead4, eval, eval_fNatObject, eval_fCalcMc, eval_fCalcEc, eval_fCalcIc, pushValue, CalcHead4]

theorem eval_fCalcHead5 {r : Nat} {s : Nat → V} : eval E (fCalcHead5 r) s ↔ ∃ x y, CalcHead5 E x y (s r) := by
  simp [fCalcHead5, eval, eval_fNatObject, eval_fCalcEc, eval_fCalcNc, eval_fCalcUc, pushValue, CalcHead5]

theorem eval_fCalcHead6 {r : Nat} {s : Nat → V} : eval E (fCalcHead6 r) s ↔ ∃ x y z, CalcHead6 E x y z (s r) := by
  simp [fCalcHead6, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcIc, pushValue, CalcHead6]

theorem eval_fCalcGateG {a b c r : Nat} {s : Nat → V}
    (ha : NatObject E (s a)) (hb : NatObject E (s b)) (hc : NatObject E (s c)) :
    eval E (fCalcGateG a b c r) s ↔ CalcGateG E (s a) (s b) (s c) (s r) := by
  simp only [fCalcGateG, eval, eval_fCalcMc, eval_fCalcIc, eval_fCalcUc, eval_fCalcNc, pushValue, CalcGateG]
  constructor
  · rintro ⟨m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    exact ⟨ha, hb, hc, m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  · rintro ⟨_, _, _, m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    exact ⟨m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

theorem eval_fCalcGateF {r : Nat} {s : Nat → V} : eval E (fCalcGateF r) s ↔ ∃ a b c, CalcGateF E a b c (s r) := by
  simp only [fCalcGateF, eval, eval_fNatObject, fNot, eval_fCalcEc, eval_fCalcUc, eval_fCalcIc, eval_fCalcMc, eval_fCalcNc, pushValue, CalcGateF]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hca, hcb, e1, ue1, d, m1, um1, v, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hg := (eval_fCalcGateG E (a := 12) (b := 11) (c := 10) (r := 3)
      (s := pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s a) b) c) e1) ue1) d) m1) um1) v) g) q) iq) idq)
      ha hb hc).mp h7
    exact ⟨a, b, c, ha, hb, hc, hca, hcb, e1, ue1, d, m1, um1, v, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, hg, h8, h9, h10, h11⟩
  · rintro ⟨a, b, c, ha, hb, hc, hca, hcb, e1, ue1, d, m1, um1, v, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, hg, h8, h9, h10, h11⟩
    have h7 := (eval_fCalcGateG E (a := 12) (b := 11) (c := 10) (r := 3)
      (s := pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s a) b) c) e1) ue1) d) m1) um1) v) g) q) iq) idq)
      ha hb hc).mpr hg
    exact ⟨a, b, c, ha, hb, hc, hca, hcb, e1, ue1, d, m1, um1, v, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem eval_fCalcAxiom {r : Nat} {s : Nat → V} : eval E (fCalcAxiom r) s ↔ CalcAxiom E (s r) := by
  simp only [fCalcAxiom, eval, eval_fEmpty, eval_fCalcRho8, eval_fCalcHead1, eval_fCalcHead2,
    eval_fCalcHead3, eval_fCalcHead4, eval_fCalcHead5, eval_fCalcHead6, eval_fCalcGateF, CalcAxiom]

end EvalEquiv

/-! ### Part 3: Minimal Standard ZF Numeral Arithmetic & `omega_mem_trans` -/

section MinimalZF

variable {V : Type} (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)

private noncomputable def dummyV {V : Type} (hNE : Nonempty V) : V := Classical.choice hNE
private noncomputable def baseS {V : Type} (hNE : Nonempty V) : Nat → V := fun _ => dummyV hNE

include E hNE hM

theorem zf_ext {a b : V} (h : ∀ z, E z a ↔ E z b) : a = b :=
  hM fixedExt (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (baseS hNE) a b
    (fun z hz => (h z).mp hz) (fun z hz => (h z).mpr hz)

theorem zf_empty_exists : ∃ e : V, Empty E e :=
  hM fixedEmpty (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (baseS hNE)

theorem zf_pair_exists (a b : V) : ∃ p : V, Pair E a b p := by
  rcases hM fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (baseS hNE) a b with ⟨p, hp⟩
  exact ⟨p, fun z => ⟨(hp z).1, (hp z).2⟩⟩

theorem zf_union_exists (a : V) : ∃ u : V, ∀ z, E z u ↔ ∃ w, E w a ∧ E z w := by
  rcases hM fixedUnion (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (baseS hNE) a with ⟨u, hu⟩
  exact ⟨u, fun z => ⟨(hu z).1, (hu z).2⟩⟩

theorem zf_foundation {a : V} (hne : ∃ x, E x a) : ∃ m, E m a ∧ ∀ y, E y m → ¬ E y a :=
  hM fixedFoundation (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) (baseS hNE) a hne

theorem zf_omega_exists : ∃ w : V, Omega E w := by
  rcases hM fixedOmega (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) (baseS hNE) with ⟨w, hw⟩
  exact ⟨w, (eval_fOmega E).mp hw⟩

theorem zf_not_cycle2 (a b : V) : ¬ (E a b ∧ E b a) := by
  rintro ⟨hab, hba⟩
  rcases zf_pair_exists E hNE hM a b with ⟨p, hp⟩
  rcases zf_foundation E hNE hM ⟨a, (hp a).mpr (Or.inl rfl)⟩ with ⟨m, hm, hmin⟩
  rcases (hp m).mp hm with rfl | rfl
  · exact hmin b hba ((hp b).mpr (Or.inr rfl))
  · exact hmin a hab ((hp a).mpr (Or.inl rfl))

theorem empty_unique {a b : V} (ha : Empty E a) (hb : Empty E b) : a = b :=
  zf_ext E hNE hM (fun z => ⟨fun h => False.elim (ha z h), fun h => False.elim (hb z h)⟩)

theorem pair_unique {a b p q : V} (hp : Pair E a b p) (hq : Pair E a b q) : p = q :=
  zf_ext E hNE hM (fun z => (hp z).trans (hq z).symm)

theorem succ_exists (a : V) : ∃ b : V, Succ E a b := by
  rcases zf_pair_exists E hNE hM a a with ⟨sa, hsa⟩
  rcases zf_pair_exists E hNE hM a sa with ⟨p, hp⟩
  rcases zf_union_exists E hNE hM p with ⟨b, hb⟩
  refine ⟨b, fun x => ?_⟩
  rw [hb x]
  constructor
  · rintro ⟨w, hw, hxw⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact Or.inl hxw
    · rcases (hsa x).mp hxw with rfl | rfl <;> exact Or.inr rfl
  · rintro (hxa | hxa)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hxa⟩
    · subst hxa; exact ⟨sa, (hp sa).mpr (Or.inr rfl), (hsa x).mpr (Or.inl rfl)⟩

theorem succ_unique {a b c : V} (hb : Succ E a b) (hc : Succ E a c) : b = c :=
  zf_ext E hNE hM (fun z => (hb z).trans (hc z).symm)

theorem succ_inj {a b c : V} (ha : Succ E a c) (hb : Succ E b c) : a = b := by
  have hab : E a b ∨ a = b := (hb a).mp ((ha a).mpr (Or.inr rfl))
  have hba : E b a ∨ b = a := (ha b).mp ((hb b).mpr (Or.inr rfl))
  rcases hab with h1 | rfl
  · rcases hba with h2 | rfl
    · exact False.elim (zf_not_cycle2 E hNE hM a b ⟨h1, h2⟩)
    · rfl
  · rfl

theorem orderedPair_exists (a b : V) : ∃ p : V, OrderedPair E a b p := by
  rcases zf_pair_exists E hNE hM a a with ⟨s1, hs1⟩
  rcases zf_pair_exists E hNE hM a b with ⟨s2, hs2⟩
  rcases zf_pair_exists E hNE hM s1 s2 with ⟨p, hp⟩
  exact ⟨p, s1, s2, hs1, hs2, hp⟩

theorem orderedPair_inj {a b c d p : V}
    (h1 : OrderedPair E a b p) (h2 : OrderedPair E c d p) : a = c ∧ b = d := by
  rcases h1 with ⟨s1, s2, hs1, hs2, hp1⟩
  rcases h2 with ⟨t1, t2, ht1, ht2, hp2⟩
  have hs1_in : s1 = t1 ∨ s1 = t2 := (hp2 s1).mp ((hp1 s1).mpr (Or.inl rfl))
  have ha_eq_c : a = c := by
    rcases hs1_in with rfl | rfl
    · rcases (ht1 a).mp ((hs1 a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · have hc_eq_a : c = a := by
        rcases (hs1 c).mp ((ht2 c).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
      exact hc_eq_a.symm
  subst ha_eq_c
  have ht1_s1 : t1 = s1 := pair_unique E hNE hM ht1 hs1
  rw [ht1_s1] at ht1 hp2
  refine ⟨rfl, ?_⟩
  by_cases hba : b = a
  · subst hba
    have hs2_s1 : s2 = s1 := pair_unique E hNE hM hs2 hs1
    rw [hs2_s1] at hs2 hp1
    have ht2_in : t2 = s1 := by
      rcases (hp1 t2).mp ((hp2 t2).mpr (Or.inr rfl)) with h | h <;> exact h
    rw [ht2_in] at ht2
    rcases (hs1 d).mp ((ht2 d).mpr (Or.inr rfl)) with rfl | rfl <;> rfl
  · have hs2_ne : s2 ≠ s1 := by
      intro heq; rw [heq] at hs2
      rcases (hs1 b).mp ((hs2 b).mpr (Or.inr rfl)) with h | h <;> exact hba h
    have hs2_t2 : s2 = t2 := by
      rcases (hp2 s2).mp ((hp1 s2).mpr (Or.inr rfl)) with h | h
      · exact False.elim (hs2_ne h)
      · exact h
    rw [hs2_t2] at hs2
    rcases (ht2 b).mp ((hs2 b).mpr (Or.inr rfl)) with rfl | rfl
    · exact False.elim (hba rfl)
    · rfl

theorem omega_unique {w1 w2 : V} (h1 : Omega E w1) (h2 : Omega E w2) : w1 = w2 :=
  zf_ext E hNE hM (fun z => ⟨h1.2 w2 h2.1 z, h2.2 w1 h1.1 z⟩)

noncomputable def emptyObj : V := Classical.choose (zf_empty_exists E hNE hM)
theorem emptyObj_spec : Empty E (emptyObj E hNE hM) := Classical.choose_spec (zf_empty_exists E hNE hM)

noncomputable def succObj (a : V) : V := Classical.choose (succ_exists E hNE hM a)
theorem succObj_spec (a : V) : Succ E a (succObj E hNE hM a) := Classical.choose_spec (succ_exists E hNE hM a)

noncomputable def omegaObj : V := Classical.choose (zf_omega_exists E hNE hM)
theorem omegaObj_spec : Omega E (omegaObj E hNE hM) := Classical.choose_spec (zf_omega_exists E hNE hM)

noncomputable def natObj : Nat → V
  | 0 => emptyObj E hNE hM
  | k + 1 => succObj E hNE hM (natObj k)

theorem natObj_mem_omega (n : Nat) : E (natObj E hNE hM n) (omegaObj E hNE hM) := by
  induction n with
  | zero =>
    dsimp only [natObj]
    rcases (omegaObj_spec E hNE hM).1.1 with ⟨e, he, hew⟩
    have := empty_unique E hNE hM he (emptyObj_spec E hNE hM)
    rwa [← this]
  | succ k ih =>
    dsimp only [natObj]
    rcases (omegaObj_spec E hNE hM).1.2 _ ih with ⟨y, hy, hyw⟩
    have := succ_unique E hNE hM hy (succObj_spec E hNE hM _)
    rwa [← this]

theorem natObj_natObj (n : Nat) : NatObject E (natObj E hNE hM n) :=
  ⟨omegaObj E hNE hM, omegaObj_spec E hNE hM, natObj_mem_omega E hNE hM n⟩

theorem numeral_iff_natObj (n : Nat) {x : V} : Numeral E n x ↔ x = natObj E hNE hM n := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h; exact empty_unique E hNE hM h (emptyObj_spec E hNE hM)
    · intro h; rw [h]; exact emptyObj_spec E hNE hM
  | succ k ih =>
    constructor
    · rintro ⟨y, hy, hs⟩
      rw [ih.mp hy] at hs
      exact succ_unique E hNE hM hs (succObj_spec E hNE hM _)
    · intro h
      exact ⟨natObj E hNE hM k, ih.mpr rfl, h ▸ succObj_spec E hNE hM _⟩

theorem mem_natObj_iff (n : Nat) {x : V} : E x (natObj E hNE hM n) ↔ ∃ k < n, x = natObj E hNE hM k := by
  induction n with
  | zero =>
    constructor
    · intro h; exact False.elim (emptyObj_spec E hNE hM x h)
    · rintro ⟨k, hk, _⟩; omega
  | succ m ih =>
    rw [natObj, succObj_spec E hNE hM]
    constructor
    · rintro (h | rfl)
      · rcases ih.mp h with ⟨k, hk, rfl⟩; exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl (ih.mpr ⟨k, hlt, rfl⟩)
      · exact Or.inr rfl

theorem natObj_inj {m n : Nat} (h : natObj E hNE hM m = natObj E hNE hM n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      have hk : E (natObj E hNE hM k) (natObj E hNE hM (k + 1)) := (succObj_spec E hNE hM _ _).mpr (Or.inr rfl)
      rw [← h] at hk
      exact False.elim (emptyObj_spec E hNE hM _ hk)
  | succ m ih =>
    cases n with
    | zero =>
      have hm : E (natObj E hNE hM m) (natObj E hNE hM (m + 1)) := (succObj_spec E hNE hM _ _).mpr (Or.inr rfl)
      rw [h] at hm
      exact False.elim (emptyObj_spec E hNE hM _ hm)
    | succ k =>
      have hk : Succ E (natObj E hNE hM k) (natObj E hNE hM (m + 1)) := by
        rw [h]; exact succObj_spec E hNE hM (natObj E hNE hM k)
      exact congrArg Nat.succ (ih (succ_inj E hNE hM (succObj_spec E hNE hM _) hk))

theorem omega_mem_trans : ∀ w, NatObject E w → ∀ u v, E u v → E v w → E u w := by
  let body : Formula := .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))
  have hb : Bound body 1 := ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  have hax := hM (separationSchema 0 body) (Or.inr (Or.inl ⟨0, body, hb, rfl⟩)) (baseS hNE)
  rcases hax (omegaObj E hNE hM) with ⟨S, hS⟩
  have hS_iff : ∀ x, E x S ↔ E x (omegaObj E hNE hM) ∧ ∀ v, E v x → ∀ u, E u v → E u x := by
    intro x
    have hSx := hS x
    simp only [sourceIff, eval, rename, lift, sepIndex, pushValue, body] at hSx
    exact ⟨hSx.1, hSx.2⟩
  have hInd : Inductive E S := by
    refine ⟨⟨emptyObj E hNE hM, emptyObj_spec E hNE hM, (hS_iff _).mpr ⟨natObj_mem_omega E hNE hM 0, fun v hv => False.elim (emptyObj_spec E hNE hM v hv)⟩⟩, ?_⟩
    intro x hx
    rcases (hS_iff x).mp hx with ⟨hxw, hxt⟩
    refine ⟨succObj E hNE hM x, succObj_spec E hNE hM x, (hS_iff _).mpr ⟨?_, ?_⟩⟩
    · rcases (omegaObj_spec E hNE hM).1.2 x hxw with ⟨y, hy, hyw⟩
      have := succ_unique E hNE hM hy (succObj_spec E hNE hM x)
      rwa [← this]
    · intro v hv u hu
      rcases (succObj_spec E hNE hM x v).mp hv with hvx | hvx
      · exact (succObj_spec E hNE hM x u).mpr (Or.inl (hxt v hvx u hu))
      · subst hvx; exact (succObj_spec E hNE hM v u).mpr (Or.inl hu)
  intro w hw u v huv hvw
  rcases hw with ⟨ω, hω, hwω⟩
  have hωeq := omega_unique E hNE hM hω (omegaObj_spec E hNE hM)
  rw [hωeq] at hwω
  exact ((hS_iff w).mp ((omegaObj_spec E hNE hM).2 S hInd w hwω)).2 v hvw u huv

theorem eval_fArithProvC1Var {s : Nat → V} :
    eval E fArithProvC1Var s ↔ InternalProvC E (s 0) := by
  constructor
  · intro h
    simp only [fArithProvC1Var, eval, eval_fNatObject, eval_fSucc, eval_fBeta, eval_fCalcAxiom, eval_fCalcIc, eval_fCalcUc, pushValue] at h
    rcases h with ⟨htgt_nat, len, c, d, last, hlen, hc, hd, hlast_nat, hsucc, hbeta_last, hsteps⟩
    obtain ⟨f, hf, hfat⟩ := (zf_beta_coding.1 V E hNE hM len hlen).1 c d hc hd
    have hfatB : ∀ i x, E i len → (At E f i x ↔ BetaSem E c d i x) := fun i x hi =>
      (hfat i x hi).trans (eval_fBeta E)
    have hlast_lt : E last len := (hsucc last).mpr (Or.inr rfl)
    have hlen_ne : ¬ PalomarZF207History.Empty E len := fun hem => hem last hlast_lt
    have hf_last : At E f last (s 0) := (hfatB last (s 0) hlast_lt).mpr hbeta_last
    refine ⟨len, f, last, ⟨hlen, hlen_ne, hf, ?_, ?_⟩, hsucc, hf_last⟩
    · intro i x hi hix
      exact ((hfatB i x hi).mp hix).2.2.2.1
    · intro i x hi hix
      rcases hsteps i hi with ⟨x', _, hbx', hstep⟩
      have hix' : At E f i x' := (hfatB i x' hi).mpr hbx'
      obtain ⟨u, _, huniq⟩ := hf.1 i hi
      have hxx' : x = x' := (huniq x hix).trans (huniq x' hix').symm
      subst hxx'
      rcases hstep with hax | ⟨j, k, a, imp, hji, hki, hbj, hbk, hic⟩ | ⟨j, a, b, hji, ha, hbj, huc⟩
      · exact Or.inl hax
      · have hjlen := omega_mem_trans E hNE hM len hlen j i hji hi
        have hklen := omega_mem_trans E hNE hM len hlen k i hki hi
        exact Or.inr (Or.inl ⟨j, k, a, imp, hji, hki,
          (hfatB j a hjlen).mpr hbj, hic, (hfatB k imp hklen).mpr hbk⟩)
      · have hjlen := omega_mem_trans E hNE hM len hlen j i hji hi
        exact Or.inr (Or.inr ⟨j, a, b, hji, ha, (hfatB j b hjlen).mpr hbj, huc⟩)
  · rintro ⟨len, f, last, ⟨hlen, _, hf, hnat, hsteps⟩, hsucc, hf_last⟩
    obtain ⟨c, d, hc, hd, hcd⟩ := (zf_beta_coding.1 V E hNE hM len hlen).2 f hf hnat
    have hcdB : ∀ i x, E i len → (At E f i x ↔ BetaSem E c d i x) := fun i x hi =>
      (hcd i x hi).trans (eval_fBeta E)
    have hlast_lt : E last len := (hsucc last).mpr (Or.inr rfl)
    have htgt_nat : NatObject E (s 0) := hnat last (s 0) hlast_lt hf_last
    have hlast_nat : NatObject E last := ((hcdB last (s 0) hlast_lt).mp hf_last).2.2.1
    simp only [fArithProvC1Var, eval, eval_fNatObject, eval_fSucc, eval_fBeta, eval_fCalcAxiom, eval_fCalcIc, eval_fCalcUc, pushValue]
    refine ⟨htgt_nat, len, c, d, last, hlen, hc, hd, hlast_nat, hsucc,
      (hcdB last (s 0) hlast_lt).mp hf_last, ?_⟩
    intro i hi
    obtain ⟨x, hix, _⟩ := hf.1 i hi
    refine ⟨x, hnat i x hi hix, (hcdB i x hi).mp hix, ?_⟩
    rcases hsteps i x hi hix with hax | ⟨j, k, a, imp, hji, hki, hfj, hic, hfk⟩ | ⟨j, a, b, hji, ha, hfj, huc⟩
    · exact Or.inl hax
    · have hjlen := omega_mem_trans E hNE hM len hlen j i hji hi
      have hklen := omega_mem_trans E hNE hM len hlen k i hki hi
      exact Or.inr (Or.inl ⟨j, k, a, imp, hji, hki,
        (hcdB j a hjlen).mp hfj, (hcdB k imp hklen).mp hfk, hic⟩)
    · have hjlen := omega_mem_trans E hNE hM len hlen j i hji hi
      exact Or.inr (Or.inr ⟨j, a, b, hji, ha, (hcdB j b hjlen).mp hfj, huc⟩)

theorem functionOn_empty : FunctionOn E (emptyObj E hNE hM) (natObj E hNE hM 0) :=
  ⟨fun x hx => False.elim (emptyObj_spec E hNE hM x hx),
   fun p hp => False.elim (emptyObj_spec E hNE hM p hp)⟩

theorem functionOn_extend {n : Nat} {f : V} (hf : FunctionOn E f (natObj E hNE hM n)) (y : V) :
    ∃ f' : V, FunctionOn E f' (natObj E hNE hM (n + 1)) ∧
      At E f' (natObj E hNE hM n) y ∧
      ∀ k < n, ∀ z, At E f' (natObj E hNE hM k) z ↔ At E f (natObj E hNE hM k) z := by
  rcases orderedPair_exists E hNE hM (natObj E hNE hM n) y with ⟨p0, hp0⟩
  rcases zf_pair_exists E hNE hM p0 p0 with ⟨sp0, hsp0⟩
  rcases zf_pair_exists E hNE hM f sp0 with ⟨u0, hu0⟩
  rcases zf_union_exists E hNE hM u0 with ⟨f', hf'⟩
  have hmem : ∀ q, E q f' ↔ E q f ∨ q = p0 := by
    intro q; rw [hf' q]
    constructor
    · rintro ⟨w, hw, hqw⟩
      rcases (hu0 w).mp hw with rfl | rfl
      · exact Or.inl hqw
      · rcases (hsp0 q).mp hqw with rfl | rfl <;> exact Or.inr rfl
    · rintro (hqf | hq)
      · exact ⟨f, (hu0 f).mpr (Or.inl rfl), hqf⟩
      · subst hq; exact ⟨sp0, (hu0 sp0).mpr (Or.inr rfl), (hsp0 q).mpr (Or.inl rfl)⟩
  have hat_n : ∀ z, At E f' (natObj E hNE hM n) z ↔ z = y := by
    intro z
    constructor
    · rintro ⟨q, hqf', hqop⟩
      rcases (hmem q).mp hqf' with hqf | rfl
      · rcases hf.2 q hqf with ⟨x, _, hxd, hxop⟩
        have hx_eq := (orderedPair_inj E hNE hM hqop hxop).1
        rw [← hx_eq] at hxd
        rcases (mem_natObj_iff E hNE hM n).mp hxd with ⟨k, hkn, heq⟩
        have := natObj_inj E hNE hM heq; omega
      · exact (orderedPair_inj E hNE hM hqop hp0).2
    · rintro rfl; exact ⟨p0, (hmem p0).mpr (Or.inr rfl), hp0⟩
  have hat_lt : ∀ k < n, ∀ z, At E f' (natObj E hNE hM k) z ↔ At E f (natObj E hNE hM k) z := by
    intro k hk z
    constructor
    · rintro ⟨q, hqf', hqop⟩
      rcases (hmem q).mp hqf' with hqf | rfl
      · exact ⟨q, hqf, hqop⟩
      · have hkn := natObj_inj E hNE hM (orderedPair_inj E hNE hM hqop hp0).1; omega
    · rintro ⟨q, hqf, hqop⟩; exact ⟨q, (hmem q).mpr (Or.inl hqf), hqop⟩
  refine ⟨f', ⟨?_, ?_⟩, (hat_n y).mpr rfl, hat_lt⟩
  · intro x hx
    rcases (mem_natObj_iff E hNE hM (n + 1)).mp hx with ⟨k, hkn, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · rcases hf.1 _ ((mem_natObj_iff E hNE hM n).mpr ⟨k, hlt, rfl⟩) with ⟨v, hv, huniq⟩
      exact ⟨v, (hat_lt k hlt v).mpr hv, fun v' hv' => huniq v' ((hat_lt k hlt v').mp hv')⟩
    · exact ⟨y, (hat_n y).mpr rfl, fun v' hv' => (hat_n v').mp hv'⟩
  · intro q hqf'
    rcases (hmem q).mp hqf' with hqf | rfl
    · rcases hf.2 q hqf with ⟨x, v, hxd, hqop⟩
      exact ⟨x, v, (succObj_spec E hNE hM _ _).mpr (Or.inl hxd), hqop⟩
    · exact ⟨natObj E hNE hM n, y, (succObj_spec E hNE hM _ _).mpr (Or.inr rfl), hp0⟩

theorem add_natObj (m n : Nat) : Add E (natObj E hNE hM m) (natObj E hNE hM n) (natObj E hNE hM (m + n)) := by
  have hbuild : ∀ k : Nat, ∃ f : V, FunctionOn E f (natObj E hNE hM (k + 1)) ∧
      ∀ j ≤ k, At E f (natObj E hNE hM j) (natObj E hNE hM (m + j)) := by
    intro k
    induction k with
    | zero =>
      rcases functionOn_extend E hNE hM (functionOn_empty E hNE hM) (natObj E hNE hM m) with ⟨f, hf, hat, _⟩
      exact ⟨f, hf, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact hat⟩
    | succ k ih =>
      rcases ih with ⟨f, hf, hval⟩
      rcases functionOn_extend E hNE hM hf (natObj E hNE hM (m + (k + 1))) with ⟨f', hf', hat, hlt⟩
      refine ⟨f', hf', fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hltj | rfl
      · exact (hlt j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj))
      · exact hat
  rcases hbuild n with ⟨f, hf, hval⟩
  refine ⟨natObj_natObj E hNE hM m, natObj_natObj E hNE hM n, natObj_natObj E hNE hM (m + n),
    emptyObj E hNE hM, natObj E hNE hM (n + 1), f,
    emptyObj_spec E hNE hM, succObj_spec E hNE hM _, hf,
    hval 0 (Nat.zero_le n), hval n (Nat.le_refl n), ?_, ?_⟩
  · intro i x hi hix
    rcases (mem_natObj_iff E hNE hM (n + 1)).mp hi with ⟨j, hjn, rfl⟩
    rcases hf.1 _ hi with ⟨u, _, huniq⟩
    have hx := (huniq x hix).trans (huniq _ (hval j (Nat.le_of_lt_succ hjn))).symm
    exact hx ▸ natObj_natObj E hNE hM (m + j)
  · intro i hi
    rcases (mem_natObj_iff E hNE hM n).mp hi with ⟨j, hjn, rfl⟩
    exact ⟨natObj E hNE hM (j + 1), natObj E hNE hM (m + j), natObj E hNE hM (m + j + 1),
      succObj_spec E hNE hM _, hval j (Nat.le_of_lt hjn), hval (j + 1) hjn, succObj_spec E hNE hM _⟩

theorem mul_natObj (m n : Nat) : Mul E (natObj E hNE hM m) (natObj E hNE hM n) (natObj E hNE hM (m * n)) := by
  have hbuild : ∀ k : Nat, ∃ f : V, FunctionOn E f (natObj E hNE hM (k + 1)) ∧
      ∀ j ≤ k, At E f (natObj E hNE hM j) (natObj E hNE hM (m * j)) := by
    intro k
    induction k with
    | zero =>
      rcases functionOn_extend E hNE hM (functionOn_empty E hNE hM) (natObj E hNE hM 0) with ⟨f, hf, hat, _⟩
      exact ⟨f, hf, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact hat⟩
    | succ k ih =>
      rcases ih with ⟨f, hf, hval⟩
      rcases functionOn_extend E hNE hM hf (natObj E hNE hM (m * (k + 1))) with ⟨f', hf', hat, hlt⟩
      refine ⟨f', hf', fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hltj | rfl
      · exact (hlt j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj))
      · exact hat
  rcases hbuild n with ⟨f, hf, hval⟩
  refine ⟨natObj_natObj E hNE hM m, natObj_natObj E hNE hM n, natObj_natObj E hNE hM (m * n),
    emptyObj E hNE hM, natObj E hNE hM (n + 1), f,
    emptyObj_spec E hNE hM, succObj_spec E hNE hM _, hf,
    hval 0 (Nat.zero_le n), hval n (Nat.le_refl n), ?_, ?_⟩
  · intro i x hi hix
    rcases (mem_natObj_iff E hNE hM (n + 1)).mp hi with ⟨j, hjn, rfl⟩
    rcases hf.1 _ hi with ⟨u, _, huniq⟩
    have hx := (huniq x hix).trans (huniq _ (hval j (Nat.le_of_lt_succ hjn))).symm
    exact hx ▸ natObj_natObj E hNE hM (m * j)
  · intro i hi
    rcases (mem_natObj_iff E hNE hM n).mp hi with ⟨j, hjn, rfl⟩
    exact ⟨natObj E hNE hM (j + 1), natObj E hNE hM (m * j), natObj E hNE hM (m * j + m),
      succObj_spec E hNE hM _, hval j (Nat.le_of_lt hjn), by simpa [Nat.mul_succ] using hval (j + 1) hjn,
      add_natObj E hNE hM (m * j) m⟩

omit E hNE hM in
private theorem cantor_two_mul (m n : Nat) : 2 * cantor m n = (m + n) * (m + n + 1) + 2 * n := by
  have heven : ∀ k : Nat, k * (k + 1) % 2 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by rw [Nat.succ_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [this]; omega
  have := heven (m + n)
  unfold cantor; omega

theorem cantor_natObj (m n : Nat) : Cantor E (natObj E hNE hM m) (natObj E hNE hM n) (natObj E hNE hM (cantor m n)) :=
  ⟨natObj_natObj E hNE hM m, natObj_natObj E hNE hM n, natObj_natObj E hNE hM (cantor m n),
   natObj E hNE hM 2, natObj E hNE hM (m + n), natObj E hNE hM (m + n + 1),
   natObj E hNE hM ((m + n) * (m + n + 1)), natObj E hNE hM (2 * n),
   natObj E hNE hM (2 * cantor m n), natObj E hNE hM ((m + n) * (m + n + 1) + 2 * n),
   (numeral_iff_natObj E hNE hM 2).mpr rfl,
   add_natObj E hNE hM m n,
   succObj_spec E hNE hM _,
   mul_natObj E hNE hM (m + n) (m + n + 1),
   mul_natObj E hNE hM 2 n,
   mul_natObj E hNE hM 2 (cantor m n),
   add_natObj E hNE hM ((m + n) * (m + n + 1)) (2 * n),
   congrArg (natObj E hNE hM) (cantor_two_mul m n)⟩

theorem calcIc_natObj (a b : Nat) : CalcIc E (natObj E hNE hM a) (natObj E hNE hM b) (natObj E hNE hM (Ic a b)) :=
  ⟨natObj E hNE hM (cantor a b), natObj E hNE hM 4,
   cantor_natObj E hNE hM a b, (numeral_iff_natObj E hNE hM 4).mpr rfl, mul_natObj E hNE hM 4 (cantor a b)⟩

theorem calcMc_natObj (a b : Nat) : CalcMc E (natObj E hNE hM a) (natObj E hNE hM b) (natObj E hNE hM (Mc a b)) :=
  ⟨natObj E hNE hM (Ic a b), calcIc_natObj E hNE hM a b, succObj_spec E hNE hM _⟩

theorem calcUc_natObj (a B : Nat) : CalcUc E (natObj E hNE hM a) (natObj E hNE hM B) (natObj E hNE hM (Uc a B)) :=
  ⟨natObj E hNE hM (cantor B a), natObj E hNE hM 4, natObj E hNE hM (4 * cantor B a), natObj E hNE hM 2,
   cantor_natObj E hNE hM B a, (numeral_iff_natObj E hNE hM 4).mpr rfl,
   mul_natObj E hNE hM 4 (cantor B a), (numeral_iff_natObj E hNE hM 2).mpr rfl,
   add_natObj E hNE hM (4 * cantor B a) 2⟩

theorem calcEc_natObj (a b : Nat) : CalcEc E (natObj E hNE hM a) (natObj E hNE hM b) (natObj E hNE hM (Ec a b)) :=
  ⟨natObj E hNE hM (cantor a b), natObj E hNE hM 4, natObj E hNE hM (4 * cantor a b), natObj E hNE hM 3,
   cantor_natObj E hNE hM a b, (numeral_iff_natObj E hNE hM 4).mpr rfl,
   mul_natObj E hNE hM 4 (cantor a b), (numeral_iff_natObj E hNE hM 3).mpr rfl,
   add_natObj E hNE hM (4 * cantor a b) 3⟩

theorem calcNc_natObj (B : Nat) : CalcNc E (natObj E hNE hM B) (natObj E hNE hM (Nc B)) :=
  ⟨natObj E hNE hM 1, (numeral_iff_natObj E hNE hM 1).mpr rfl, calcIc_natObj E hNE hM B 1⟩

theorem provCB_implies_internal : ∀ n : Nat, ProvCB n → InternalProvC E (natObj E hNE hM n) := by
  intro n h
  induction h with
  | truth =>
    exact zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM 0) (Or.inl (emptyObj_spec E hNE hM))
  | @mp a b _ _ ih1 ih2 =>
    exact zf_beta_coding.2.2.1 V E hNE hM (natObj E hNE hM a) (natObj E hNE hM b) (natObj E hNE hM (Ic a b))
      (natObj_natObj E hNE hM b) (calcIc_natObj E hNE hM a b) ih1 ih2
  | @gen a B _ ih =>
    exact zf_beta_coding.2.2.2 V E hNE hM (natObj E hNE hM a) (natObj E hNE hM B) (natObj E hNE hM (Uc a B))
      (natObj_natObj E hNE hM a) (natObj_natObj E hNE hM (Uc a B)) (calcUc_natObj E hNE hM a B) ih
  | ax_rho8 a b c u hle =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    refine Or.inr (Or.inl ⟨natObj E hNE hM a, natObj E hNE hM b, natObj E hNE hM c, natObj E hNE hM u,
      natObj_natObj E hNE hM a, natObj_natObj E hNE hM b, natObj_natObj E hNE hM c, natObj_natObj E hNE hM u, ?_,
      natObj E hNE hM (Ic c u), natObj E hNE hM (Ic (Ic c u) a), natObj E hNE hM (Ic a c),
      natObj E hNE hM (Ic b c), natObj E hNE hM (Ic (Ic a c) (Ic b c)),
      calcIc_natObj E hNE hM c u, calcIc_natObj E hNE hM (Ic c u) a, calcIc_natObj E hNE hM a c,
      calcIc_natObj E hNE hM b c, calcIc_natObj E hNE hM (Ic a c) (Ic b c),
      calcIc_natObj E hNE hM (Ic (Ic c u) a) (Ic (Ic a c) (Ic b c))⟩)
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl ((mem_natObj_iff E hNE hM a).mpr ⟨u, hlt, rfl⟩)
    · exact Or.inr rfl
  | ax_h1 x y =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y,
      natObj E hNE hM (Uc y x), natObj E hNE hM (Nc (Uc y x)),
      natObj E hNE hM (Uc y (Nc (Uc y x))), natObj E hNE hM (Nc (Uc y (Nc (Uc y x)))),
      calcUc_natObj E hNE hM y x, calcNc_natObj E hNE hM (Uc y x),
      calcUc_natObj E hNE hM y (Nc (Uc y x)), calcNc_natObj E hNE hM (Uc y (Nc (Uc y x))),
      calcIc_natObj E hNE hM (Nc (Uc y (Nc (Uc y x)))) x⟩))
  | ax_h2 x y z =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y, natObj E hNE hM z,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y, natObj_natObj E hNE hM z,
      natObj E hNE hM (Uc z x), natObj E hNE hM (Uc y (Uc z x)),
      natObj E hNE hM (Uc y x), natObj E hNE hM (Uc z (Uc y x)),
      calcUc_natObj E hNE hM z x, calcUc_natObj E hNE hM y (Uc z x),
      calcUc_natObj E hNE hM y x, calcUc_natObj E hNE hM z (Uc y x),
      calcIc_natObj E hNE hM (Uc y (Uc z x)) (Uc z (Uc y x))⟩)))
  | ax_h3 x y z =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y, natObj E hNE hM z,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y, natObj_natObj E hNE hM z,
      natObj E hNE hM (Mc x y), natObj E hNE hM (Ec x z),
      natObj E hNE hM (Mc z y), natObj E hNE hM (Ic (Ec x z) (Mc z y)),
      calcMc_natObj E hNE hM x y, calcEc_natObj E hNE hM x z,
      calcMc_natObj E hNE hM z y, calcIc_natObj E hNE hM (Ec x z) (Mc z y),
      calcIc_natObj E hNE hM (Mc x y) (Ic (Ec x z) (Mc z y))⟩))))
  | ax_h4 x y z =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y, natObj E hNE hM z,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y, natObj_natObj E hNE hM z,
      natObj E hNE hM (Ec x y), natObj E hNE hM (Mc z x),
      natObj E hNE hM (Mc z y), natObj E hNE hM (Ic (Mc z x) (Mc z y)),
      calcEc_natObj E hNE hM x y, calcMc_natObj E hNE hM z x,
      calcMc_natObj E hNE hM z y, calcIc_natObj E hNE hM (Mc z x) (Mc z y),
      calcIc_natObj E hNE hM (Ec x y) (Ic (Mc z x) (Mc z y))⟩)))))
  | ax_h5 x y =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y,
      natObj E hNE hM (Ec x y), natObj E hNE hM (Nc (Ec x y)), natObj E hNE hM (Uc y (Nc (Ec x y))),
      calcEc_natObj E hNE hM x y, calcNc_natObj E hNE hM (Ec x y),
      calcUc_natObj E hNE hM y (Nc (Ec x y)), calcNc_natObj E hNE hM (Uc y (Nc (Ec x y)))⟩))))))
  | ax_h6 x y z =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨natObj E hNE hM x, natObj E hNE hM y, natObj E hNE hM z,
      natObj_natObj E hNE hM x, natObj_natObj E hNE hM y, natObj_natObj E hNE hM z,
      natObj E hNE hM (Uc y z), natObj E hNE hM (Ic z x),
      natObj E hNE hM (Uc y (Ic z x)), natObj E hNE hM (Uc y x),
      natObj E hNE hM (Ic (Uc y (Ic z x)) (Uc y x)),
      calcUc_natObj E hNE hM y z, calcIc_natObj E hNE hM z x,
      calcUc_natObj E hNE hM y (Ic z x), calcUc_natObj E hNE hM y x,
      calcIc_natObj E hNE hM (Uc y (Ic z x)) (Uc y x),
      calcIc_natObj E hNE hM (Uc y z) (Ic (Uc y (Ic z x)) (Uc y x))⟩)))))))
  | ax_gate a b c hca hcb =>
    apply zf_beta_coding.2.1 V E hNE hM _ (natObj_natObj E hNE hM _)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨natObj E hNE hM a, natObj E hNE hM b, natObj E hNE hM c,
       natObj_natObj E hNE hM a, natObj_natObj E hNE hM b, natObj_natObj E hNE hM c,
       fun heq => hca (natObj_inj E hNE hM heq), fun heq => hcb (natObj_inj E hNE hM heq),
       natObj E hNE hM (Ec a b), natObj E hNE hM (Uc c (Ec a b)), natObj E hNE hM (Ic (Ec a b) (Uc c (Ec a b))),
       natObj E hNE hM (Mc a b), natObj E hNE hM (Uc c (Mc a b)), natObj E hNE hM (Ic (Mc a b) (Uc c (Mc a b))),
       natObj E hNE hM (gateG a b c), natObj E hNE hM (Uc c (gateG a b c)),
       natObj E hNE hM (Ic (Ic (Mc a b) (Uc c (Mc a b))) (Uc c (gateG a b c))),
       natObj E hNE hM (Ic (Ic (Ec a b) (Uc c (Ec a b))) (Ic (Ic (Mc a b) (Uc c (Mc a b))) (Uc c (gateG a b c)))),
       calcEc_natObj E hNE hM a b, calcUc_natObj E hNE hM c (Ec a b), calcIc_natObj E hNE hM (Ec a b) (Uc c (Ec a b)),
       calcMc_natObj E hNE hM a b, calcUc_natObj E hNE hM c (Mc a b), calcIc_natObj E hNE hM (Mc a b) (Uc c (Mc a b)),
       ?_, calcUc_natObj E hNE hM c (gateG a b c),
       calcIc_natObj E hNE hM _ _, calcIc_natObj E hNE hM _ _, calcNc_natObj E hNE hM _⟩)))))))
    let subBA := Uc c (Ic (Mc c b) (Mc c a))
    let stepEx := Nc (Uc a (Ic c (Nc (Mc a c))))
    let stepAll := Uc a (Ic c stepEx)
    let hullBody := Nc (Uc b (Ic c (Nc (Uc b (Ic subBA stepAll)))))
    let lhs := Uc a (Ic (Mc a c) hullBody)
    let rhs := Nc (Ic c (Mc a c))
    exact ⟨natObj_natObj E hNE hM a, natObj_natObj E hNE hM b, natObj_natObj E hNE hM c,
      natObj E hNE hM (Mc c b), natObj E hNE hM (Mc c a), natObj E hNE hM (Ic (Mc c b) (Mc c a)),
      natObj E hNE hM subBA, natObj E hNE hM (Mc a c), natObj E hNE hM (Nc (Mc a c)),
      natObj E hNE hM (Ic c (Nc (Mc a c))), natObj E hNE hM (Uc a (Ic c (Nc (Mc a c)))),
      natObj E hNE hM stepEx, natObj E hNE hM (Ic c stepEx), natObj E hNE hM stepAll,
      natObj E hNE hM (Ic subBA stepAll), natObj E hNE hM (Uc b (Ic subBA stepAll)),
      natObj E hNE hM (Nc (Uc b (Ic subBA stepAll))),
      natObj E hNE hM (Ic c (Nc (Uc b (Ic subBA stepAll)))),
      natObj E hNE hM (Uc b (Ic c (Nc (Uc b (Ic subBA stepAll))))),
      natObj E hNE hM hullBody, natObj E hNE hM (Ic (Mc a c) hullBody),
      natObj E hNE hM lhs, natObj E hNE hM (Ic c (Mc a c)), natObj E hNE hM rhs,
      calcMc_natObj E hNE hM c b, calcMc_natObj E hNE hM c a, calcIc_natObj E hNE hM (Mc c b) (Mc c a),
      calcUc_natObj E hNE hM c _, calcMc_natObj E hNE hM a c, calcNc_natObj E hNE hM (Mc a c),
      calcIc_natObj E hNE hM c _, calcUc_natObj E hNE hM a _, calcNc_natObj E hNE hM _,
      calcIc_natObj E hNE hM c stepEx, calcUc_natObj E hNE hM a _,
      calcIc_natObj E hNE hM subBA stepAll, calcUc_natObj E hNE hM b _, calcNc_natObj E hNE hM _,
      calcIc_natObj E hNE hM c _, calcUc_natObj E hNE hM b _, calcNc_natObj E hNE hM _,
      calcIc_natObj E hNE hM (Mc a c) hullBody, calcUc_natObj E hNE hM a _,
      calcIc_natObj E hNE hM c (Mc a c), calcNc_natObj E hNE hM _, calcIc_natObj E hNE hM lhs rhs⟩

end MinimalZF

theorem arith_provC_equiv_aux :
    (∀ φ : Formula, Closed (provCBox φ)) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat, ∀ s : Nat → V,
      eval E (.ex (.and (numForm n) fArithProvC1Var)) s ↔
      ∃ x : V, Numeral E n x ∧ InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat,
      ProvCB n →
      ∃ x : V, Numeral E n x ∧ InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ a b : Nat,
      (∃ x : V, Numeral E (Ic a b) x ∧ InternalProvC E x) →
      (∃ y : V, Numeral E a y ∧ InternalProvC E y) →
      (∃ z : V, Numeral E b z ∧ InternalProvC E z)) := by
  refine ⟨closed_provCBox, ?_, ?_, ?_⟩
  · intro V E hNE hM n s
    simp only [eval, numForm, eval_fNum E n, eval_fArithProvC1Var E hNE hM, pushValue]
  · intro V E hNE hM n hprov
    exact ⟨natObj E hNE hM n, (numeral_iff_natObj E hNE hM n).mpr rfl, provCB_implies_internal E hNE hM n hprov⟩
  · intro V E hNE hM a b ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩
    rw [(numeral_iff_natObj E hNE hM (Ic a b)).mp hx] at hpx
    rw [(numeral_iff_natObj E hNE hM a).mp hy] at hpy
    exact ⟨natObj E hNE hM b, (numeral_iff_natObj E hNE hM b).mpr rfl,
      zf_beta_coding.2.2.1 V E hNE hM (natObj E hNE hM a) (natObj E hNE hM b) (natObj E hNE hM (Ic a b))
        (natObj_natObj E hNE hM b) (calcIc_natObj E hNE hM a b) hpx hpy⟩

end ArithProvCEquivProof

theorem solution :
    (∀ φ : Formula, Closed (PalomarZF207ChiGate.provCBox φ)) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat, ∀ s : Nat → V,
      eval E (.ex (.and (PalomarZF207ChiGate.numForm n) PalomarZF207ChiGate.fArithProvC1Var)) s ↔
      ∃ x : V, PalomarZF207History.Numeral E n x ∧ PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat,
      PalomarZF207ChiGate.ProvCB n →
      ∃ x : V, PalomarZF207History.Numeral E n x ∧ PalomarZF207ChiGate.InternalProvC E x) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ a b : Nat,
      (∃ x : V, PalomarZF207History.Numeral E (PalomarZF207Calc.Ic a b) x ∧ PalomarZF207ChiGate.InternalProvC E x) →
      (∃ y : V, PalomarZF207History.Numeral E a y ∧ PalomarZF207ChiGate.InternalProvC E y) →
      (∃ z : V, PalomarZF207History.Numeral E b z ∧ PalomarZF207ChiGate.InternalProvC E z)) :=
  ArithProvCEquivProof.arith_provC_equiv_aux
