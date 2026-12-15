-- Prove2me | Definitions.hex_ea.hex_fd.Def_NCTBatch168
-- name    : NCTBatch168
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:39:19.903595+00:00
-- url     : https://prove2.me/theorems/eafddf37-d9e6-5f8b-b859-1c0bc3f412cb
-- title:
--   Power basis representation of binary fields
-- statement:
--   A polynomial power basis represents each field element by a binary string of coefficients. The coordinate identities specify arithmetic and evaluation in the representation used by the verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/FieldCoordinates.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.QuotientField, MIPRE.Foundations.Introspection.PrefixGuardGame, MIPRE.Foundations.Introspection.ClockCost, MIPRE.Foundations.Introspection.SamplerProgram, MIPRE.Foundations.Introspection.HonestHiding.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_83.hex_b2.Def_NCTBatch156
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_1f.hex_92.Def_NCTBatch161
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_5e.hex_bd.Def_NCTBatch159
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_9f.hex_d9.Def_NCTBatch107

/- MIPRE.Foundations.SAT.QuotientField -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







section

/-!
# Binary fields represented in the polynomial power basis

Unlike an arbitrary basis of a Galois field, the power basis of `F₂[X]/(f)`
connects directly to the uniform coefficient-list programs. This is the field
representation needed for the classical PCP's arithmetic. A self-dual normal
representation and its change-of-basis algorithm remain separate constructions.
-/

noncomputable section

namespace MIPRE.SAT

open Finset LowDegree LowDegree.BinaryPolynomial Cost

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def bitOfCoeff (z : ZMod 2) : Bool := decide (z = 1)

theorem ofBool_bitOfCoeff (z : ZMod 2) : ofBool (bitOfCoeff z) = z := by
  revert z
  decide

theorem bitOfCoeff_ofBool (b : Bool) : bitOfCoeff (ofBool b) = b := by
  cases b <;> decide

section Quotient

variable (f : Polynomial (ZMod 2)) (hf : f.Monic) [Fact (Irreducible f)]

local instance : CharP (AdjoinRoot f) 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of f).injective 2

/-- A binary field with coefficient bits in the power basis of a monic irreducible
polynomial. The basis is specified, rather than chosen by abstract finite-field existence. -/
def quotientBinField : BinField f.natDegree :=
  let b : Module.Basis (Fin f.natDegree) (ZMod 2) (AdjoinRoot f) :=
    AdjoinRoot.powerBasisAux' hf
  letI : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) b.equivFun.symm.toEquiv
  { carrier := AdjoinRoot f
    instField := inferInstance
    instFintype := inferInstance
    instDecidableEq := inferInstance
    card_carrier := by
      rw [Fintype.card_congr b.equivFun.toEquiv]
      simp
    toBits := fun x => List.ofFn fun i => bitOfCoeff (b.repr x i)
    ofBits := fun l => ∑ i : Fin f.natDegree, (ofBool (l.getD i false) : ZMod 2) • b i
    length_toBits := fun _ => List.length_ofFn
    ofBits_toBits := fun x => by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (b.sum_repr x)
      congr 1
      rw [show (List.ofFn fun i => bitOfCoeff (b.repr x i)).getD (i : ℕ) false =
          bitOfCoeff (b.repr x i) from by simp, ofBool_bitOfCoeff] }

/-- Every correctly sized bit string is the canonical representation of its
decoded field element. In particular, raw equality tests are faithful. -/
theorem quotientBinField_toBits_ofBits (l : BitStr) (hlen : l.length = f.natDegree) :
    (quotientBinField f hf).toBits ((quotientBinField f hf).ofBits l) = l := by
  let b := AdjoinRoot.powerBasisAux' hf
  change (List.ofFn fun i : Fin f.natDegree =>
    bitOfCoeff (b.repr (∑ j : Fin f.natDegree, (ofBool (l.getD j false) : ZMod 2) • b j) i)) = l
  have hc (i : Fin f.natDegree) :
      b.repr (∑ j : Fin f.natDegree, (ofBool (l.getD j false) : ZMod 2) • b j) i =
        ofBool (l.getD i false) := by
    simp [Finsupp.single_apply]
  simp only [hc, bitOfCoeff_ofBool]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Correct-width coefficient decoding is evaluation at the quotient's root. -/
theorem quotientBinField_ofBits (l : BitStr) (hlen : l.length = f.natDegree) :
    (quotientBinField f hf).ofBits l = evalBits (AdjoinRoot.root f) l := by
  change (∑ i : Fin f.natDegree,
    (ofBool (l.getD i false) : ZMod 2) • (AdjoinRoot.powerBasisAux' hf) i) = _
  have hb (i : Fin f.natDegree) : (AdjoinRoot.powerBasisAux' hf) i =
      AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  simp_rw [hb, Algebra.smul_def]
  rw [← eval₂_polyOfBits (algebraMap (ZMod 2) (AdjoinRoot f))]
  simp only [polyOfBits, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  rw [hlen, ← Fin.sum_univ_eq_sum_range]
  rfl

include hf in
/-- Equality of correctly sized coefficient vectors is equivalent to equality
of their evaluations at the irreducible quotient's root. -/
theorem quotient_evalBits_eq_iff (a b : BitStr)
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    evalBits (AdjoinRoot.root f) a = evalBits (AdjoinRoot.root f) b ↔ a = b := by
  rw [← quotientBinField_ofBits f hf a ha, ← quotientBinField_ofBits f hf b hb]
  constructor
  · intro h
    have he := congrArg (quotientBinField f hf).toBits h
    simpa only [quotientBinField_toBits_ofBits f hf a ha,
      quotientBinField_toBits_ofBits f hf b hb] using he
  · intro h
    rw [h]

/-- A coefficient vector defining the lower part of the modulus satisfies the
root equation consumed by the arithmetic programs. -/
theorem quotient_root_eq (p : BitStr) (hpoly : f = polyOfBits (p ++ [true])) :
    AdjoinRoot.root f ^ p.length = evalBits (AdjoinRoot.root f) p := by
  have h : (polyOfBits (p ++ [true])).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 := by
    rw [← hpoly]
    exact AdjoinRoot.eval₂_root f
  rw [eval₂_polyOfBits, evalBits_append] at h
  simp only [evalBits_cons, evalBits_nil, ofBool, if_true, mul_zero, add_zero, mul_one] at h
  exact (CharTwo.add_eq_zero.mp h).symm

/-- The uniform XOR program implements field addition on correctly sized inputs. -/
theorem quotientBinField_add (a b : BitStr)
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    (quotientBinField f hf).ofBits (xorBitsProg (a, b)) =
      (quotientBinField f hf).ofBits a + (quotientBinField f hf).ofBits b := by
  rw [xorBitsProg_apply, quotientBinField_ofBits f hf _ (by simp [ha, hb]),
    quotientBinField_ofBits f hf a ha, quotientBinField_ofBits f hf b hb]
  exact evalBits_xor (R := AdjoinRoot f) (AdjoinRoot.root f) a b (ha.trans hb.symm)

/-- The uniform modular-multiplication program implements field multiplication. -/
theorem quotientBinField_mul (p a b : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true]))
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    (quotientBinField f hf).ofBits (mulReduceProg (p, a, b)) =
      (quotientBinField f hf).ofBits a * (quotientBinField f hf).ofBits b := by
  rw [mulReduceProg_apply, quotientBinField_ofBits f hf _
      ((length_mulReduce p a b (ha.trans hp.symm)).trans hp),
    quotientBinField_ofBits f hf a ha, quotientBinField_ofBits f hf b hb]
  exact evalBits_mulReduce (R := AdjoinRoot f) _ p a b (ha.trans hp.symm)
    (quotient_root_eq f p hpoly)

end Quotient

/-- Shoup's concrete quotient model, before transporting the degree equality. -/
def shoupFieldModel (k : ℕ) (hk : 1 ≤ k) :
    BinField (polyOfBits (shoupIrreducible (unary k))).natDegree :=
  letI : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  quotientBinField _ (shoupIrreducible_monic k hk)

/-- A field of size `2^k` in the polynomial basis supplied by Shoup's algorithm. -/
def shoupBinField (k : ℕ) (hk : 1 ≤ k) : BinField k :=
  let E := shoupFieldModel k hk
  { carrier := E.carrier
    instField := E.instField
    instFintype := E.instFintype
    instDecidableEq := E.instDecidableEq
    card_carrier := by rw [E.card_carrier, shoupIrreducible_natDegree k hk]
    toBits := E.toBits
    ofBits := E.ofBits
    length_toBits := fun a => (E.length_toBits a).trans (shoupIrreducible_natDegree k hk)
    ofBits_toBits := E.ofBits_toBits }

/-- The degree metadata does not change the quotient carrier or its arithmetic. -/
instance shoupBinField_charP (k : ℕ) (hk : 1 ≤ k) : CharP (shoupBinField k hk).carrier 2 := by
  letI : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact charP_of_injective_ringHom
    (AdjoinRoot.of (polyOfBits (shoupIrreducible (unary k)))).injective 2

/-- Canonical decoding is unchanged by the explicit degree bookkeeping. -/
theorem shoupBinField_toBits_ofBits (k : ℕ) (hk : 1 ≤ k) (l : BitStr) (hl : l.length = k) :
    (shoupBinField k hk).toBits ((shoupBinField k hk).ofBits l) = l := by
  letI : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact quotientBinField_toBits_ofBits _ (shoupIrreducible_monic k hk) l
    (hl.trans (shoupIrreducible_natDegree k hk).symm)

/-- The admissible field family with exactly the domain required by `PcpDecider.fld`. -/
def shoupAdmissibleField (k : ℕ) (hk : Odd k) : BinField k :=
  shoupBinField k (by obtain ⟨r, hr⟩ := hk; omega)

/-- The distinguished root in the explicit Shoup field carrier. -/
def shoupRoot (k : ℕ) (hk : 1 ≤ k) : (shoupBinField k hk).carrier :=
  AdjoinRoot.root (polyOfBits (shoupIrreducible (unary k)))

theorem shoupRoot_equation (k : ℕ) (hk : 1 ≤ k) :
    shoupRoot k hk ^ (shoupLowerCoeffs (unary k)).length =
      evalBits (shoupRoot k hk) (shoupLowerCoeffs (unary k)) := by
  let : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact quotient_root_eq _ _ (shoupLowerCoeffs_poly k hk).symm

/-- A canonical Shoup coefficient vector evaluates to its original field element. -/
theorem shoupRoot_eval_toBits (k : ℕ) (hk : 1 ≤ k) (a : (shoupBinField k hk).carrier) :
    evalBits (shoupRoot k hk) ((shoupBinField k hk).toBits a) = a := by
  let : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  have h := quotientBinField_ofBits _ (shoupIrreducible_monic k hk)
    ((shoupBinField k hk).toBits a)
    (((shoupBinField k hk).length_toBits a).trans (shoupIrreducible_natDegree k hk).symm)
  exact h.symm.trans ((shoupBinField k hk).ofBits_toBits a)

/-- Equality at the Shoup root is faithful on the verifier's fixed-width vectors. -/
theorem shoupRoot_eval_eq_iff (k : ℕ) (hk : 1 ≤ k) (a b : BitStr)
    (ha : a.length = k) (hb : b.length = k) :
    evalBits (shoupRoot k hk) a = evalBits (shoupRoot k hk) b ↔ a = b := by
  let : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact quotient_evalBits_eq_iff _ (shoupIrreducible_monic k hk) a b
    (ha.trans (shoupIrreducible_natDegree k hk).symm)
    (hb.trans (shoupIrreducible_natDegree k hk).symm)

/-- Compute the modulus from unary `k`, then multiply the two coefficient vectors.
This is one uniform ambient program, with a polynomial bound in its input size. -/
def shoupMulProg : PolyTimeFun (Unary × BitStr × BitStr) BitStr :=
  mulReduceProg.comp ((shoupLowerCoeffs.comp PolyTimeFun.fst).pair PolyTimeFun.snd)

/-- The uniform multiplication program runs in time polynomial in `k` on `k`-bit
operands, including construction of the modulus. -/
theorem shoupMulProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ, ∀ a b : BitStr,
    a.length = k → b.length = k →
      ∃ t ≤ R.eval k,
        shoupMulProg.code.Runs (encode (unary k, a, b))
          (encode (shoupMulProg (unary k, a, b))) t := by
  refine ⟨shoupMulProg.timeBound.comp (10 * Polynomial.X + 5), fun k a b ha hb => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupMulProg.computes (unary k, a, b)
  refine ⟨t, ht.trans ?_, hr⟩
  have hsize : esize (unary k, a, b) ≤ 10 * k + 5 := by
    have h₁ := esize_bitStr_le a
    have h₂ := esize_bitStr_le b
    simp only [esize_prod, esize_unary]
    rw [ha] at h₁
    rw [hb] at h₂
    omega
  simpa using polynomial_eval_mono shoupMulProg.timeBound hsize

/-- Correctness of the uniform field multiplication program on `k`-bit operands. -/
theorem shoupMulProg_correct (k : ℕ) (hk : 1 ≤ k) (a b : BitStr)
    (ha : a.length = k) (hb : b.length = k) :
    (shoupFieldModel k hk).ofBits (shoupMulProg (unary k, a, b)) =
      (shoupFieldModel k hk).ofBits a * (shoupFieldModel k hk).ofBits b := by
  let : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact quotientBinField_mul _ (shoupIrreducible_monic k hk) (shoupLowerCoeffs (unary k)) a b
    ((shoupLowerCoeffs_length k hk).trans (shoupIrreducible_natDegree k hk).symm)
    (shoupLowerCoeffs_poly k hk).symm (ha.trans (shoupIrreducible_natDegree k hk).symm)
    (hb.trans (shoupIrreducible_natDegree k hk).symm)

end MIPRE.SAT

end

end

/- MIPRE.Foundations.Introspection.PrefixGuardGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Adding honest prefix guards preserves completeness

Changing a predicate only on zero measurement effects preserves its value.
Applying this observation to the local prefix guards keeps the honest state,
dimension and PCC property, while guard rejection can only reduce arbitrary
strategies' success.
-/

noncomputable section
namespace MIPRE
open Classical
set_option linter.unusedSectionVars false

namespace SyncStrategy
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
  {G : SynchronousGame X A}

/-- Predicate agreement is needed only on nonzero measurement effects. -/
theorem value_copy_of_nonzero (S : SyncStrategy G) (G' : SynchronousGame X A)
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, S.P.M x a ≠ 0 → S.P.M y b ≠ 0 →
      G'.D x y a b = G.D x y a b) : (S.copy G').value = S.value := by
  rw [value_eq, value_eq]
  change (∑ x, ∑ y, ∑ a, ∑ b, G'.μ x y * (if G'.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))) =
    ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
      ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hμ]
  by_cases hx : S.P.M x a = 0
  · simp [hx]
  by_cases hy : S.P.M y b = 0
  · simp [hy]
  rw [hD x y a b hx hy]

end SyncStrategy

namespace Introspection.PrefixGuard
variable {F ι A PA P Q : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype PA] [DecidableEq PA] [Fintype Q] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (type : Q → QuestionType P ℓ)
  (G : Game Q Q (ParsedAnswer (ι → F) A PA) (ParsedAnswer (ι → F) A PA))

/-- Retain the question law and add both local prefix checks. Raw question
payloads remain available to the original predicate. -/
def game : Game Q Q (ParsedAnswer (ι → F) A PA) (ParsedAnswer (ι → F) A PA) :=
  { G with D := fun q r a b => check L (type q) a && check L (type r) b && G.D q r a b }

@[simp] theorem game_mu (q r : Q) : (game L type G).μ q r = G.μ q r := rfl

theorem game_accepts_iff (q r : Q) (a b : ParsedAnswer (ι → F) A PA) :
    (game L type G).D q r a b = true ↔
      holds L (type q) a ∧ holds L (type r) b ∧ G.D q r a b = true := by
  simp [game, and_assoc]

/-- Any strategy whose nonzero effects satisfy the guard retains its exact
value, without requiring perfection as an intermediate premise. -/
theorem copied_value (S : SyncStrategy G.doubled)
    (hS : ∀ q a, S.P.M q a ≠ 0 → holds L (type q.2) a) :
    (S.copy (game L type G).doubled).value = S.value := by
  apply S.value_copy_of_nonzero (game L type G).doubled (fun _ _ => rfl)
  intro q r a b ha hb
  have hqa := hS q a ha
  have hrb := hS r b hb
  simp [Game.doubled_D, game, check, hqa, hrb]

theorem copied_value_eq_one (S : SyncStrategy G.doubled)
    (hS : ∀ q a, S.P.M q a ≠ 0 → holds L (type q.2) a) (hv : S.value = 1) :
    (S.copy (game L type G).doubled).value = 1 :=
  (copied_value L type G S hS).trans hv

theorem copied_isPCC (S : SyncStrategy G.doubled) (hS : S.IsPCC) :
    (S.copy (game L type G).doubled).IsPCC :=
  SyncStrategy.isPCC_copy hS _ (fun _ _ => rfl)

@[simp] theorem copied_dimension (S : SyncStrategy G.doubled) :
    (S.copy (game L type G).doubled).d = S.d := rfl

end Introspection.PrefixGuard
end MIPRE

end
end

/- MIPRE.Foundations.Introspection.ClockCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform runtime bounds for the growing introspection clock

For each fixed positive exponent, clock construction runs in polynomial time
in its unary output budget, uniformly in the parameter and index. The existing
polynomial-exponent absorption lemma then gives another introspection budget.
-/

noncomputable section

namespace MIPRE.Introspection.ClockArithmetic

open Cost Polynomial

def unaryCostPoly : Polynomial ℕ :=
  (X + 2) * ((X + 1) * (4 * X + 14) + 7 * (4 * X + 1) + 8 * X + 90)

theorem esize_le_value {n M : ℕ} (h : n ≤ M) : esize n ≤ 4 * M + 1 := by
  have hs : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  exact (esize_nat_le n).trans (by omega)

theorem unaryCost_le {n M : ℕ} (h : n ≤ M) : unaryCost n ≤ unaryCostPoly.eval M := by
  have hs : Nat.size n ≤ M := (Nat.size_le.2 Nat.lt_two_pow_self).trans h
  have he := esize_le_value h
  simp only [unaryCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  unfold unaryCost
  gcongr

def mulCostPoly : Polynomial ℕ :=
  (X + 1) * ((X + 1) * (4 * X + 2 * (X * X) + 15) +
    4 * X + 4 * (X * X) + 2 * X + 41) + 2 * X + 10

theorem mulCost_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    mulCost a b ≤ mulCostPoly.eval M := by
  simp only [mulCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  unfold mulCost
  gcongr

def clockCostPoly (k : ℕ) : Polynomial ℕ :=
  unaryCostPoly + unaryCostPoly + (4 * X + 1) + (4 * X + 1) + 2 * X + 2 * X + 20 +
    mulCostPoly + 2 * (X * X) + 4 + powerBound k +
    (X + 2) * (4 * X + 20) + unaryCostPoly + 5 + (4 * X + 1) + (4 * X + 1) + 3

theorem clock_arguments_le {k lam n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    lam ≤ ansBound k lam n ∧ n ≤ ansBound k lam n ∧
      lam * n + 1 ≤ ansBound k lam n ∧ (lam * n + 1) ^ k ≤ ansBound k lam n := by
  have hm : lam * n + 1 ≤ (lam * n + 1) ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ lam * n + 1) hk
  have hq : (lam * n + 1) ^ k ≤ ansBound k lam n := Nat.lt_two_pow_self.le
  have hlam : lam ≤ lam * n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left lam hn
  have hnn : n ≤ lam * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hl
  exact ⟨(by omega : lam ≤ lam * n + 1).trans (hm.trans hq),
    (by omega : n ≤ lam * n + 1).trans (hm.trans hq), hm.trans hq, hq⟩

/-- One polynomial controls all parameter/index instances of the actual clock. -/
theorem growingClock_cost_le {k lam n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    uniformCost k lam n + esize lam + esize n + 3 ≤ (clockCostPoly k).eval (ansBound k lam n) := by
  obtain ⟨hlB, hnB, hmB, hqB⟩ := clock_arguments_le hk hl hn
  have hul := unaryCost_le hlB
  have hun := unaryCost_le hnB
  have huB := unaryCost_le (Nat.le_refl (ansBound k lam n))
  have hel := esize_le_value hlB
  have hen := esize_le_value hnB
  have hmul := mulCost_le hlB hnB
  have hp := polynomial_eval_mono (powerBound k) hmB
  have hprod := Nat.mul_le_mul hlB hnB
  have he := Nat.mul_le_mul (Nat.add_le_add_right hqB 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hqB) 20)
  simp only [clockCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  dsimp only [uniformCost]
  omega

end MIPRE.Introspection.ClockArithmetic

namespace MIPRE.Introspection

open Cost ClockArithmetic

theorem growingClock_polynomial_time {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Polynomial ℕ, ∀ lam n, 1 ≤ lam → 1 ≤ n →
      HaltsWithin (growingClock k lam).prog (encode n) (Q.eval (ansBound k lam n)) := by
  refine ⟨clockCostPoly k, fun lam n hl hn => ?_⟩
  obtain ⟨r, time, ht, hr⟩ := growingClock_haltsWithin k lam n
  exact ⟨r, time, ht.trans (growingClock_cost_le hk hl hn), hr⟩

/-- Generating the unary clock itself fits a uniformly enlarged introspection budget. -/
theorem growingClock_ansBound_time {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, ∀ lam n, 1 ≤ lam → 1 ≤ n →
      HaltsWithin (growingClock k lam).prog (encode n) (ansBound C lam n) := by
  obtain ⟨C, hC⟩ := polynomial_ansBound (clockCostPoly k) k
  refine ⟨C, fun lam n hl hn => ?_⟩
  obtain ⟨r, time, ht, hr⟩ := growingClock_haltsWithin k lam n
  exact ⟨r, time, ht.trans ((growingClock_cost_le hk hl hn).trans (hC lam n hl hn)), hr⟩

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.SamplerProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The executable typed introspection sampler router

Dimension queries and Pauli queries call the supplied sampler once. Auxiliary
queries write the zero vector or the appropriate factor indicator, using the
length of the supplied vector. This total router needs no decoding of the
ambient dimension and does not depend on the number of hiding types.
-/

noncomputable section

namespace MIPRE.Introspection.SamplerProgram

open Cost Cost.PolyTimeFun CL CL.Detyping.Program

def auxResult (p : Parsed) : BitStr :=
  if p.2.1 = 2 then pad false p.2.2.2.2.2
  else if p.2.1 = 3 then pad (decide (p.2.2.2.1 = 1)) p.2.2.2.2.1
  else pad false p.2.2.2.2.1

def aux : PolyTimeFun Parsed BitStr :=
  ite (ap₂ SAT.ArrayProg.eqNat pKind (const 2)) ((map (const false)).comp pY)
    (ite (ap₂ SAT.ArrayProg.eqNat pKind (const 3))
      (ite (ap₂ SAT.ArrayProg.eqNat pLevel (const 1))
        ((map (const true)).comp pU) ((map (const false)).comp pU))
      ((map (const false)).comp pU))

theorem aux_apply (p : Parsed) : aux p = auxResult p := by
  have hf : (const false : PolyTimeFun Bool Bool).toFun = fun _ => false := rfl
  have ht : (const true : PolyTimeFun Bool Bool).toFun = fun _ => true := rfl
  simp only [aux, auxResult, pKind, pLevel, pU, pY, pad, PolyTimeFun.ite_apply,
    ap₂_apply, SAT.ArrayProg.eqNat_apply, const_apply, comp_apply, map_apply,
    fst_apply, snd_apply, decide_eq_true_eq, hf, ht]
  split_ifs <;> simp_all

def routeResult (x : Data) : Bool × Data :=
  let n := treeHead x
  let q := treeTail x
  if rawTruth q then
    if rawTruth (treeHead (treeHead q)) then
      directResult (auxResult (parse (.cons n (treeTail q))))
    else callResult (.cons n (.cons (treeTail (treeHead q)) (treeTail q))) .nil
  else callResult (.cons n .nil) .nil

def route : PolyTimeFun Data (Bool × Data) :=
  let n := treeHead
  let q := treeTail
  let typ := treeHead.comp q
  let body := treeTail.comp q
  let call := fun a : PolyTimeFun Data Data =>
    (const true).pair (ap₂ treePair a (const Data.nil))
  ite (rawTruthProg.comp q)
    (ite (rawTruthProg.comp (treeHead.comp typ))
      ((const false).pair (encoded.comp (aux.comp (parse.comp (ap₂ treePair n body)))))
      (call (ap₂ treePair n (ap₂ treePair (treeTail.comp typ) body))))
    (call (ap₂ treePair n (const Data.nil)))

theorem route_apply (x : Data) : route x = routeResult x := by
  simp only [route, routeResult, PolyTimeFun.ite_apply, comp_apply, pair_apply, const_apply,
    ap₂_apply, treePair_apply, encoded_apply, aux_apply, directResult, callResult,
    rawTruthProg]

theorem route_dimension {P : Type*} [SizedEncoding P] (n : ℕ) :
    route (encode (n, (TypedSampler.Query.dimension : TypedSampler.Query P))) =
      callResult (.cons (encode n) .nil) .nil := by
  rw [route_apply]
  rfl

theorem route_pauli {P : Type*} [SizedEncoding P] (ℓ n : ℕ) (p : P) (q : Sampler.Query) :
    route (encode (n, TypedSampler.Query.atType (QuestionType.pauli (ℓ := ℓ) p) q)) =
      callResult (encode (n, TypedSampler.Query.atType p q)) .nil := by
  rw [route_apply]
  rfl

theorem route_aux {P : Type*} [SizedEncoding P] {ℓ : ℕ} (n : ℕ)
    (t : AuxType ℓ) (role : Bool) (q : Sampler.Query) :
    route (encode (n, TypedSampler.Query.atType (.inr (t, role) : QuestionType P ℓ) q)) =
      directResult (auxResult (encode n, q.toTuple.1, q.toTuple.2.1.toBool,
        q.toTuple.2.2.1, q.toTuple.2.2.2.1, q.toTuple.2.2.2.2)) := by
  rw [route_apply]
  change directResult (auxResult (parse (encode (n, q)))) = _
  rw [parse_query]

theorem route_preserves (n : ℕ) (q a : Data)
    (h : route (.cons (encode n) q) = (true, a)) :
    ∃ d ctx, a = .cons (.cons (encode n) d) ctx := by
  rw [route_apply] at h
  simp only [routeResult, treeHead_cons, treeTail_cons] at h
  by_cases hq : rawTruth q = true
  · by_cases ht : rawTruth (treeHead (treeHead q)) = true
    · simp [hq, ht, directResult] at h
    · simp [hq, ht, callResult] at h
      exact ⟨_, .nil, h.symm⟩
  · simp [hq, callResult] at h
    exact ⟨.nil, .nil, h.symm⟩

def post : PolyTimeFun (Data × Data) Data := snd

def prog {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P) : Prog :=
  Prog.routeOneCall route S.prog post

theorem prog_closed {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P) :
    (prog S).WellScoped 1 := Prog.routeOneCall_closed _ S.closed _

theorem prog_halts {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P) (n : ℕ) (d : Data) :
    Halts (prog S) (.cons (encode n) d) :=
  Prog.routeOneCall_halts _ S.closed _ n d (S.halts n) (route_preserves n d)

theorem prog_run_call {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P)
    (x a r : Data) (time : ℕ) (h : route x = callResult a .nil)
    (hr : S.prog.Runs a r time) : ∃ t, (prog S).Runs x r t :=
  Prog.routeOneCall_indirect route S.closed post x a .nil r time h hr

theorem prog_run_direct {P : Type*} [SizedEncoding P] (S : TypedSampler 3 P)
    (x : Data) (out : BitStr) (h : route x = directResult out) :
    ∃ t, (prog S).Runs x (encode out) t := Prog.routeOneCall_direct route S.prog post x _ h

end MIPRE.Introspection.SamplerProgram

end
end

/- MIPRE.Foundations.Introspection.HonestHiding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The honest adaptive hiding prefixes

The first component of the honest hiding measurement is exactly the preceding
CL prefix, for every level of the adaptive construction. The statement concerns
the actual recursively constructed operators and the source CL truncation.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]

theorem stopHide_entry_nonzero {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (V : Finset ι)
    (a : HideLabel F ι) (x x' : V → F) (ha : stopHide P V a x x' ≠ 0) : a.1 = 0 := by
  simp only [stopHide, synOf, Matrix.sum_apply] at ha
  obtain ⟨z, hz, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact (congrArg Prod.fst (Finset.mem_filter.mp hz).2).symm

/-- The question reported by Hide at level `k` is the actual first `k` CL stages. -/
theorem hideRegister_entry_nonzero {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) (x x' : V → F)
    (ha : hideRegister P k V h a x x' ≠ 0) :
    (P.truncate k).eval (insertRegister V x) = a.1 := by
  induction P generalizing V a k with
  | zero =>
      cases k with
      | zero => exact (stopHide_entry_nonzero .zero V a x x' ha).symm
      | succ k =>
          rw [CL.CLFun.eval_truncate_zero]
          exact (stopHide_entry_nonzero .zero V a x x' ha).symm
  | cons S L next ih =>
      cases k with
      | zero => exact (stopHide_entry_nonzero _ V a x x' ha).symm
      | succ k =>
          simp only [hideRegister, registerOp_apply, Matrix.sum_apply] at ha
          obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
          have hj := (Finset.mem_filter.mp hq).2
          change localRead L q.1 (coordinateSplit S V h.1 x).1
              (coordinateSplit S V h.1 x').1 *
            hideRegister (next (coordinateInsert S q.1.1)) k (V \ S) (h.2 _)
              q.2 (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2 ≠ 0 at hterm
          have hl := localRead_entry_nonzero L q.1 _ _ (mul_ne_zero_iff.mp hterm).1
          have hr := ih (coordinateInsert S q.1.1) k (V \ S) (h.2 _) q.2
            (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2
            (mul_ne_zero_iff.mp hterm).2
          rw [CL.CLFun.truncate_succ_cons, CL.CLFun.eval_cons,
            linear_insertRegister h.1 L x, hl, tail_insertRegister S V h.1 x, hr]
          exact congrArg Prod.fst hj

theorem readout_mul_hideRegister {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (y : ι → F) (a : HideLabel F ι) :
    readout (fun x => (P.truncate k).eval (insertRegister V x)) y * hideRegister P k V h a =
      if y = a.1 then hideRegister P k V h a else 0 := by
  ext x x'
  rw [readout, Matrix.diagonal_mul]
  by_cases he : hideRegister P k V h a x x' = 0
  · by_cases hy : y = a.1 <;> simp [he, hy]
  · rw [hideRegister_entry_nonzero P k V h a x x' he]
    by_cases hy : y = a.1 <;> simp [hy, eq_comm]

/-- Forgetting the dual answer and untouched X tail gives exactly the preceding CL prefix. -/
theorem hideRegister_marginal {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (y : ι → F) :
    (∑ yp : (ι → F) × (ι → F), hideRegister P k V h (y, yp)) =
      readout (fun x => (P.truncate k).eval (insertRegister V x)) y := by
  calc
    _ = ∑ a : HideLabel F ι, if y = a.1 then hideRegister P k V h a else 0 := by
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp
    _ = readout (fun x => (P.truncate k).eval (insertRegister V x)) y *
        (∑ a, hideRegister P k V h a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact (readout_mul_hideRegister P k V h y a).symm
    _ = _ := by rw [(hideRegister_isPVM P k V h).sum_eq_one, mul_one]

def hideOp {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ) (h : P.SupportedOn Finset.univ)
    (a : HideLabel F ι) : Matrix (ι → F) (ι → F) ℂ :=
  registerOp univRestriction (hideRegister P k Finset.univ h a)

theorem hideOp_isPVM {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn Finset.univ) : IsPVM (hideOp P k h) :=
  registerOp_isPVM _ (hideRegister_isPVM P k _ h)

theorem hideOp_marginal {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn Finset.univ) (y : ι → F) :
    (∑ yp : (ι → F) × (ι → F), hideOp P k h (y, yp)) = readout (P.truncate k).eval y := by
  unfold hideOp
  rw [← registerOp_sum, hideRegister_marginal]
  ext x x'
  simp [readout, registerOp_apply, Matrix.diagonal_apply]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestXCoordinates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Pauli-X projectors under the honest register split

The stopping measurement in Hide uses the X basis of the active register.
These identities expose its tensor factors in the coordinate split used by
the adaptive CL recursion.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F I J K : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem pauliX_entry (e x y : I → F) :
    proj wX e x y = (Fintype.card (I → F) : ℂ)⁻¹ * sgn (trDot (x + y) e) := by
  rw [proj_def, Matrix.smul_apply, Matrix.sum_apply]
  change (Fintype.card (I → F) : ℂ)⁻¹ *
    (∑ a : I → F, sgn (trDot a e) * (if x = y + a then 1 else 0)) = _
  congr 1
  rw [Finset.sum_eq_single (x + y)]
  · have he : y + (x + y) = x := by rw [add_comm x y, ← add_assoc, add_self_vec, zero_add]
    simp [he]
  · intro a _ ha
    have hne : x ≠ y + a := by
      intro he
      apply ha
      rw [he, add_comm y a, add_add_cancel_vec]
    simp [hne]
  · simp

/-- Any additive split preserving the coordinate pairing splits the X spectral projector. -/
theorem pauliX_split
    (e : (I → F) ≃ (J → F) × (K → F))
    (hadd : ∀ a b, e (a + b) = ((e a).1 + (e b).1, (e a).2 + (e b).2))
    (hdot : ∀ a b, trDot a b = trDot (e a).1 (e b).1 + trDot (e a).2 (e b).2)
    (z : I → F) :
    proj wX z = registerOp e (proj wX (e z).1 ⊗ₖ proj wX (e z).2) := by
  have hc : Fintype.card (I → F) = Fintype.card (J → F) * Fintype.card (K → F) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  ext x y
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, pauliX_entry,
    hdot, hadd, sgn_add, hc, Nat.cast_mul, _root_.mul_inv_rev]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate partition underlying `coordinateSplit`, on index types. -/
def coordinateIndexSplit (S V : Finset ι) (h : S ⊆ V) :
    V ≃ Fin (Fintype.card S) ⊕ ↥(V \ S) where
  toFun i := if hi : i.val ∈ S then .inl (Fintype.equivFin S ⟨i, hi⟩)
    else .inr ⟨i, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  invFun p := match p with
    | .inl j => ⟨(Fintype.equivFin S).symm j, h ((Fintype.equivFin S).symm j).property⟩
    | .inr j => ⟨j, (Finset.mem_sdiff.mp j.property).1⟩
  left_inv i := by
    by_cases hi : i.val ∈ S
    · simp [hi]
    · simp [hi]
  right_inv p := by
    cases p with
    | inl j =>
        simp only [dif_pos ((Fintype.equivFin S).symm j).property]
        exact congrArg Sum.inl ((Fintype.equivFin S).apply_symm_apply j)
    | inr j => simp only [dif_neg (Finset.mem_sdiff.mp j.property).2]

theorem trDot_coordinateSplit (S V : Finset ι) (h : S ⊆ V) (x y : V → F) :
    trDot x y =
      trDot (coordinateSplit S V h x).1 (coordinateSplit S V h y).1 +
      trDot (coordinateSplit S V h x).2 (coordinateSplit S V h y).2 := by
  unfold trDot
  rw [← map_add]
  congr 1
  have he := Equiv.sum_comp (coordinateIndexSplit S V h).symm (fun i : V => x i * y i)
  rw [Fintype.sum_sum_type] at he
  exact he.symm

/-- The concrete active-register X projector is the tensor product of the current
register and untouched-tail X projectors in the honest CL coordinate split. -/
theorem pauliX_coordinateSplit (S V : Finset ι) (h : S ⊆ V) (z : V → F) :
    proj wX z = registerOp (coordinateSplit S V h)
      (proj wX (coordinateSplit S V h z).1 ⊗ₖ proj wX (coordinateSplit S V h z).2) :=
  pauliX_split (coordinateSplit S V h) (fun _ _ => rfl) (trDot_coordinateSplit S V h) z

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.DynamicParserSlice -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Polynomial-time slicing at binary offsets

The requested offset is capped by the actual input length before it is
materialized as a unary scan. In particular a large binary bound does not
cause an exponentially large intermediate allocation.
-/

noncomputable section

namespace MIPRE.Introspection.DynamicParser

open Cost Cost.PolyTimeFun Polynomial

def capStepFun (s : ℕ × Unary) (_ : Bool) : ℕ × Unary :=
  if s.2.length + 1 ≤ s.1 then (s.1, () :: s.2) else s

def capStep : PolyTimeFun ((ℕ × Unary) × Bool) (ℕ × Unary) :=
  let state : PolyTimeFun ((ℕ × Unary) × Bool) (ℕ × Unary) := fst
  let num := fst.comp state
  let acc := snd.comp state
  ite (ap₂ leNat (inc.comp (unaryToBin.comp acc)) num)
    (num.pair (cons (const ()) acc)) state

theorem capStep_apply (s : ℕ × Unary) (b : Bool) :
    capStep (s, b) = capStepFun s b := by
  simp [capStep, capStepFun, PolyTimeFun.ite_apply]

theorem capStep_size (s : ℕ × Unary) (b : Bool) :
    esize (capStep (s, b)) ≤ esize s + (Polynomial.C 2).eval (esize b) := by
  rcases s with ⟨n, u⟩
  rw [capStep_apply]
  unfold capStepFun
  split_ifs <;> simp [esize_prod, show esize () = 1 from rfl]
  omega

theorem cap_fold (bs : BitStr) (n : ℕ) (u : Unary) (hu : u.length ≤ n) :
    bs.foldl capStepFun (n, u) = (n, unary (min n (u.length + bs.length))) := by
  induction bs generalizing u with
  | nil => simpa [Nat.min_eq_right hu] using congrArg (n, ·) (unary_length u).symm
  | cons b bs ih =>
    rw [List.foldl_cons]
    by_cases hh : u.length + 1 ≤ n
    · rw [capStepFun, if_pos hh, ih (() :: u) (by simpa using hh)]
      congr 3
      simp [Nat.add_comm, Nat.add_left_comm]
    · have he : u.length = n := by omega
      rw [capStepFun, if_neg hh, ih u hu]
      congr 2
      simp [he]

/-- A uniform binary offset reader, outputting at most one unit per input bit. -/
def boundedOffset : PolyTimeFun (BitStr × ℕ) Unary :=
  congr (snd.comp ((foldlAdd capStep (Polynomial.C 2) capStep_size).comp
    (fst.pair (snd.pair (const [])))))
    (fun p => unary (min p.2 p.1.length)) (by
      rintro ⟨bs, n⟩
      simpa only [comp_apply, pair_apply, fst_apply, snd_apply, const_apply,
        foldlAdd_apply, capStep_apply, List.length_nil, Nat.zero_add] using
        congrArg Prod.snd (cap_fold bs n [] (by simp)))

@[simp] theorem boundedOffset_apply (bs : BitStr) (n : ℕ) :
    boundedOffset (bs, n) = unary (min n bs.length) := rfl

theorem boundedOffset_length_le (bs : BitStr) (n : ℕ) :
    (boundedOffset (bs, n)).length ≤ bs.length := by simp

/-- Taking a prefix with a binary index is polynomial in the input encoding size. -/
def takeBits : PolyTimeFun (BitStr × ℕ) BitStr := ap₂ take fst boundedOffset

@[simp] theorem takeBits_apply (bs : BitStr) (n : ℕ) : takeBits (bs, n) = bs.take n := by
  simp only [takeBits, ap₂_apply, fst_apply, boundedOffset_apply, take_apply, length_unary]
  by_cases hn : n ≤ bs.length
  · rw [Nat.min_eq_left hn]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

/-- Dropping a prefix with a binary index uses the same bounded scan. -/
def dropBits : PolyTimeFun (BitStr × ℕ) BitStr := ap₂ drop fst boundedOffset

@[simp] theorem dropBits_apply (bs : BitStr) (n : ℕ) : dropBits (bs, n) = bs.drop n := by
  simp only [dropBits, ap₂_apply, fst_apply, boundedOffset_apply, drop_apply, length_unary]
  by_cases hn : n ≤ bs.length
  · rw [Nat.min_eq_left hn]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

end MIPRE.Introspection.DynamicParser

end

end

/- MIPRE.Foundations.Introspection.HidingPrefix -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The information retained by a hiding prefix

These identities hold for arbitrary claimed outputs. They justify processing
the next hiding test from the preceding coarse outcome, without assuming that
an answer belongs to the image of the CL map.
-/

noncomputable section

namespace MIPRE.Introspection.CLChecks

open Finset Classical

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Longer claimed prefixes retain all the registers of shorter prefixes. -/
theorem prefixRegister_mono (P : CL.CLFun F ι ℓ) (y : ι → F)
    {k m : ℕ} (hkm : k ≤ m) : prefixRegister P k y ⊆ prefixRegister P m y := by
  induction P generalizing k m y with
  | zero => cases k <;> cases m <;> simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        exact union_subset_union (Subset.refl S) (ih _ _ (k := k) (m := m) (by omega))

/-- Taking a shorter prefix of a claimed prefix does not change it. -/
theorem outputPrefix_outputPrefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (y : ι → F) {k m : ℕ} (hkm : k ≤ m) :
    P.outputPrefix k (P.outputPrefix m y) = P.outputPrefix k y := by
  induction P generalizing T k m y with
  | zero => cases k <;> simp [CL.CLFun.outputPrefix]
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨hfirst, hrest⟩ := proj_outputPrefix_cons hP m y
        rw [CL.CLFun.outputPrefix_cons, hfirst, hrest,
          ih _ (hP.2 _) _ (by omega), CL.CLFun.outputPrefix_cons]

/-- Equal preceding prefixes choose the same next register, including on
answers outside the image of the sampler. -/
theorem prefixRegister_congr {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) {y z : ι → F}
    (h : P.outputPrefix k y = P.outputPrefix k z) :
    prefixRegister P (k + 1) y = prefixRegister P (k + 1) z := by
  rw [← prefixRegister_outputPrefix_succ hP k y,
    ← prefixRegister_outputPrefix_succ hP k z, h]

/-- A dual readout only uses coordinates in the presentation's support. -/
theorem dualReadout_congr {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) {x t : ι → F}
    (h : ∀ i ∈ T, x i = t i) : dualReadout P k y x = dualReadout P k y t := by
  induction P generalizing T k y with
  | zero => rfl
  | cons S L next ih =>
    cases k with
    | zero =>
      simp only [dualReadout]
      congr 2
      funext i
      exact h _ (hP.1 ((Fintype.equivFin S).symm i).property)
    | succ k =>
      exact ih _ (hP.2 _) k _ (fun i hi => h i (mem_sdiff.mp hi).1)

/-- The next dual readout can be computed from the tail retained by the
previous hiding measurement. -/
theorem dualReadout_proj_compl_prefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) :
    dualReadout P k y (CL.proj (prefixRegister P k y)ᶜ x) =
      dualReadout P k y x := by
  induction P generalizing T k y with
  | zero => rfl
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister, dualReadout]
    | succ k =>
      simp only [prefixRegister, dualReadout]
      calc
        _ = dualReadout (next (CL.proj S y)) k (CL.proj Sᶜ y)
            (CL.proj (prefixRegister (next (CL.proj S y)) k (CL.proj Sᶜ y))ᶜ x) := by
          apply dualReadout_congr (hP.2 _)
          intro i hi
          have hiS := (mem_sdiff.mp hi).2
          simp [CL.proj_apply, hiS]
        _ = _ := ih _ (hP.2 _) k _

/-- Removing an earlier prefix does not change any later tail. -/
theorem tail_proj_tail (P : CL.CLFun F ι ℓ) (y x : ι → F)
    {k m : ℕ} (hkm : k ≤ m) :
    CL.proj (prefixRegister P m y)ᶜ (CL.proj (prefixRegister P k y)ᶜ x) =
      CL.proj (prefixRegister P m y)ᶜ x := by
  apply CL.proj_proj_of_subset
  exact compl_subset_compl.mpr (prefixRegister_mono P y hkm)

end MIPRE.Introspection.CLChecks

end

end

/- MIPRE.Foundations.Introspection.ParserGuard -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Reject malformed introspection answers before a source call

The input is `encode (n, answerA, answerB)`. On two valid Introspect answers
the source receives `encode (n, yA, yB, aA, aB)`. The supplied index is retained,
so this wrapper can precede the exponential-index clock adapter. This module
does not implement the register projection from `Q` coordinates to a source
question space, or the other auxiliary edge tests.
-/

noncomputable section

namespace MIPRE.Introspection.AnswerParser

open Cost Cost.PolyTimeFun CL.Detyping.Program

def guardIndex : PolyTimeFun Data ℕ := readNat.comp treeHead
def guardLeft : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp treeTail)
def guardRight : PolyTimeFun Data BitStr := readBits.comp (treeTail.comp treeTail)

def callArgument (Q : ℕ) (x : Data) : Data :=
  let a := pairParts Q (guardLeft x)
  let b := pairParts Q (guardRight x)
  encode (guardIndex x, a.1, b.1, a.2, b.2)

def callArgumentProg (Q : ℕ) : PolyTimeFun Data Data :=
  let a := (pairPartsProg Q).comp guardLeft
  let b := (pairPartsProg Q).comp guardRight
  encoded.comp (guardIndex.pair ((fst.comp a).pair
    ((fst.comp b).pair ((snd.comp a).pair (snd.comp b)))))

@[simp] theorem callArgumentProg_apply (Q : ℕ) (x : Data) :
    callArgumentProg Q x = callArgument Q x := by
  simp [callArgumentProg, callArgument]

def callReady (Q R : ℕ) (x : Data) : Prop :=
  x = encode (guardIndex x, guardLeft x, guardRight x) ∧
    pairValid Q R (guardLeft x) ∧ pairValid Q R (guardRight x)

instance (Q R : ℕ) (x : Data) : Decidable (callReady Q R x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def guardedRoute (Q R : ℕ) : PolyTimeFun Data (Bool × Data) :=
  let canonical := encoded.comp (guardIndex.pair (guardLeft.pair guardRight))
  let call := (const true).pair (ap₂ treePair (callArgumentProg Q) (const Data.nil))
  let reject := const (false, encode false)
  ite (ap₂ treeEq (PolyTimeFun.id Data) canonical)
    (ite ((pairCheck Q R).comp guardLeft)
      (ite ((pairCheck Q R).comp guardRight) call reject) reject) reject

theorem nestedIf {α : Type*} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p then if q then a else b else b) = if p ∧ q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem guardedRoute_apply (Q R : ℕ) (x : Data) :
    guardedRoute Q R x = if callReady Q R x then
      (true, .cons (callArgument Q x) .nil) else (false, encode false) := by
  simp only [guardedRoute, callReady, PolyTimeFun.ite_apply, ap₂_apply, comp_apply,
    pair_apply, id_apply, treeEq_apply, encoded_apply, const_apply, treePair_apply,
    callArgumentProg_apply, pairCheck_apply, decide_eq_true_eq]
  rw [nestedIf, nestedIf]
  simp only [and_assoc]
  rfl

@[simp] theorem guardIndex_cons (n : ℕ) (d : Data) :
    guardIndex (.cons (encode n) d) = n := by simp [guardIndex, readNat_encode]

theorem guardedRoute_preserves (Q R n : ℕ) (d a : Data)
    (h : guardedRoute Q R (.cons (encode n) d) = (true, a)) :
    ∃ q ctx, a = .cons (.cons (encode n) q) ctx := by
  rw [guardedRoute_apply] at h
  split_ifs at h with hr
  · have he := (Prod.mk.inj h).2.symm
    simp only [callArgument, guardIndex_cons, encode_prod] at he
    exact ⟨_, .nil, he⟩
  · cases (Prod.mk.inj h).1

/-- Actual program: invalid tuples return false before the source program is evaluated. -/
def guardedProg (Q R : ℕ) (source : Prog) : Prog :=
  Prog.routeOneCall (guardedRoute Q R) source snd

theorem guardedProg_closed (Q R : ℕ) {source : Prog} (hs : source.WellScoped 1) :
    (guardedProg Q R source).WellScoped 1 := Prog.routeOneCall_closed _ hs _

/-- Rejection needs no halting assumption about the source. -/
theorem guardedProg_reject (Q R : ℕ) (source : Prog) (x : Data)
    (h : ¬ callReady Q R x) :
    ∃ t, (guardedProg Q R source).Runs x (encode false) t :=
  Prog.routeOneCall_direct _ _ _ _ _ (by rw [guardedRoute_apply, if_neg h])

theorem guardedProg_call (Q R : ℕ) {source : Prog} (hs : source.WellScoped 1)
    (x r : Data) (t : ℕ) (h : callReady Q R x)
    (hr : source.Runs (callArgument Q x) r t) :
    ∃ time, (guardedProg Q R source).Runs x r time := by
  exact Prog.routeOneCall_indirect _ hs snd x _ .nil r t
    (by rw [guardedRoute_apply, if_pos h]) hr

theorem guardedProg_halts (Q R n : ℕ) {source : Prog} (hs : source.WellScoped 1)
    (halts : ∀ d, Halts source (.cons (encode n) d)) (d : Data) :
    Halts (guardedProg Q R source) (.cons (encode n) d) :=
  Prog.routeOneCall_halts _ hs _ n d halts (guardedRoute_preserves Q R n d)

/-- Full ambient input-size polynomial transfer for the guarded source call. -/
theorem guardedProg_haltsWithin (Q R n B k : ℕ) {source : Prog} (hs : source.WellScoped 1)
    (bound : ∀ d, HaltsWithin source (.cons (encode n) d) (B * (d.size + 1) ^ k))
    (d : Data) : HaltsWithin (guardedProg Q R source) (.cons (encode n) d)
      ((Prog.routeCost (guardedRoute Q R) snd B k).eval (Data.cons (encode n) d).size) :=
  Prog.routeOneCall_haltsWithin _ hs _ n B k d bound (guardedRoute_preserves Q R n d)

theorem callReady_input (Q R n : ℕ) (a b : BitStr) :
    callReady Q R (encode (n, a, b)) ↔ pairValid Q R a ∧ pairValid Q R b := by
  simp [callReady, guardIndex, guardLeft, guardRight, encode_prod, readNat_encode,
    readBits_encode]

theorem callArgument_input (Q n : ℕ) (a b : BitStr) :
    callArgument Q (encode (n, a, b)) =
      encode (n, (pairParts Q a).1, (pairParts Q b).1, (pairParts Q a).2,
        (pairParts Q b).2) := by
  simp [callArgument, guardIndex, guardLeft, guardRight, encode_prod, readNat_encode,
    readBits_encode]

/-- Every call has both full register lengths and the separate original-answer cutoffs. -/
theorem callReady_fields (Q R n : ℕ) (a b : BitStr)
    (h : callReady Q R (encode (n, a, b))) :
    (pairParts Q a).1.length = Q ∧ (pairParts Q b).1.length = Q ∧
      (pairParts Q a).2.length ≤ R ∧ (pairParts Q b).2.length ≤ R := by
  rw [callReady_input] at h
  exact ⟨h.1.2.1, h.2.2.1, h.1.2.2, h.2.2.2⟩

/-- On total sources, guarded acceptance is exactly valid parsing followed by source acceptance. -/
theorem guardedProg_accepts_iff (Q R n : ℕ) (source : MIPRE.Decider)
    (halts : ∀ d, Halts source.prog (.cons (encode n) d)) (a b : BitStr) :
    (∃ t, (guardedProg Q R source.prog).Runs (encode (n, a, b)) (encode true) t) ↔
      pairValid Q R a ∧ pairValid Q R b ∧
        source.Accepts n (pairParts Q a).1 (pairParts Q b).1
          (pairParts Q a).2 (pairParts Q b).2 := by
  by_cases h : callReady Q R (encode (n, a, b))
  · have hp := (callReady_input Q R n a b).mp h
    obtain ⟨r, t, hr⟩ := halts (encode ((pairParts Q a).1, (pairParts Q b).1,
      (pairParts Q a).2, (pairParts Q b).2))
    have hr' : source.prog.Runs (callArgument Q (encode (n, a, b))) r t := by
      rw [callArgument_input]
      exact hr
    obtain ⟨time, hout⟩ := guardedProg_call Q R source.closed _ r t h hr'
    constructor
    · rintro ⟨ta, ha⟩
      exact ⟨hp.1, hp.2, t, (hout.deterministic ha).1 ▸ hr⟩
    · rintro ⟨_, _, ta, ha⟩
      have he := (hr.deterministic ha).1
      exact ⟨time, he ▸ hout⟩
  · obtain ⟨time, hout⟩ := guardedProg_reject Q R source.prog _ h
    constructor
    · rintro ⟨ta, ha⟩
      have he := encode_injective (hout.deterministic ha).1
      cases he
    · rintro ⟨ha, hb, _⟩
      exact (h ((callReady_input Q R n a b).mpr ⟨ha, hb⟩)).elim

end MIPRE.Introspection.AnswerParser

end

end

/- MIPRE.Foundations.Introspection.HonestSampling -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Perfect honest Pauli-Z/Sample edges

The Pauli-Z measurement reads the seed register and ignores the original
strategy's auxiliary register. Its product with the honest Sample operator
is zero unless their complete reported seeds agree.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
variable (R : SyncStrategy (sourceGame L D).doubled)

def pauliZOp (z : ι → F) : Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ :=
  readout (id : (ι → F) → (ι → F)) z ⊗ₖ (1 : Matrix (Fin R.d) (Fin R.d) ℂ)

theorem sampleOp_eq (w : Bool) (ya : (ι → F) × A) :
    coreOp L D R (true, w) ya =
      readout (id : (ι → F) → (ι → F)) ya.1 ⊗ₖ R.P.M (w, (L w).eval ya.1) ya.2 := rfl

theorem pauliZ_sample_mul (w : Bool) (z : ι → F) (ya : (ι → F) × A) :
    pauliZOp L D R z * coreOp L D R (true, w) ya =
      if z = ya.1 then coreOp L D R (true, w) ya else 0 := by
  rw [pauliZOp, sampleOp_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    (readout_isPVM (id : (ι → F) → (ι → F))).mul_eq_ite]
  by_cases h : z = ya.1
  · subst z; simp
  · simp [h]

theorem sample_pauliZ_mul (w : Bool) (z : ι → F) (ya : (ι → F) × A) :
    coreOp L D R (true, w) ya * pauliZOp L D R z =
      if z = ya.1 then coreOp L D R (true, w) ya else 0 := by
  rw [pauliZOp, sampleOp_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (readout_isPVM (id : (ι → F) → (ι → F))).mul_eq_ite]
  by_cases h : z = ya.1
  · subst z; simp
  · simp [h, Ne.symm h]

theorem pauliZ_sample_commute (w : Bool) (z : ι → F) (ya : (ι → F) × A) :
    Commute (pauliZOp L D R z) (coreOp L D R (true, w) ya) := by
  show _ * _ = _ * _
  rw [pauliZ_sample_mul, sample_pauliZ_mul]

theorem sample_typed_check {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (z : ι → F) (ya : (ι → F) × A) :
    TypedPredicate.check L X Z id D DP (.inl Z) (coreType (true, w))
      (.pauli z) (.pair ya.1 ya.2) = decide (z = ya.1) := by
  simp [coreType, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed]

/-- Rejection by the actual Pauli-Z/Sample parsed test has zero honest operator product. -/
theorem sample_typed_reject_zero {P : Type*} (X Z : P)
    (DP : P → P → (ι → F) → (ι → F) → Bool) (w : Bool)
    (z : ι → F) (ya : (ι → F) × A)
    (h : TypedPredicate.check L X Z id D DP (.inl Z) (coreType (true, w))
      (.pauli z) (.pair ya.1 ya.2) = false) :
    pauliZOp L D R z * coreOp L D R (true, w) ya = 0 := by
  rw [sample_typed_check L D X Z DP w z ya] at h
  rw [pauliZ_sample_mul, if_neg (of_decide_eq_false h)]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.SAT.FieldTrace -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Frobenius and trace in the effective Shoup field -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryPolynomial

instance shoupBinField_algebra (k : ℕ) (hk : 1 ≤ k) :
    Algebra (ZMod 2) (shoupBinField k hk).carrier := by
  change Algebra (ZMod 2) (AdjoinRoot (polyOfBits (shoupIrreducible (unary k))))
  infer_instance

/-- The effective quotient field has the stated extension degree over the binary field. -/
theorem shoupBinField_finrank (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (shoupBinField k hk).carrier = k := by
  change Module.finrank (ZMod 2) (AdjoinRoot (polyOfBits (shoupIrreducible (unary k)))) = k
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (shoupIrreducible_monic k hk)),
    Fintype.card_fin, shoupIrreducible_natDegree k hk]

/-- Construct the field and perform a unary-specified number of Frobenius steps. -/
def shoupFrobeniusTraceProg : PolyTimeFun (Unary × BitStr × Unary) (BitStr × BitStr) :=
  frobeniusTraceProg.comp ((shoupLowerCoeffs.comp PolyTimeFun.fst).pair PolyTimeFun.snd)

/-- Canonical coordinates of the Frobenius iterate are computed uniformly. -/
theorem shoupFrobeniusTraceProg_frobenius (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) (u : Unary) :
    (shoupFrobeniusTraceProg (unary k, (shoupBinField k hk).toBits a, u)).1 =
      (shoupBinField k hk).toBits (a ^ (2 ^ u.length)) := by
  have hw : ((shoupBinField k hk).toBits a).length =
      (shoupLowerCoeffs (unary k)).length := by
    rw [(shoupBinField k hk).length_toBits, shoupLowerCoeffs_length k hk]
  apply (shoupRoot_eval_eq_iff k hk _ _
    ((length_frobeniusTrace _ _ u hw).1.trans (shoupLowerCoeffs_length k hk))
    ((shoupBinField k hk).length_toBits _)).mp
  rw [shoupRoot_eval_toBits]
  have h := (evalBits_frobeniusTrace (shoupRoot k hk) _ _ u (shoupRoot_equation k hk) hw).1
  simpa only [shoupRoot_eval_toBits] using h

/-- Computing `k` successive squarings gives the identity on the degree-`k` field. -/
theorem shoupFrobeniusTraceProg_period (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    (shoupFrobeniusTraceProg (unary k, (shoupBinField k hk).toBits a, unary k)).1 =
      (shoupBinField k hk).toBits a := by
  rw [shoupFrobeniusTraceProg_frobenius, length_unary,
    ← (shoupBinField k hk).card_carrier, FiniteField.pow_card]

/-- The trace sum, returned as canonical coordinates in the extension field. -/
def shoupTraceProg : PolyTimeFun (Unary × BitStr) BitStr :=
  PolyTimeFun.snd.comp (shoupFrobeniusTraceProg.comp
    (PolyTimeFun.fst.pair (PolyTimeFun.snd.pair PolyTimeFun.fst)))

theorem shoupTraceProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    shoupTraceProg (unary k, (shoupBinField k hk).toBits a) =
      (shoupBinField k hk).toBits
        (algebraMap (ZMod 2) (shoupBinField k hk).carrier
          (Algebra.trace (ZMod 2) (shoupBinField k hk).carrier a)) := by
  have hw : ((shoupBinField k hk).toBits a).length =
      (shoupLowerCoeffs (unary k)).length := by
    rw [(shoupBinField k hk).length_toBits, shoupLowerCoeffs_length k hk]
  apply (shoupRoot_eval_eq_iff k hk _ _
    ((length_frobeniusTrace _ _ (unary k) hw).2.trans (shoupLowerCoeffs_length k hk))
    ((shoupBinField k hk).length_toBits _)).mp
  rw [shoupRoot_eval_toBits]
  have h := evalBits_frobeniusTrace_trace (shoupRoot k hk) _ _
    ((shoupBinField_finrank k hk).trans (shoupLowerCoeffs_length k hk).symm)
    (shoupRoot_equation k hk) hw
  rw [shoupLowerCoeffs_length k hk, shoupRoot_eval_toBits] at h
  exact h

/-- Trace computation, including field construction, has polynomial runtime in `k`. -/
theorem shoupTraceProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ, ∀ a : BitStr,
    a.length = k → ∃ t ≤ R.eval k,
      shoupTraceProg.code.Runs (encode (unary k, a))
        (encode (shoupTraceProg (unary k, a))) t := by
  refine ⟨shoupTraceProg.timeBound.comp (6 * Polynomial.X + 3), fun k a ha => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupTraceProg.computes (unary k, a)
  refine ⟨t, ht.trans ?_, hr⟩
  have hsize : esize (unary k, a) ≤ 6 * k + 3 := by
    have h := esize_bitStr_le a
    simp only [esize_prod, esize_unary]
    rw [ha] at h
    omega
  simpa using polynomial_eval_mono shoupTraceProg.timeBound hsize

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.FieldCoordinates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Canonical binary linear coordinates for the effective field -/

noncomputable section

namespace MIPRE.LowDegree.BinaryLinear

/-- Decoding and re-encoding a vector of the prescribed width is exact. -/
theorem vectorBits_vectorValue (n : ℕ) (v : Cost.BitStr) (hv : v.length = n) :
    vectorBits (vectorValue n v) = v := by
  apply List.ext_getElem
  · simp [vectorBits, hv]
  · intro i hi hj
    simp [vectorBits, vectorValue, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]

end MIPRE.LowDegree.BinaryLinear

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryPolynomial LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Correct-width decoding in the Shoup model is evaluation at its root. -/
theorem shoupBinField_ofBits (k : ℕ) (hk : 1 ≤ k) (v : BitStr) (hv : v.length = k) :
    (shoupBinField k hk).ofBits v = evalBits (shoupRoot k hk) v := by
  letI : Fact (Irreducible (polyOfBits (shoupIrreducible (unary k)))) :=
    ⟨shoupIrreducible_irreducible k hk⟩
  exact quotientBinField_ofBits _ (shoupIrreducible_monic k hk) v
    (hv.trans (shoupIrreducible_natDegree k hk).symm)

/-- The canonical bit representation is also a binary linear equivalence. -/
def shoupCoordinateEquiv (k : ℕ) (hk : 1 ≤ k) :
    (shoupBinField k hk).carrier ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
  (show (Fin k → ZMod 2) ≃ₗ[ZMod 2] (shoupBinField k hk).carrier from
    { toFun := fun v => (shoupBinField k hk).ofBits (vectorBits v)
      invFun := fun a => vectorValue k ((shoupBinField k hk).toBits a)
      left_inv := fun v => by
        dsimp only
        rw [shoupBinField_toBits_ofBits k hk (vectorBits v) (by simp [vectorBits]),
          vectorValue_vectorBits]
      right_inv := fun a => by
        dsimp only
        rw [vectorBits_vectorValue k _ ((shoupBinField k hk).length_toBits a)]
        exact (shoupBinField k hk).ofBits_toBits a
      map_add' := fun v w => by
        rw [← xorBits_vectorBits]
        rw [shoupBinField_ofBits k hk _ (by simp [length_xorBits, vectorBits]),
          shoupBinField_ofBits k hk (vectorBits v) (by simp [vectorBits]),
          shoupBinField_ofBits k hk (vectorBits w) (by simp [vectorBits])]
        exact evalBits_xor _ _ _ (by simp [vectorBits])
      map_smul' := fun c v => by
        rcases binary_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          rw [shoupBinField_ofBits k hk (vectorBits 0) (by simp [vectorBits])]
          have he : vectorBits (0 : Fin k → ZMod 2) = BinaryPolynomial.zeroBits (vectorBits v) := by
            apply List.ext_getElem
            · simp [vectorBits, BinaryPolynomial.length_zeroBits]
            · intro i hi hj
              simp [vectorBits, bit, BinaryPolynomial.zeroBits]
          rw [he, BinaryPolynomial.evalBits_zeroBits]
        · simp }).symm

@[simp] theorem shoupCoordinateEquiv_apply (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    shoupCoordinateEquiv k hk a = vectorValue k ((shoupBinField k hk).toBits a) := rfl

/-- Canonical field encodings and canonical linear coordinates coincide exactly. -/
theorem shoupCoordinateEquiv_encoding (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    vectorBits (shoupCoordinateEquiv k hk a) = (shoupBinField k hk).toBits a :=
  vectorBits_vectorValue k _ ((shoupBinField k hk).length_toBits a)

/-- The basis associated to the actual polynomial-time field representation. -/
def shoupPowerBasis (k : ℕ) (hk : 1 ≤ k) :
    Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier :=
  Module.Basis.ofEquivFun (shoupCoordinateEquiv k hk)

/-- Standard unit vectors encode the corresponding polynomial-basis elements. -/
theorem shoupPowerBasis_encoding (k : ℕ) (hk : 1 ≤ k) (j : Fin k) :
    (shoupBinField k hk).toBits (shoupPowerBasis k hk j) = unitBits k j := by
  rw [← shoupCoordinateEquiv_encoding, shoupPowerBasis, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply, unitBits_eq_vectorBits]

/-- Multiplication prints the canonical linear coordinates of the product. -/
theorem shoupMulProg_encoding (k : ℕ) (hk : 1 ≤ k)
    (a b : (shoupBinField k hk).carrier) :
    shoupMulProg (unary k, (shoupBinField k hk).toBits a, (shoupBinField k hk).toBits b) =
      (shoupBinField k hk).toBits (a * b) := by
  change mulReduce (shoupLowerCoeffs (unary k)) ((shoupBinField k hk).toBits a)
    ((shoupBinField k hk).toBits b) = _
  apply (shoupRoot_eval_eq_iff k hk _ _
    ((length_mulReduce _ _ _ (by rw [(shoupBinField k hk).length_toBits,
      shoupLowerCoeffs_length k hk])).trans (shoupLowerCoeffs_length k hk))
    ((shoupBinField k hk).length_toBits _)).mp
  rw [shoupRoot_eval_toBits]
  change evalBits (shoupRoot k hk) (mulReduce _ _ _) = _
  rw [evalBits_mulReduce _ _ _ _ (by rw [(shoupBinField k hk).length_toBits,
    shoupLowerCoeffs_length k hk]) (shoupRoot_equation k hk),
    shoupRoot_eval_toBits, shoupRoot_eval_toBits]

end MIPRE.SAT

end

end


