-- Prove2me | Definitions.hex_8d.hex_d5.Def_nf185_pa_pa
-- name    : nf185_pa_pa
-- status  : Definition
-- author  : @LG
-- created : 2026-11-21T17:46:51.163818+00:00
-- url     : https://prove2.me/theorems/8dd5bcff-6804-4a65-adb9-6bff9c04bea6
-- title:
--   NF185 PA: the fixed Peano arithmetic presentation
-- statement:
--   The fixed first-order PA presentation: the 17 ordered-semiring base axioms $\mathrm{PA}^-$ (additive/multiplicative monoid laws, distributivity, order trichotomy/transitivity/irreflexivity, and the discrete-order axioms) together with the full induction scheme $\varphi(0)\to(\forall x,\varphi(x)\to\varphi(x+1))\to\forall x\,\varphi(x)$. `PAprovable` is derivability from these axioms in the Hilbert calculus; `PAConsistent` is $\neg(\mathrm{PA}\vdash\bot)$.
-- source:
--   https://github.com/wlad-svennik/notes/blob/bfc960b0725ecab9be07518cc35954662f2592e7/nf-bb185/pa/NF185_PA_verification.tar.xz (Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean, Schemata.lean; M6PA/Theory.lean)

import Definitions.hex_fa.hex_87.Def_nf185_pa_arith
import Definitions.hex_b9.hex_b0.Def_nf185_pa_proof

/-! The fixed PA presentation: the ordered-semiring base axioms PA⁻ (17 sentences,
faithful to FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom) plus the full induction
scheme, with derivability and syntactic consistency. -/
namespace NF185PA

-- formula-building helpers
def v (i : Nat) : Term := .var i
def t0 : Term := .zero
def t1 : Term := .one
def add (a b : Term) : Term := .add a b
def mul (a b : Term) : Term := .mul a b
def eq (a b : Term) : Formula := .eq a b
def lt (a b : Term) : Formula := .lt a b
def le (a b : Term) : Formula := .or (.lt a b) (.eq a b)
def imp (a b : Formula) : Formula := .imp a b
def and (a b : Formula) : Formula := .and a b
def or (a b : Formula) : Formula := .or a b
def neg (a : Formula) : Formula := .neg a
def all (a : Formula) : Formula := .all a
def ex (a : Formula) : Formula := .ex a

-- PA⁻ axioms (de Bruijn: innermost binder is index 0)
def axAddZero : Formula := all (eq (add (v 0) t0) (v 0))
def axAddAssoc : Formula := all (all (all (eq (add (add (v 2) (v 1)) (v 0)) (add (v 2) (add (v 1) (v 0))))))
def axAddComm : Formula := all (all (eq (add (v 1) (v 0)) (add (v 0) (v 1))))
def axAddEqOfLt : Formula := all (all (imp (lt (v 1) (v 0))
    (ex (and (lt (v 0) (add (v 1) t1)) (eq (add (v 2) (v 0)) (v 1))))))
def axZeroLe : Formula := all (le t0 (v 0))
def axZeroLtOne : Formula := lt t0 t1
def axOneLeOfZeroLt : Formula := all (imp (lt t0 (v 0)) (le t1 (v 0)))
def axAddLtAdd : Formula := all (all (all (imp (lt (v 2) (v 1)) (lt (add (v 2) (v 0)) (add (v 1) (v 0))))))
def axMulZero : Formula := all (eq (mul (v 0) t0) t0)
def axMulOne : Formula := all (eq (mul (v 0) t1) (v 0))
def axMulAssoc : Formula := all (all (all (eq (mul (mul (v 2) (v 1)) (v 0)) (mul (v 2) (mul (v 1) (v 0))))))
def axMulComm : Formula := all (all (eq (mul (v 1) (v 0)) (mul (v 0) (v 1))))
def axMulLtMul : Formula := all (all (all (imp (and (lt (v 2) (v 1)) (lt t0 (v 0)))
    (lt (mul (v 2) (v 0)) (mul (v 1) (v 0))))))
def axDistr : Formula := all (all (all (eq (mul (v 2) (add (v 1) (v 0))) (add (mul (v 2) (v 1)) (mul (v 2) (v 0))))))
def axLtIrrefl : Formula := all (neg (lt (v 0) (v 0)))
def axLtTrans : Formula := all (all (all (imp (and (lt (v 2) (v 1)) (lt (v 1) (v 0))) (lt (v 2) (v 0)))))
def axLtTri : Formula := all (all (or (lt (v 1) (v 0)) (or (eq (v 1) (v 0)) (lt (v 0) (v 1)))))

def paMinusAxiom (ψ : Formula) : Prop :=
  ψ = axAddZero ∨ ψ = axAddAssoc ∨ ψ = axAddComm ∨ ψ = axAddEqOfLt ∨
  ψ = axZeroLe ∨ ψ = axZeroLtOne ∨ ψ = axOneLeOfZeroLt ∨ ψ = axAddLtAdd ∨
  ψ = axMulZero ∨ ψ = axMulOne ∨ ψ = axMulAssoc ∨ ψ = axMulComm ∨
  ψ = axMulLtMul ∨ ψ = axDistr ∨ ψ = axLtIrrefl ∨ ψ = axLtTrans ∨ ψ = axLtTri

-- induction instance for a formula φ whose induction variable is index 0:
-- φ(0) → (∀x, φ(x) → φ(x+1)) → ∀x φ(x)
def succInd (φ : Formula) : Formula :=
  imp (Formula.subst0 t0 φ)
    (imp (all (imp φ (Formula.subst0 (add (v 0) t1) φ))) (all φ))

def isInductionInstance (ψ : Formula) : Prop := ∃ φ : Formula, ψ = succInd φ

def paAxiom (ψ : Formula) : Prop := paMinusAxiom ψ ∨ isInductionInstance ψ

def PAprovable (φ : Formula) : Prop := Derivable paAxiom φ
def PAConsistent : Prop := ¬ PAprovable .bot

end NF185PA


