-- Prove2me | Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
-- name    : WeilConjectures_CurveTrace_PerfectWeightedCharacter
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:29.047708+00:00
-- url     : https://prove2.me/theorems/e50b7c43-8e97-52c2-af39-a797512eee0a
-- title:
--   The trace character of a module over a noncommutative algebra, weighted by a linear endomorphism
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (not necessarily commutative), $N$ an $A$-module that is finite projective over $k$, and $t$ an $A$-linear endomorphism of $N$. For a ring $R$, the trace quotient is $R/[R,R]$.
--
--   - `weightedRepresentationTrace`: the additive map $A\to k$ sending $a$ to the trace of the $k$-linear endomorphism $x\mapsto t(a\,x)$ of $N$.
--   - `coefficientEnd_commutes_lsmul`: $t$ commutes with multiplication by every $a\in A$, as $k$-linear endomorphisms of $N$. This statement does not require $N$ to be finite or projective over $k$.
--   - `weightedRepresentationTrace_mul_comm`: the weighted trace takes the same value on $ab$ and $ba$.
--   - `weightedOppositeCharacter`: the same map regarded as an additive map $A^{\mathrm{op}}\to k$.
--   - `commutators_le_weightedCharacter_ker`: it vanishes on the commutator subgroup of $A^{\mathrm{op}}$.
--   - `weightedCoefficientCharacter`: the induced additive map $A^{\mathrm{op}}/[A^{\mathrm{op}},A^{\mathrm{op}}]\to k$.
--
--   For $t=\mathrm{id}$ these are the unweighted versions of the bundle on the balanced trace; that comparison is not stated here.
--
--   **Formalization Note.** The trace is the Hattori–Stallings trace `hsTrace` of this project with values in $k/[k,k]$, identified with $k$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Module.Finite k N]` is not a hypothesis of `coefficientEnd_commutes_lsmul`; `[Module.Projective k N]` is not a hypothesis of `coefficientEnd_commutes_lsmul`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]

def _root_.WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace (t : N →ₗ[A] N) : A →+ k where
  toFun a := WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp (Algebra.lsmul k k N a)))
  map_zero' := by simp only [map_zero, LinearMap.comp_zero, WeilConjectures.CurveTrace.hsTrace_zero]
  map_add' a b := by simp only [map_add, LinearMap.comp_add, WeilConjectures.CurveTrace.hsTrace_add]

omit [Module.Finite k N] [Module.Projective k N] in
theorem _root_.WeilConjectures.CurveTrace.Balanced.coefficientEnd_commutes_lsmul (t : N →ₗ[A] N) (a : A) :
    (Algebra.lsmul k k N a).comp (t.restrictScalars k) =
      (t.restrictScalars k).comp (Algebra.lsmul k k N a) := by
  ext x
  exact (t.map_smul a x).symm

theorem _root_.WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace_mul_comm (t : N →ₗ[A] N) (a b : A) :
    WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k A N t (a * b) = WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k A N t (b * a) := by
  change WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp (Algebra.lsmul k k N (a * b)))) =
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp (Algebra.lsmul k k N (b * a))))
  rw [map_mul, map_mul]
  apply congrArg WeilConjectures.CurveTrace.traceQuotAddEquiv
  calc
    WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp ((Algebra.lsmul k k N a).comp (Algebra.lsmul k k N b))) =
        WeilConjectures.CurveTrace.hsTrace ((Algebra.lsmul k k N b).comp ((t.restrictScalars k).comp (Algebra.lsmul k k N a))) :=
      WeilConjectures.CurveTrace.hsTrace_comp_comm (Algebra.lsmul k k N b) ((t.restrictScalars k).comp (Algebra.lsmul k k N a))
    _ = WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp ((Algebra.lsmul k k N b).comp (Algebra.lsmul k k N a))) := by
      change WeilConjectures.CurveTrace.hsTrace (((Algebra.lsmul k k N b).comp (t.restrictScalars k)).comp (Algebra.lsmul k k N a)) = _
      rw [WeilConjectures.CurveTrace.Balanced.coefficientEnd_commutes_lsmul, LinearMap.comp_assoc]

def _root_.WeilConjectures.CurveTrace.Balanced.weightedOppositeCharacter (t : N →ₗ[A] N) : Aᵐᵒᵖ →+ k :=
  (WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k A N t).comp MulOpposite.opAddEquiv.symm.toAddMonoidHom

theorem _root_.WeilConjectures.CurveTrace.Balanced.commutators_le_weightedCharacter_ker (t : N →ₗ[A] N) :
    WeilConjectures.CurveTrace.commutatorAddSubgroup (R := Aᵐᵒᵖ) ≤ (WeilConjectures.CurveTrace.Balanced.weightedOppositeCharacter k A N t).ker := by
  rw [WeilConjectures.CurveTrace.commutatorAddSubgroup, AddSubgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  change WeilConjectures.CurveTrace.Balanced.weightedOppositeCharacter k A N t (a * b - b * a) = 0
  rw [map_sub]
  change WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k A N t (MulOpposite.unop b * MulOpposite.unop a) -
    WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k A N t (MulOpposite.unop a * MulOpposite.unop b) = 0
  rw [WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace_mul_comm, sub_self]

def _root_.WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter (t : N →ₗ[A] N) : WeilConjectures.CurveTrace.TraceQuot (R := Aᵐᵒᵖ) →+ k :=
  QuotientAddGroup.lift (WeilConjectures.CurveTrace.commutatorAddSubgroup (R := Aᵐᵒᵖ))
    (WeilConjectures.CurveTrace.Balanced.weightedOppositeCharacter k A N t) (WeilConjectures.CurveTrace.Balanced.commutators_le_weightedCharacter_ker k A N t)

end WeilConjectures.CurveTrace.Balanced

end


