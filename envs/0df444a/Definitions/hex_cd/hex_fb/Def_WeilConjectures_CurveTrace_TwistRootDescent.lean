-- Prove2me | Definitions.hex_cd.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootDescent
-- name    : WeilConjectures_CurveTrace_TwistRootDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:17.813502+00:00
-- url     : https://prove2.me/theorems/cdfb4694-3162-5b38-8172-38912e79e7d5
-- title:
--   The fixed field of a finite-order automorphism twisting Frobenius, as an algebra over a subfield of the constants
-- statement:
--   Let $k$ be a finite field, $F_0$ a field of characteristic $p$ that is a $k$-algebra, $m,o>0$ integers with $\#k=(p^m)^o$, and $\gamma$ a ring automorphism of $F_0$ with $\gamma^o=1$ and $\gamma(a)^{p^m}=a$ for every $a\in k$ (viewed in $F_0$).
--
--   - `twistedField`: the subfield of $F_0$ fixed by $\gamma$ (an abbreviation).
--   - `gamma_fixes_small`: if $a\in k$ satisfies $a^{p^m}=a$, then $\gamma$ fixes $a$.
--   - `mem_twistedField_of_small`: such an $a$ lies in the fixed field.
--   - `smallConstants`: the subfield of $k$ of elements with $a^{p^m}=a$.
--   - `smallConstants_finite`: it is finite. Registered as an instance.
--   - `twistedAlgebra`: the algebra structure of the fixed field of $\gamma$ over `smallConstants`, induced by $k\to F_0$.
--
--   **Formalization Note.** $k$ is in `Type` and $F_0$ in an arbitrary universe; finiteness of $k$ is a `Fintype` instance. `twistedAlgebra` is a definition, not an instance. The hypotheses $o>0$, $m>0$ and the cardinality of $k$ are declared variables, used only where needed. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[CharP F₀ p]` is not a hypothesis of `twistedField`; `(hcard : Fintype.card k = (p ^ m) ^ o)` is not a hypothesis of `gamma_fixes_small`, `mem_twistedField_of_small`, `smallConstants`, `smallConstants_finite`, `twistedAlgebra`; `(hm : 0 < m)` is not a hypothesis of `gamma_fixes_small`, `mem_twistedField_of_small`, `smallConstants`, `smallConstants_finite`, `twistedAlgebra`; `(hγo : γ ^ o = 1)` is not a hypothesis of `twistedField`, `gamma_fixes_small`, `mem_twistedField_of_small`, `twistedAlgebra`; `(hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)` is not a hypothesis of `twistedField`, `smallConstants`, `smallConstants_finite`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

section Cyclic

variable {k : Type} {F₀ : Type u} [Field k] [Fintype k] [Field F₀] [Algebra k F₀]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)


abbrev _root_.WeilConjectures.CurveTrace.Twist.twistedField : Subfield F₀ := FixedPoints.subfield (Subgroup.zpowers γ) F₀

include hγk in

theorem _root_.WeilConjectures.CurveTrace.Twist.gamma_fixes_small (a : k) (ha : a ^ (p ^ m) = a) :
    γ (algebraMap k F₀ a) = algebraMap k F₀ a :=
  (iterateFrobenius F₀ p m).injective (by
    rw [iterateFrobenius_def, iterateFrobenius_def, hγk, ← map_pow, ha])

include hγk in
theorem _root_.WeilConjectures.CurveTrace.Twist.mem_twistedField_of_small (a : k) (ha : a ^ (p ^ m) = a) :
    algebraMap k F₀ a ∈ WeilConjectures.CurveTrace.Twist.twistedField γ := by
  rintro ⟨g, hg⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have h1 : γ (algebraMap k F₀ a) = algebraMap k F₀ a := WeilConjectures.CurveTrace.Twist.gamma_fixes_small p m γ hγk a ha
  have h2 : γ⁻¹ (algebraMap k F₀ a) = algebraMap k F₀ a := by
    conv_lhs => rw [← h1]
    exact γ.symm_apply_apply _
  change (γ ^ n) (algebraMap k F₀ a) = algebraMap k F₀ a
  clear hg
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [zpow_add_one, RingAut.mul_apply, h1, ih]
  | pred i ih => rw [zpow_sub_one, RingAut.mul_apply, h2, ih]


def _root_.WeilConjectures.CurveTrace.Twist.smallConstants [CharP k p] : Subfield k := (RingHom.id k).eqLocusField (iterateFrobenius k p m)

variable [CharP k p]

section Card

open Polynomial

variable (k)

end Card

instance _root_.WeilConjectures.CurveTrace.Twist.smallConstants_finite : Finite (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) := inferInstance

include hγk in

def _root_.WeilConjectures.CurveTrace.Twist.twistedAlgebra : Algebra (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨algebraMap k F₀ a, WeilConjectures.CurveTrace.Twist.mem_twistedField_of_small p m γ hγk a
        (by have := a.2; simpa [WeilConjectures.CurveTrace.Twist.smallConstants, RingHom.mem_eqLocusField, iterateFrobenius_def]
          using this.symm)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }

end Cyclic

section Root

end Root

end WeilConjectures.CurveTrace.Twist

end


