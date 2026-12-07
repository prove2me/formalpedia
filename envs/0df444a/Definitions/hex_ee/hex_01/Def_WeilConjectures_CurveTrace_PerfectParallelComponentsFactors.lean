-- Prove2me | Definitions.hex_ee.hex_01.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFactors
-- name    : WeilConjectures_CurveTrace_PerfectParallelComponentsFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:48.837392+00:00
-- url     : https://prove2.me/theorems/ee012831-a7cd-53a7-9e14-95ad30f668dd
-- title:
--   Fixed points of a map compatible with a labelling, sorted by fixed labels
-- statement:
--   Let $A$ and $I$ be sets, $\mathrm{label}\colon A\to I$ a map, $f\colon A\to A$ and $\sigma\colon I\to I$ maps with $\mathrm{label}(f(x))=\sigma(\mathrm{label}(x))$ for all $x$.
--
--   - `returnMap`: for $i\in I$ with $\sigma(i)=i$, the map induced by $f$ on the fibre $\{x\in A:\mathrm{label}(x)=i\}$.
--   - `fixedPointComponents`: a bijection between the set of fixed points of $f$ and the set of pairs $(i,x)$ where $i$ is a fixed point of $\sigma$ and $x$ is a fixed point of the return map on the fibre over $i$.
--
--   **Formalization Note.** A purely set-theoretic statement, in arbitrary universes; the bijection is given with explicit inverse.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open scoped DirectSum

namespace WeilConjectures.CurveTrace.ParallelComponents

section Points

variable {A I : Type*} (label : A → I) (f : A → A) (σ : I → I)
  (h : ∀ x, label (f x) = σ (label x))


def _root_.WeilConjectures.CurveTrace.ParallelComponents.returnMap (i : I) (hi : σ i = i) : {x : A // label x = i} → {x : A // label x = i} :=
  fun x => ⟨f x.val, (h x.val).trans ((congrArg σ x.property).trans hi)⟩


def _root_.WeilConjectures.CurveTrace.ParallelComponents.fixedPointComponents : Function.fixedPoints f ≃
    Σ i : Function.fixedPoints σ, Function.fixedPoints (WeilConjectures.CurveTrace.ParallelComponents.returnMap label f σ h i.val i.property) where
  toFun x := ⟨⟨label x.val, (h x.val).symm.trans (congrArg label x.property)⟩,
    ⟨⟨x.val, rfl⟩, Subtype.ext x.property⟩⟩
  invFun x := ⟨x.2.val.val, congrArg Subtype.val x.2.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩, ⟨⟨x, hx⟩, hf⟩⟩
    cases hx
    rfl

end Points

section Trace

end Trace

end WeilConjectures.CurveTrace.ParallelComponents

end


