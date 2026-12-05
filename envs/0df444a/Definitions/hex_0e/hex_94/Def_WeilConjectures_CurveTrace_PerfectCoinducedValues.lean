-- Prove2me | Definitions.hex_0e.hex_94.Def_WeilConjectures_CurveTrace_PerfectCoinducedValues
-- name    : WeilConjectures_CurveTrace_PerfectCoinducedValues
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:35.668773+00:00
-- url     : https://prove2.me/theorems/0e94717b-dd0f-5b0e-a00b-fbc956fd6dac
-- title:
--   Coinduced modules as functions on the group
-- statement:
--   For a monoid $G$ and a $\mathbb Z/n$-module $N$: `algebra` $=\mathbb Z/n[G]$; `coinduced`: the coinduced $\mathbb Z/n[G]$-module $\operatorname{Hom}_{\mathbb Z/n}(\mathbb Z/n[G],N)$; `values`, `functional`, `fromValues` and `equiv`: it is identified with functions $G\to N$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coinduced modules as functions on the group -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.CoinducedValues

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) (G : Type) [Monoid G] (N : ModuleCat.{1} (ZMod n))

/-- The monoid algebra `ZMod n [G]`. -/
abbrev algebra := MonoidAlgebra (ZMod n) G
/-- The coinduced module of a `ZMod n`-module. -/
abbrev coinduced := (ModuleCat.coextendScalars (algebraMap (ZMod n) (algebra n G))).obj N

/-- The values on group elements of an element of the coinduced module. -/
def values (f : coinduced n G N) (g : G) : N :=
  (ModuleCat.CoextendScalars.equiv _ _ f) (MonoidAlgebra.single g 1 : algebra n G)

/-- An element of the coinduced module as a `ZMod n`-linear functional. -/
def functional (f : coinduced n G N) : algebra n G →ₗ[ZMod n] N := by
  let l := ModuleCat.CoextendScalars.equiv _ _ f
  let u : algebra n G →+ N :=
    { toFun a := l a
      map_zero' := l.map_zero
      map_add' a b := l.map_add a b }
  exact u.toZModLinearMap n

/-- The element of the coinduced module with prescribed values. -/
def fromValues (v : G → N) : coinduced n G N := by
  let l := (Finsupp.linearCombination (ZMod n) v).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod n) (S := ZMod n) (M := G)).toLinearMap
  let u : (ModuleCat.restrictScalars (algebraMap (ZMod n) (algebra n G))).obj
      (ModuleCat.of (algebra n G) (algebra n G)) →+ N :=
    { toFun a := l (show algebra n G from a)
      map_zero' := l.map_zero
      map_add' a b := l.map_add a b }
  exact (ModuleCat.CoextendScalars.equiv _ _).symm (u.toZModLinearMap n)

@[simp] theorem values_fromValues (v : G → N) (g : G) :
    values n G N (fromValues n G N v) g = v g := by
  simp [values, fromValues]

theorem fromValues_values (f : coinduced n G N) :
    fromValues n G N (values n G N f) = f := by
  have h : functional n G N (fromValues n G N (values n G N f)) = functional n G N f := by
    apply LinearMap.ext
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => exact values_fromValues n G N (values n G N f) g
    | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
    | smul r a ha => simpa only [map_smul] using congrArg (r • ·) ha
  apply (ModuleCat.CoextendScalars.equiv _ _).injective
  ext a
  exact congrArg (fun l : algebra n G →ₗ[ZMod n] N => l a) h

/-- The coinduced module identified with functions on the group. -/
def equiv : coinduced n G N ≃+ (G → N) where
  toFun := values n G N
  invFun := fromValues n G N
  left_inv := fromValues_values n G N
  right_inv v := funext (values_fromValues n G N v)
  map_add' f h := by funext g; simp [values]

end WeilConjectures.CurveTrace.CoinducedValues


