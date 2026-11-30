-- Prove2me | Definitions.hex_65.hex_46.Def_Physlib_Units_Dimension
-- name    : Physlib_Units_Dimension
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:33.693145+00:00
-- url     : https://prove2.me/theorems/65463ec2-8ea5-53f9-a60c-785d377aa235
-- title:
--   Dimensions over a basis of units
-- statement:
--   A physical dimension assigns a rational exponent to each dimension basis element. The module supplies the group operations and evaluation at a basis element.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/Dimension.lean#L1-L264

import Definitions.hex_41.hex_66.Def_Physlib_Units_Exponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Dimension

In this module we define the type `Dimension` which carries the dimension
of a physical quantity.

A `Dimension B` is parameterised by a *basis* `B` of base dimensions equipped with a
`DimensionBasis` representation. Each representation is additively equivalent to assigning an
`Exponent` to every base dimension `b : B`. The parameterisation is purely in
the dimensional *algebra*: `Dimension B` is a `CommGroup` for every represented basis `B`
(multiplication adds exponents, inversion negates them), so quantities can be typed by
dimensions over any basis. The commutative-group, `Exponent`- and `ℚ`-power structures, decidable
equality (`DecidableEq`), the base vectors `single b`, and the change-of-basis map
`extend` are all generic in `B`.

PhysLib's default basis is `LTMCTDimensionBase` — length, time, mass, charge,
temperature — whose projections and named generators (`L𝓭`, `T𝓭`, …) live in
`Physlib.Units.LTMCTDimensionBase`. It is *charge*-based with five generators, so it
is **not** the SI/ISQ base-quantity set; the ISQ set is `ISQDimensionBase`, and other
systems (Gaussian–CGS, natural units, …) are equally expressible as `Dimension B` for
a suitable basis `B`.

-/

@[expose] public section

/-!

## Defining dimensions

-/

/-- A choice of exponent-tuple representation for a basis `B`. Native addition on `Exponents`
is used for dimension multiplication, while `exponentEquiv` provides the basis-generic API. -/
class DimensionBasis (B : Type) where
  /-- The native tuple of exponents for this basis. -/
  Exponents : Type
  /-- The additive structure on native exponent tuples. -/
  [addCommGroup : AddCommGroup Exponents]
  /-- Native exponent tuples are additively equivalent to exponent functions on the basis. -/
  exponentEquiv : Exponents ≃+ (B → Dimension.Exponent)

attribute [instance_reducible, instance] DimensionBasis.addCommGroup

/-- A dimension over a represented basis `B`. PhysLib's default basis is
`LTMCTDimensionBase`. -/
structure Dimension (B : Type) [DimensionBasis B] where
  /-- The dimension's native exponent tuple. -/
  exponents : DimensionBasis.Exponents B

namespace Dimension

variable {B : Type} [DimensionBasis B]

/-- The exponent of a dimension at a base dimension. -/
def exponent (d : Dimension B) : B → Exponent :=
  DimensionBasis.exponentEquiv d.exponents

/-- Construct a dimension from an exponent function. -/
def ofFunction (f : B → Exponent) : Dimension B :=
  ⟨DimensionBasis.exponentEquiv.symm f⟩

@[ext]
lemma ext_definition_proof {d1 d2 : Dimension B} (h : ∀ b, d1.exponent b = d2.exponent b) : d1 = d2 := by
  cases d1
  cases d2
  congr
  apply DimensionBasis.exponentEquiv.injective
  funext b
  exact h b

instance : Mul (Dimension B) where
  mul d1 d2 := ⟨d1.exponents + d2.exponents⟩

@[simp]
lemma mul_exponent_definition_proof (d1 d2 : Dimension B) (b : B) :
    (d1 * d2).exponent b = d1.exponent b + d2.exponent b := by
  exact congrFun (map_add DimensionBasis.exponentEquiv d1.exponents d2.exponents) b

instance : One (Dimension B) where
  one := ⟨0⟩

@[simp]
lemma one_exponent_definition_proof (b : B) : (1 : Dimension B).exponent b = 0 := by
  exact congrFun (map_zero DimensionBasis.exponentEquiv) b

instance : CommGroup (Dimension B) where
  mul_assoc a b c := by
    ext x
    simp [add_assoc]
  one_mul a := by
    ext x
    simp
  mul_one a := by
    ext x
    simp
  inv d := ⟨-d.exponents⟩
  inv_mul_cancel a := by
    cases a with
    | mk exponents =>
        change Dimension.mk (-exponents + exponents) = Dimension.mk 0
        rw [neg_add_cancel]
  mul_comm a b := by
    ext x
    simp [add_comm]

instance : Pow (Dimension B) ℚ where
  pow d q := ofFunction fun b => d.exponent b * Exponent.ofRat q

/-- Raising a dimension to an `Exponent` power. Unlike the `ℚ`-valued power, this preserves
reducible arithmetic for concrete fractional exponents. -/
@[default_instance 10000]
instance : Pow (Dimension B) Exponent where
  pow d c := ofFunction fun b => d.exponent b * c

/-- Decidable equality of dimensions over a finite basis `B`. -/
instance [Fintype B] : DecidableEq (Dimension B) := fun d1 d2 =>
  decidable_of_iff (∀ b, d1.exponent b = d2.exponent b)
    ⟨fun h => Dimension.ext_definition_proof h, fun h _ => h ▸ rfl⟩

/-- The base-dimension vector for `b : B`: exponent `1` at `b`, `0` elsewhere. This
  is the generic analogue of the named generators `L𝓭`, `T𝓭`, … -/
def single [DecidableEq B] (b : B) : Dimension B := ofFunction (Pi.single b 1)

/-- Change of basis along a map `f : B → B'` of base dimensions: reindex a dimension
  over `B` into one over `B'` by placing each exponent at its image. For an embedding
  `f` (injective) this preserves every exponent (`extend_exponent_apply`), so a
  dimension in one system re-expresses faithfully in an extending one. -/
def extend {B' : Type} [DimensionBasis B'] [Fintype B] [DecidableEq B']
    (f : B → B') (d : Dimension B) : Dimension B' :=
  ofFunction fun b' => ∑ b, if f b = b' then d.exponent b else 0

end Dimension


