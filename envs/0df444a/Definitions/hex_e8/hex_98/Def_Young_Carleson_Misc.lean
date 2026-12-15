-- Prove2me | Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
-- name    : Young_Carleson_Misc
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:53.808051+00:00
-- url     : https://prove2.me/theorems/e89844e7-14f6-5946-a349-b9b3a844f699
-- title:
--   Carleson project: Misc
-- statement:
--   Definitions and instances from the Carleson formalisation project (https://github.com/fpvandoorn/carleson, Apache 2.0, commit d72f761), file `Misc`, vendored as a dependency of Young's convolution inequality.
--
--   This bundle declares:
--
--   - `EquivalenceOn.refl`: An equivalence relation on the set $s$.
--   - `EquivalenceOn.setoid`: The setoid defined from an equivalence relation on a set.
--   - `EquivalenceOn.out`: An arbitrary representative of $x$ w.r.t. the equivalence relation $r$.
--   - `EquivalenceOn.reprs`: The set of representatives of an equivalence relation on a set.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/Misc.lean

import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

section

/-! # Miscellaneous additions to mathlib, to be sorted

* This file can import all ToMathlib files.
* If adding more than a few results, please put them in a more appropriate file in ToMathlib.

Upstreaming status: need to split up this file (according to the lemmas' future location)
Most lemmas look ready to be upstreamed; some will require small tweaks.
-/

open Function Set
open scoped ENNReal

-- todo: rename and protect `Real.RCLike`

namespace Real
-- to Mathlib.Analysis.SpecialFunctions.Log.Base


end Real

section ENNReal

open ENNReal





/-! ## `ENNReal` manipulation lemmas -/











-- TODO: this helper lemma may be useful in other places to, for instance in `HardyLittlewood.lean`


end ENNReal

section NNReal




end NNReal


namespace Function
section support







end support
end Function

namespace MeasureTheory






/-! ## Partitioning an interval -/




/-! ## Averaging -/

-- Named for consistency with `lintegral_add_left'`
-- Maybe add laverage/laverage theorems for all the other lintegral_add statements?


-- Named for consistency with `lintegral_mono'`




-- The following two lemmas are unused

-- Named for consistency with `lintegral_add_left'`
-- Maybe add laverage/setLaverage theorems for all the other lintegral_add statements?


-- Named for consistency with `setLintegral_mono'`




end MeasureTheory

namespace MeasureTheory
variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : Set α}
  {F : Type*} [NormedAddCommGroup F]

attribute [fun_prop] Continuous.comp_aestronglyMeasurable
  AEStronglyMeasurable.mul AEStronglyMeasurable.prodMk
  AEMeasurable.restrict AEStronglyMeasurable.restrict
  AEStronglyMeasurable.const_smul AEStronglyMeasurable.const_smul'
  AEStronglyMeasurable.smul_const
  AEStronglyMeasurable.mul AEStronglyMeasurable.add
  AEStronglyMeasurable.mul_const AEStronglyMeasurable.const_mul
  AEStronglyMeasurable.inv AEStronglyMeasurable.div
attribute [gcongr] Measure.AbsolutelyContinuous.prod -- todo: also add one-sided versions for gcongr
attribute [fun_prop] AEStronglyMeasurable.comp_measurable
attribute [fun_prop] StronglyMeasurable.measurable











section eLpNorm

variable {p : ℝ≥0∞}

open NNReal ENNReal NormedSpace MeasureTheory Set Filter Topology Function

















end eLpNorm

namespace MemLp

variable {p : ℝ≥0∞}


end MemLp



end MeasureTheory

section

open MeasureTheory Bornology
variable {E X : Type*} {p : ℝ≥0∞} [NormedAddCommGroup E] [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → E}

---- now obsolete -> `BoundedCompactSupport.memLp`
-- lemma _root_.HasCompactSupport.memLp_of_isBounded (hf : HasCompactSupport f)
--     (h2f : IsBounded (range f))
--     (h3f : AEStronglyMeasurable f μ) {p : ℝ≥0∞} : MemLp f p μ := by
--   obtain ⟨C, hC⟩ := h2f.exists_norm_le
--   simp only [mem_range, forall_exists_index, forall_apply_eq_imp_iff] at hC
--   exact hf.memLp_of_bound h3f C <| .of_forall hC

end

/-! ## `EquivalenceOn` -/

/-- An equivalence relation on the set `s`. -/
structure EquivalenceOn {α : Type*} (r : α → α → Prop) (s : Set α) : Prop where
  /-- An equivalence relation is reflexive: `x ~ x` -/
  refl  : ∀ x ∈ s, r x x
  /-- An equivalence relation is symmetric: `x ~ y` implies `y ~ x` -/
  symm  : ∀ {x y}, x ∈ s → y ∈ s → r x y → r y x
  /-- An equivalence relation is transitive: `x ~ y` and `y ~ z` implies `x ~ z` -/
  trans : ∀ {x y z}, x ∈ s → y ∈ s → z ∈ s → r x y → r y z → r x z

namespace EquivalenceOn

variable {α : Type*} {r : α → α → Prop} {s : Set α} {hr : EquivalenceOn r s} {x y : α}

variable (hr) in
/-- The setoid defined from an equivalence relation on a set. -/
protected def setoid : Setoid s where
  r x y := r x y
  iseqv := {
    refl := fun x ↦ hr.refl x x.2
    symm := fun {x y} ↦ hr.symm x.2 y.2
    trans := fun {x y z} ↦ hr.trans x.2 y.2 z.2
  }



open Classical in
variable (hr) in
/-- An arbitrary representative of `x` w.r.t. the equivalence relation `r`. -/
protected noncomputable def out (x : α) : α :=
  if hx : x ∈ s then (Quotient.out (s := hr.setoid) ⟦⟨x, hx⟩⟧ : s) else x













variable (hr) in
/-- The set of representatives of an equivalence relation on a set. -/
def reprs : Set α := hr.out '' s







end EquivalenceOn

namespace Set.Finite



end Set.Finite





namespace ENNReal











end ENNReal

namespace Set

section Indicator

open ComplexConjugate











end Indicator

end Set

section Norm

open Complex

-- TODO: add enorm analogues of these lemmas when not present yet;
-- the first one will require a new class `ENormOneClass` (and maybe generalising much of
-- mathlib's lemmas to that class, as appropriate).

-- for mathlib?


-- TODO: which of these lemmas have been upstreamed to mathlib already?





end Norm

section BddAbove
-- move near BddAbove.range_add if that imports Finset.sum

variable {ι ι' α M : Type*} [Preorder M]







-- TODO: should there be enorm versions of these lemmas?

open Bornology






end BddAbove

namespace MeasureTheory

open Metric Bornology
variable {𝕜 : Type*} [RCLike 𝕜] {X α : Type*}

-- TODO: can this be moved to HasCompactSupport? should it move there, when upstreaming?
namespace HasCompactSupport

variable [Zero α] {f : X → α}

variable [PseudoMetricSpace X] [ProperSpace X]





end HasCompactSupport

namespace Integrable

variable [MeasureSpace X]

-- must be in mathlib but can't find it


end Integrable



-- Currently unused.
-- The assumption `int_f` can likely be removed, as otherwise the integral is zero.


-- Analogous to `MeasureTheory.integral_smul_const` in Mathlib


end MeasureTheory

namespace ENNReal



-- Analogous to `ENNReal.ofReal_pow` in Mathlib
-- Currently unused


end ENNReal


--TODO: to mathlib








namespace MeasureTheory





end MeasureTheory


