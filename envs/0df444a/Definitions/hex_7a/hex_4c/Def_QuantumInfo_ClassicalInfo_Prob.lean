-- Prove2me | Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
-- name    : QuantumInfo_ClassicalInfo_Prob
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:09.485879+00:00
-- url     : https://prove2.me/theorems/7a4cabc0-9439-53c2-9ba2-856958638334
-- title:
--   Real probabilities
-- statement:
--   A probability is a real number in the closed unit interval. This module provides its coercions and the needed operations and lemmas for convex combinations.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ClassicalInfo/Prob.lean#L1-L555

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Probabilities

This defines a type `Prob`, which is simply any real number in the interval O to 1.
This then comes with additional statements such as its application to convex sets, and
it makes useful type alias for functions that only make sense on probabilities.

A significant application is in the `Mixable` typeclass, also in this file, which is a
general notion of convex combination that applies to types as opposed to sets;
elements are `Mixable.mix`ed using `Prob`s.
-/

@[expose] public section

noncomputable section

open NNReal

open Classical

/-- `Prob` is a real number in the interval [0,1]. Similar to NNReal in many definitions, but this
  allows other nice things more 'safely' such as convex combination. -/
@[reducible]
def Prob : Type _ := unitInterval

namespace Prob

instance : Coe Prob ℝ := ⟨Subtype.val⟩

instance canLift : CanLift ℝ Prob Subtype.val fun r => 0 ≤ r ∧ r ≤ 1 :=
  Subtype.canLift _

instance instInhabited : Inhabited Prob where
  default := 0

/-- Override `ordConnectedSubsetConditionallyCompleteLinearOrder` (activated by `instInhabited`)
so that `ConditionallyCompleteLinearOrder Prob` agrees definitionally with
`CompleteLinearOrder Prob`.

This seems fixed in Mathlib master. -/
instance (priority := high) instConditionallyCompleteLinearOrder :
    ConditionallyCompleteLinearOrder Prob :=
  CompleteLinearOrder.toConditionallyCompleteLinearOrderBot.toConditionallyCompleteLinearOrder

@[simp, bound]
lemma zero_le_coe {p : Prob} : 0 ≤ (p : ℝ) :=
  p.2.1

@[simp, bound]
lemma coe_le_one {p : Prob} : (p : ℝ) ≤ 1 :=
  p.2.2

@[aesop safe apply (rule_sets := [Bound])]
lemma mem_unitInterval_of_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : x ∈ unitInterval :=
  ⟨h₀, h₁⟩

@[ext] protected lemma ext {n m : Prob} : (n : ℝ) = (m : ℝ) → n = m :=
  Subtype.ext

/-- Coercion `Prob → ℝ≥0`. -/
@[coe] def toNNReal : Prob → ℝ≥0 :=
  fun p ↦ ⟨p.val, zero_le_coe⟩

instance : Coe Prob ℝ≥0 := ⟨toNNReal⟩

instance canLiftNN : CanLift ℝ≥0 Prob toNNReal fun r => r ≤ 1 :=
  ⟨fun x hx ↦ ⟨⟨x, ⟨x.2, hx⟩⟩, rfl⟩⟩

/-- Subtract a probability from another. Truncates to zero, so this is often not great
to work with, for the same reason that Nat subtraction is a pain. But, it lets you write
`1 - p`, which is sufficiently useful on its own that this seems worth having. -/
instance instSub : Sub Prob where
  sub p q := ⟨(p - q) ⊔ (0 : ℝ), by
    simpa using le_add_of_le_of_nonneg p.2.2 q.2.1
  ⟩

lemma coe_sub (p q : Prob) : (p - q : Prob)  = (p.val - q.val) ⊔ (0 : ℝ) := by
  rfl

@[simp, norm_cast]
lemma coe_one_minus (p : Prob) : (1 - p : Prob) = 1 - (p : ℝ) := by
  simp [coe_sub]

lemma add_one_minus (p : Prob) : p.val + (1 - p).val = 1 := by
  simp

end Prob

universe u v

/-- A `Mixable T` typeclass instance gives a compact way of talking about the
  action of probabilities for forming linear combinations in convex spaces.
  The notation `p [ x₁ ↔ x₂ ]` means to take a convex
  combination, equal to `x₁` if `p=1` and to `x₂` if `p=0`.

  Mixable is defined by an "underlying" data type `U` with addition and scalar
  multiplication, and a bijection between the `T` and a convex set of `U`.
  For instance, in `Mixable (Distribution (Fin n))`, `U` is `n`-element vectors
  (which form the probability simplex, degenerate in one dimension). For
  `QuantumInfo.States.Mixed.MState` density matrices in quantum mechanics, which are
  PSD matrices of trace 1, `U` is the underlying matrix.

  Why not just stick with existing notions of `Convex`? `Convex` requires that
  the type already forms an `AddCommMonoid` and `Module ℝ`. But many types, such as `Distribution`,
  are not: there is no good notion of "multiplying a probability distribution by 0.3" to get another
  distribution. We can coerce the distribution nto, say, a vector or a function, but then we are not
  doing arithmetic with distributions. Accordingly, the expression `0.3 * distA + 0.7 * distB`
  cannot represent a distribution on its own. -/
class Mixable (U : outParam (Type u)) (T : Type v) [AddCommMonoid U] [Module ℝ U] where
  /-- Getter for the underlying data -/
  to_U : T → U
  /-- Proof that this getter is injective -/
  to_U_inj : ∀ {T₁ T₂}, to_U T₁ = to_U T₂ → T₁ = T₂
  /-- Proof that this image is convex -/
  convex : Convex ℝ (Set.range to_U)
  /-- Function to get a T from a proof that U is in the set. -/
  mkT : {u : U} → (∃ t, to_U t = u) → { t : T // to_U t = u }

namespace Mixable

variable {T U : Type*} [AddCommMonoid U] [Module ℝ U]

@[reducible]
def mix_ab [inst : Mixable U T] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x₁ x₂ : T) : T :=
  inst.mkT <| inst.convex
    (x := to_U x₁) (exists_apply_eq_apply _ _)
    (y := to_U x₂) (exists_apply_eq_apply _ _)
    ha hb hab

/-- `Mixable.mix` represents the notion of "convex combination" on the type `T`, afforded by the
  `Mixable` instance. It takes a `Prob`, that is, a `Real` between 0 and 1. For working directly
  with a Real, use `mix_ab`. -/
def mix [inst : Mixable U T] (p : Prob) (x₁ x₂ : T) : T :=
  inst.mix_ab p.zero_le_coe (1 - p).zero_le_coe p.add_one_minus x₁ x₂

@[simp]
lemma to_U_of_mkT [inst : Mixable U T] (u : U) {h} : inst.to_U (mkT (u := u) h).1 = u :=
  (mkT (u := u) h).2

notation p "[" x₁:80 "↔" x₂ "]" => mix p x₁ x₂

notation p "[" x₁:80 "↔" x₂ ":" M "]" => mix (inst := M) p x₁ x₂

/--When T is the whole space, and T is a suitable vector space over ℝ, we get a Mixable instance.-/
instance instUniv [AddCommMonoid T] [Module ℝ T] : Mixable T T where
  to_U := id
  to_U_inj := id
  convex := by
    convert convex_univ
    simp only [Set.range_id]
  mkT := fun _ ↦ ⟨_, rfl⟩

section pi

lemma instPi.lem_1 {D : Type*} {T U : D → Type*} [∀i, AddCommMonoid (U i)] [∀ i, Module ℝ (U i)]
    [inst : ∀i, Mixable (U i) (T i)]
    {u : (i : D) → U i} (h : ∃ (t : (i : D) → T i), (fun d => to_U (t d)) = u) (d : D) :
    ∃ (t : T d), to_U t = u d := by
  obtain ⟨t, h⟩ := h
  use t d
  exact congrFun h d

set_option backward.isDefEq.respectTransparency false in
variable {D : Type*} {T U : D → Type*} [∀i, AddCommMonoid (U i)] [∀ i, Module ℝ (U i)]
  [inst : ∀i, Mixable (U i) (T i)] in
/-- Mixable instance on Pi types. -/
instance instPi : Mixable ((i:D) → U i) ((i:D) → T i) where
  to_U x := fun d ↦ (inst d).to_U (x d)
  to_U_inj h := funext fun d ↦ (inst d).to_U_inj (congrFun h d)
  mkT := fun {u} h ↦ ⟨fun d ↦ (inst d).mkT (u := u d) (instPi.lem_1 h d),
    by funext d; simp⟩
  convex := by
    simp [Convex, StarConvex]
    intro f₁ f₂ a b ha hb hab
    use fun d ↦ (inst d).mix_ab ha hb hab (f₁ d) (f₂ d)
    funext d
    simp only [to_U_of_mkT, Pi.add_apply, Pi.smul_apply]

@[simp]
lemma val_mkT_instPi (D : Type*) [inst : Mixable U T] {u : D → U} (h : ∃ t, to_U t = u) :
    (instPi.mkT h).val = fun d ↦ (inst.mkT (instPi.lem_1 h d)).val :=
  rfl

@[simp]
lemma to_U_instPi (D : Type*) [inst : Mixable U T] {t : D → T} :
    (instPi).to_U t = fun d ↦ inst.to_U (t d) :=
  rfl

end pi

set_option backward.isDefEq.respectTransparency false in
/-- Mixable instances on subtypes (of other mixable types), assuming that they
 have the correct closure properties. -/
@[reducible]
def instSubtype {T : Type*} {P : T → Prop} (inst : Mixable U T)
    (h : ∀{x y:T},
      ∀⦃a b : ℝ⦄, (ha : 0 ≤ a) → (hb : 0 ≤ b) → (hab : a + b = 1) →
      P x → P y → P (inst.mix_ab ha hb hab x y))
    : Mixable U { t // P t} where
  to_U x := inst.to_U (x.val)
  to_U_inj h := Subtype.ext (inst.to_U_inj h)
  mkT := fun {u} h ↦ ⟨by
    have ⟨t,hu⟩ := inst.mkT (u := u) $ h.casesOn fun t h ↦ ⟨t, h⟩
    use t
    have ⟨t₁,ht₁⟩ := h
    exact (inst.to_U_inj $ hu.trans ht₁.symm) ▸ t₁.prop,
    by simp only [to_U_of_mkT]⟩
  convex := by
    have hi := inst.convex
    simp [Convex, StarConvex] at hi ⊢
    intro x hx y hy a b ha hb hab
    let ⟨z, hz⟩ := hi x y ha hb hab
    refine ⟨z, ⟨?_, hz⟩⟩
    convert h ha hb hab hx hy
    apply inst.to_U_inj
    convert hz
    simp only [to_U_of_mkT]

end Mixable

namespace Prob

/-- Probabilities `Prob` themselves are convex. -/
instance instMixable : Mixable ℝ Prob where
  to_U := Subtype.val
  to_U_inj := Prob.ext
  mkT := fun h ↦ ⟨⟨_, Exists.casesOn h fun t ht => ht ▸ t.prop⟩, rfl⟩
  convex := by
    simp [Convex, StarConvex]
    intro x hx0 hx1 y hy0 hy1 a b ha hb hab
    constructor
    · positivity
    · nlinarith

@[simp]
lemma to_U_mixable {T : Type*} [AddCommMonoid T] [SMul ℝ T] (t : Prob) : instMixable.to_U t = t.val :=
  rfl

@[simp]
lemma mkT_mixable (u : ℝ) (h : ∃ t : Prob, Mixable.to_U t = u) : Mixable.mkT h =
    ⟨⟨u,Exists.casesOn h fun t ht ↦ ht ▸ t.2⟩, rfl⟩ :=
  rfl

section negLog

open ENNReal

/-- Map a probability [0,1] to [0,+∞] with -log p. Special case that 0 maps to +∞ (not 0, as
  Real.log does). This makes it strictly antitone.
-/
noncomputable def negLog : Prob → ENNReal :=
  fun p ↦ if p = 0 then ∞ else .ofNNReal ⟨-Real.log p,
    Left.nonneg_neg_iff.mpr (Real.log_nonpos p.2.1 p.2.2)⟩

scoped notation "—log " => negLog

end negLog

end Prob


