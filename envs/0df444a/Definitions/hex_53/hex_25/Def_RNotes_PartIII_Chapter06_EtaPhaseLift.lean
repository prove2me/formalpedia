-- Prove2me | Definitions.hex_53.hex_25.Def_RNotes_PartIII_Chapter06_EtaPhaseLift
-- name    : RNotes_PartIII_Chapter06_EtaPhaseLift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:01.712408+00:00
-- url     : https://prove2.me/theorems/53254cfb-3200-5b13-8cd5-c0a9653a758e
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaPhaseLift
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaPhaseLift` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaPhaseLift of the rnote repository at 70aab5fc.

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaPhaseLift
open Set

/-- A finite preconnected subset of a T1 space has at most one point. -/
theorem finite_preconnected_subsingleton {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {s : Set Y} (hs : IsPreconnected s) (hfin : s.Finite) : s.Subsingleton := by
  haveI : Finite s := hfin.to_subtype
  haveI : DiscreteTopology s := inferInstance
  haveI : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hsub : (Set.univ : Set s).Subsingleton := isPreconnected_univ.subsingleton
  intro a ha b hb
  have h : (⟨a, ha⟩ : s) = (⟨b, hb⟩ : s) := hsub (mem_univ _) (mem_univ _)
  exact congrArg Subtype.val h

/-- A continuous positive-order root-of-unity-valued map has constant phase on a preconnected set. -/
theorem root_phase_constant {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (m : ℕ) (hm : 0 < m) (f : X → ℂ)
    (hf : ContinuousOn f s) (hpow : ∀ x ∈ s, f x ^ m = 1)
    {x₀ : X} (hx₀ : x₀ ∈ s) : ∀ x ∈ s, f x = f x₀ := by
  let p : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C 1
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  have hfin : (f '' s).Finite := (Polynomial.finite_setOf_isRoot hp).subset (by
    rintro z ⟨x, hx, rfl⟩
    change Polynomial.IsRoot p (f x)
    simp only [Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hpow x hx, sub_self])
  have hsub := finite_preconnected_subsingleton (hs.image f hf) hfin
  intro x hx
  exact hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩

/-- Equal positive powers determine two nonvanishing continuous functions once one phase is fixed.
Nonvanishing is essential: crossing a common zero could otherwise switch the root. -/
theorem normalized_power_eqOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (m : ℕ) (hm : 0 < m) (f g : X → ℂ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hg₀ : ∀ x ∈ s, g x ≠ 0) (hpow : ∀ x ∈ s, f x ^ m = g x ^ m)
    {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : f x₀ = g x₀) : EqOn f g s := by
  have hratio : ∀ x ∈ s, (f x / g x) ^ m = 1 := by
    intro x hx
    rw [div_pow, hpow x hx, div_self (pow_ne_zero m (hg₀ x hx))]
  have hconst := root_phase_constant hs m hm (fun x => f x / g x)
    (hf.div hg hg₀) hratio hx₀
  intro x hx
  have h := hconst x hx
  change f x / g x = f x₀ / g x₀ at h
  rw [h₀, div_self (hg₀ x₀ hx₀)] at h
  exact (div_eq_one_iff_eq (hg₀ x hx)).mp h

/-- The exact24th-power phase normalization required when reusing eta24 transformations. -/
theorem normalized_twentyfourth_eqOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (f g : X → ℂ) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hg₀ : ∀ x ∈ s, g x ≠ 0) (hpow : ∀ x ∈ s, f x ^ 24 = g x ^ 24)
    {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : f x₀ = g x₀) : EqOn f g s :=
  normalized_power_eqOn hs 24 (by decide) f g hf hg hg₀ hpow hx₀ h₀

end RNotes.PartIII.Chapter06.EtaPhaseLift


