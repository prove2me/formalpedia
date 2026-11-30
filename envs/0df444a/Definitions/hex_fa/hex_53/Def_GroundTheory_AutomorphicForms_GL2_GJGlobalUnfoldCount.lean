-- Prove2me | Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:38.218988+00:00
-- url     : https://prove2.me/theorems/fa53da1e-d842-4b99-941e-612ee8d8d698
-- title:
--   GJGlobal Unfold Count
-- statement:
--   Definitions and structural lemmas for GJGlobal Unfold Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
namespace GroundTheory.Automorphic.GJGlobal
noncomputable section
namespace Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
structure Hyp (ν : Measure V) (u : V → G) (L : AddSubgroup V) (D : Set V) (Λ : Subgroup G)
    (E : Set G) (S : G → V →+ V) : Prop where
  map_add : ∀ X Y, u (X + Y) = u X * u Y
  injective : Injective u
  measurable : Measurable u
  isAddFundamentalDomain : IsAddFundamentalDomain L D ν
  measurableSet_D : MeasurableSet D
  measurableSet_E : MeasurableSet E
  existsUnique : ∀ g : G, ∃! p : Λ, (p : G) * g ∈ E
  mem : ∀ ξ ∈ L, u ξ ∈ Λ
  conj : ∀ q ∈ Λ, ∀ Z, q⁻¹ * u Z * q = u (S q Z)
  mapsTo : ∀ q ∈ Λ, ∀ ξ ∈ L, S q ξ ∈ L
  measurePreserving : ∀ q ∈ Λ, MeasurePreserving (S q) ν ν
namespace Hyp
variable {ν : Measure V} {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G}
  {S : G → V →+ V}
theorem map_zero (h : Hyp ν u L D Λ E S) : u 0 = 1 := by
  have h0 := h.map_add 0 0
  rw [add_zero] at h0
  exact mul_eq_left.1 h0.symm
theorem map_neg (h : Hyp ν u L D Λ E S) (X : V) : u (-X) = (u X)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.map_add, neg_add_cancel, h.map_zero])
theorem S_S_inv (h : Hyp ν u L D Λ E S) {q : G} (hq : q ∈ Λ) (Z : V) : S q (S q⁻¹ Z) = Z := by
  apply h.injective
  rw [← h.conj q hq, ← h.conj q⁻¹ (inv_mem hq)]
  simp [mul_assoc]
def unipSubgroup (h : Hyp ν u L D Λ E S) : Subgroup Λ where
  carrier := {p | ∃ ξ ∈ L, u ξ = p}
  one_mem' := ⟨0, L.zero_mem, h.map_zero⟩
  mul_mem' := by
    rintro _ _ ⟨ξ, hξ, hξe⟩ ⟨η, hη, hηe⟩
    exact ⟨ξ + η, L.add_mem hξ hη, by rw [h.map_add, hξe, hηe]; rfl⟩
  inv_mem' := by
    rintro _ ⟨ξ, hξ, hξe⟩
    exact ⟨-ξ, L.neg_mem hξ, by rw [h.map_neg, hξe]; rfl⟩
def unipEquiv (h : Hyp ν u L D Λ E S) : L ≃ h.unipSubgroup :=
  Equiv.ofBijective (fun ξ => ⟨⟨u ξ, h.mem ξ ξ.2⟩, ⟨ξ, ξ.2, rfl⟩⟩)
    ⟨fun _ _ hξη => Subtype.ext (h.injective (congrArg (fun x : h.unipSubgroup => ((x : Λ) : G)) hξη)),
      fun ⟨_, ξ, hξ, hξe⟩ => ⟨⟨ξ, hξ⟩, Subtype.ext (Subtype.ext hξe)⟩⟩
def latticeEquiv (h : Hyp ν u L D Λ E S) {q : G} (hq : q ∈ Λ) : L ≃ L where
  toFun η := ⟨S q (-η), h.mapsTo q hq _ (L.neg_mem η.2)⟩
  invFun ξ := ⟨-S q⁻¹ ξ, L.neg_mem (h.mapsTo q⁻¹ (inv_mem hq) _ ξ.2)⟩
  left_inv η := by
    refine Subtype.ext ?_
    have := h.S_S_inv (inv_mem hq) (-(η : V))
    rw [inv_inv] at this
    show -S q⁻¹ (S q (-(η : V))) = η
    rw [this, neg_neg]
  right_inv ξ := by
    refine Subtype.ext ?_
    simp [h.S_S_inv hq]
end Hyp
section Counting
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
namespace Hyp
end Hyp
end Counting
section Integral
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
namespace Hyp
def weight (ν : Measure V) (u : V → G) (D : Set V) (E : Set G) (g : G) : ℝ≥0∞ :=
  ∫⁻ X in D, E.indicator 1 (u (-X) * g) ∂ν
end Hyp
end Integral
end Unfold
end
end GroundTheory.Automorphic.GJGlobal


