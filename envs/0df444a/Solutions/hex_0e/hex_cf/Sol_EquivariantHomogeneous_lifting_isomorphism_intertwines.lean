-- Prove2me | solution 1 for EquivariantHomogeneous.lifting_isomorphism_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:37:17.676311+00:00
-- url     : https://prove2.me/submissions/77739220-57e0-4743-b23a-c75d8a40fa00

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] {H : Subgroup G}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : CosetSection H) (ρ : Representation ℝ H V) :
    (∀ f : G ⧸ H → V, liftSection s ρ f ∈ mackey ρ) ∧
    (∀ f : G ⧸ H → V, unliftSection s (liftSection s ρ f) = f) ∧
    (∀ f' ∈ mackey ρ, liftSection s ρ (unliftSection s f') = f') ∧
    (∀ (g : G) (f' : G → V), f' ∈ mackey ρ → indG g f' ∈ mackey ρ) ∧
    (∀ (g₁ g₂ : G) (f : G ⧸ H → V), indC s ρ (g₁ * g₂) f = indC s ρ g₁ (indC s ρ g₂ f)) ∧
    (∀ f : G ⧸ H → V, indC s ρ 1 f = f) ∧
    (∀ (g : G) (f : G ⧸ H → V), indG g (liftSection s ρ f) = liftSection s ρ (indC s ρ g f)) := by
  classical
  have act (g : G) : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk g := by
    change QuotientGroup.mk (g * 1) = _
    rw [mul_one]
  have he (g : G) : (hElem s g : G) = (s.toFun (QuotientGroup.mk g))⁻¹ * g := by
    change (s.toFun (g • (QuotientGroup.mk (1 : G) : G ⧸ H)))⁻¹ * g * s.toFun (QuotientGroup.mk 1) = _
    rw [act, s.toFun_one, mul_one]
  have hrep (x : G ⧸ H) : hElem s (s.toFun x) = 1 := by
    apply Subtype.ext
    change (hElem s (s.toFun x) : G) = 1
    rw [he, s.mk_toFun, inv_mul_cancel]
  have hright (g : G) (h : H) : hElem s (g * h) = hElem s g * h := by
    apply Subtype.ext
    change (hElem s (g * (h : G)) : G) = (hElem s g : G) * h
    rw [he, he, QuotientGroup.mk_mul_of_mem g h.property, mul_assoc]
  have hprod (x : G ⧸ H) (a b : G) : hfun s x (a*b) = hfun s (b • x) a * hfun s x b := by
    apply Subtype.ext
    change (s.toFun ((a*b) • x))⁻¹ * (a*b) * s.toFun x =
      ((s.toFun (a • b • x))⁻¹ * a * s.toFun (b • x)) * ((s.toFun (b • x))⁻¹ * b * s.toFun x)
    rw [mul_smul]
    group
  have heprod (a b : G) : hElem s (a*b) = hfun s (QuotientGroup.mk b) a * hElem s b := by
    simpa only [hElem, act] using hprod (QuotientGroup.mk 1) a b
  have hone (x : G ⧸ H) : hfun s x 1 = 1 := by
    apply Subtype.ext
    change (s.toFun ((1 : G) • x))⁻¹ * 1 * s.toFun x = 1
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g h
    simp [liftSection, hright, QuotientGroup.mk_mul_of_mem g h.property, Module.End.mul_apply]
  · intro f
    funext x
    simp [unliftSection, liftSection, s.mk_toFun, hrep]
  · intro f hf
    funext g
    change ρ (hElem s g)⁻¹ (f (s.toFun (QuotientGroup.mk g))) = f g
    have dec : s.toFun (QuotientGroup.mk g) * (hElem s g : G) = g := by rw [he, mul_inv_cancel_left]
    exact (hf (s.toFun (QuotientGroup.mk g)) (hElem s g)).symm.trans (congrArg f dec)
  · intro g f hf u h
    simpa only [indG, mul_assoc] using hf (g⁻¹ * u) h
  · intro g₁ g₂ f
    funext x
    simp [indC, mul_smul, hprod, Module.End.mul_apply]
  · intro f
    funext x
    simp [indC, hone]
  · intro g f
    funext u
    change ρ (hElem s (g⁻¹ * u))⁻¹ (f (QuotientGroup.mk (g⁻¹ * u))) =
      ρ (hElem s u)⁻¹ (ρ (hfun s (QuotientGroup.mk u) g⁻¹)⁻¹ (f (g⁻¹ • QuotientGroup.mk u)))
    rw [heprod, mul_inv_rev, map_mul]
    rfl

end EquivariantHomogeneous
