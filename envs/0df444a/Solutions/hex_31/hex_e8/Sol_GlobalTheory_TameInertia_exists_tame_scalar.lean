-- Prove2me | solution 1 for GlobalTheory.TameInertia.exists_tame_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:29.975041+00:00
-- url     : https://prove2.me/submissions/ae46aa61-db17-413b-a1f9-b0214d997915

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowSucc
import Definitions.hex_67.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaPowFixesOfCommutative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameInertia
theorem solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (Q : Ideal B) (π : B), π ∈ Q → (∀ x ∈ Q, ∃ c, x - c * π ∈ Q ^ 2) → ∀ ρ : B ≃ₐ[A] B, (∀ x, ρ x - x ∈ Q) → ∃ c : B, ∀ k : ℕ, ∀ x ∈ Q, (ρ ^ k) x - c ^ k * x ∈ Q ^ 2 := by
  intro A B _ _ _ Q π hπ hgen ρ hI
  have hmul : ∀ a b : B, a ∈ Q → b ∈ Q → a * b ∈ Q ^ 2 := fun a b ha hb => by
    rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  have hρQ : ∀ x ∈ Q, ρ x ∈ Q := fun x hx => by
    have := Q.add_mem (hI x) hx
    rwa [sub_add_cancel] at this
  have hρQ2 : ∀ y ∈ Q ^ 2, ρ y ∈ Q ^ 2 := fun y hy => by
    have h1 : Q.map (ρ : B →+* B) ≤ Q := Ideal.map_le_iff_le_comap.2 fun x hx => hρQ x hx
    have h2' : (Q ^ 2).map (ρ : B →+* B) ≤ Q ^ 2 := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 2
    exact h2' (Ideal.mem_map_of_mem _ hy)
  obtain ⟨c, hc⟩ := hgen (ρ π) (hρQ π hπ)
  have h1 : ∀ x ∈ Q, ρ x - c * x ∈ Q ^ 2 := fun x hx => by
    obtain ⟨d, hd⟩ := hgen x hx
    set w := x - d * π with hw
    have hx' : x = d * π + w := by rw [hw]; ring
    have e : ρ x - c * x = (ρ d - d) * ρ π + d * (ρ π - c * π) + (ρ w - c * w) := by
      rw [hx', map_add, map_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.add_mem _ (hmul _ _ (hI d) (hρQ π hπ)) (Ideal.mul_mem_left _ _ hc)) ?_
    exact Ideal.sub_mem _ (hρQ2 w hd) (Ideal.mul_mem_left _ _ hd)
  refine ⟨c, fun k => ?_⟩
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have e : (ρ ^ (k + 1)) x - c ^ (k + 1) * x =
        ρ ((ρ ^ k) x - c ^ k * x) + (ρ (c ^ k) - c ^ k) * ρ x + c ^ k * (ρ x - c * x) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub, map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hρQ2 _ (ih x hx)) (hmul _ _ (hI _) (hρQ x hx)))
      (Ideal.mul_mem_left _ _ (h1 x hx))
