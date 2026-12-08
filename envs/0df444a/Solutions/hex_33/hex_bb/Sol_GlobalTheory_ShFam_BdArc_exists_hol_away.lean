-- Prove2me | solution 1 for GlobalTheory.ShFam.BdArc.exists_hol_away
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:52.323317+00:00
-- url     : https://prove2.me/submissions/e58d9e39-472a-4b7b-8193-5fd61d88e3fd

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

theorem solution {A : Type} [CommRing A] (ψ : ℂ → (A →+* ℂ)) (V : Set ℂ)
    (hψ : ∀ b, DifferentiableOn ℂ (fun u => ψ u b) V) (a : A)
    (ha : ∀ u ∈ V, ψ u a ≠ 0) (u₀ : ℂ) (h₀ : u₀ ∈ V) :
    ∃ ev : ℂ → (Localization.Away a →+* ℂ),
      (∀ u ∈ V, (ev u).comp (algebraMap A _) = ψ u) ∧
        ∀ t, DifferentiableOn ℂ (fun u => ev u t) V := by
  classical
  let ev : ℂ → (Localization.Away a →+* ℂ) := fun u =>
    if hu : u ∈ V then
      IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr (ha u hu))
    else
      IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr (ha u₀ h₀))
  have hev : ∀ u ∈ V,
      (ev u).comp (algebraMap A (Localization.Away a)) = ψ u := by
    intro u hu
    simp [ev, hu]
  refine ⟨ev, hev, ?_⟩
  intro t
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a t
  have hrepr : ∀ u ∈ V, ev u t = ψ u b / (ψ u a) ^ n := by
    intro u hu
    have hu_eval : ∀ x : A,
        ev u (algebraMap A (Localization.Away a) x) = ψ u x :=
      fun x => RingHom.congr_fun (hev u hu) x
    apply (eq_div_iff (pow_ne_zero n (ha u hu))).2
    simpa only [map_mul, map_pow, hu_eval] using congrArg (ev u) hb
  exact ((hψ b).div ((hψ a).pow n)
    (fun u hu => pow_ne_zero n (ha u hu))).congr hrepr

#print axioms solution

example {A : Type} [CommRing A] (ψ : ℂ → (A →+* ℂ)) (V : Set ℂ)
    (hψ : ∀ b, DifferentiableOn ℂ (fun u => ψ u b) V) (a : A)
    (ha : ∀ u ∈ V, ψ u a ≠ 0) (u₀ : ℂ) (h₀ : u₀ ∈ V) :
    ∃ ev : ℂ → (Localization.Away a →+* ℂ),
      (∀ u ∈ V, (ev u).comp (algebraMap A _) = ψ u) ∧
        ∀ t, DifferentiableOn ℂ (fun u => ev u t) V :=
  solution ψ V hψ a ha u₀ h₀
