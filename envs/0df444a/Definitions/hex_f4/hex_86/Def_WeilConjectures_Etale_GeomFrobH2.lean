-- Prove2me | Definitions.hex_f4.hex_86.Def_WeilConjectures_Etale_GeomFrobH2
-- name    : WeilConjectures_Etale_GeomFrobH2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:59.706412+00:00
-- url     : https://prove2.me/theorems/f4867e33-f7e3-5f9c-9c68-18a744f150c6
-- title:
--   Transport of divisors along compatible field isomorphisms preserves degrees
-- statement:
--   Let $F/K$ and $F'/K'$ be function fields of curves over algebraically closed fields, $\rho:K\cong K'$ and $\psi:F\cong F'$ compatible isomorphisms. Transporting a divisor along $(\rho,\psi)$ preserves its degree (`degree_divTransport`), and so does the induced map on divisor class groups (`picDeg_picTransport`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of divisors along compatible field isomorphisms preserves degrees -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures
namespace Curve

open AlgebraicCurve

variable {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
  (ρ : K ≃+* K') (ψ : F ≃+* F') (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K' F' (ρ a))
  [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']

lemma degree_divTransport (D : Divisor K F) :
    Divisor.degree (divTransport ρ ψ hψ D) = Divisor.degree D := by
  have h : Divisor.degree.comp (divTransport ρ ψ hψ).toAddMonoidHom = Divisor.degree := by
    apply Finsupp.addHom_ext
    intro v m
    simp [divTransport, Finsupp.equivMapDomain_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed]
  exact DFunLike.congr_fun h D

lemma picDeg_picTransport (P : Pic K F) :
    picDeg K' F' (picTransport ρ ψ hψ P) = picDeg K F P := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective P
  rw [picTransport_mk, picDeg_mk, picDeg_mk, degree_divTransport]

end Curve

namespace Etale

set_option backward.isDefEq.respectTransparency.types false

section General

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
  [IsAlgClosed K] [IsAlgClosed K'] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
  [IsProper c] [IsProper c'] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)

end General

section Geom

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyIntegral f]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : AlgebraicClosure k) ≠ 0)
  {ζ : ℕ → AlgebraicClosure k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))
  (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)
  (hdivAll : letI := ffAlg (geomToSpec f);
    ∀ n : ℕ, n ≠ 0 → ∀ x : AlgebraicCurve.Pic0 (AlgebraicClosure k) (geom f).functionField,
      ∃ y, n • y = x)

end Geom

end Etale

end WeilConjectures


