-- Prove2me | Definitions.hex_93.hex_bd.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerf
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenPerf
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:57.285159+00:00
-- url     : https://prove2.me/theorems/93bda210-cf91-5f6f-9a65-fb06267e0a0d
-- title:
--   Finiteness and normality lemmas for integral closures
-- statement:
--   Quotients of a finite $k[X]$-algebra by an ideal containing a nonzero $g$ are finite over $k$ (`finite_quotient_of_finite`); the integral closure of $R$ in an integrally closed domain $D$, generically integral after inverting $g$, is integrally closed (`isIntegrallyClosed_integralClosure_of_away`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness and normality lemmas for integral closures -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

variable (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra k[X] F]
  [IsScalarTower k k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]

omit [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F] in

lemma finite_quotient_of_finite (S : Type) [CommRing S] [Algebra k[X] S] [Algebra k S]
    [IsScalarTower k k[X] S] [Module.Finite k[X] S] (g : k[X]) (hg : g ≠ 0) (J : Ideal S)
    (hJ : algebraMap k[X] S g ∈ J) : Module.Finite k (S ⧸ J) := by
  have h0 : (algebraMap k[X] S).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hq : (Ideal.Quotient.mk J).Finite :=
    RingHom.Finite.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hψ := hq.comp h0
  have hg0 : ∀ a ∈ Ideal.span {g}, (Ideal.Quotient.mk J).comp (algebraMap k[X] S) a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ _ hJ
  let φ := Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp (algebraMap k[X] S)) hg0
  have hφ : φ.Finite := RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _) (g := φ)
    (by rw [show φ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk J).comp (algebraMap k[X] S) from
      RingHom.ext fun _ ↦ Ideal.Quotient.lift_mk (Ideal.span {g}) _ hg0]; exact hψ)
  have : Module.Finite k (k[X] ⧸ Ideal.span {g}) := (AdjoinRoot.powerBasis hg).finite
  have h1 : (algebraMap k (k[X] ⧸ Ideal.span {g})).Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  have h2 : algebraMap k (S ⧸ J) = φ.comp (algebraMap k (k[X] ⧸ Ideal.span {g})) := by
    ext x
    change Ideal.Quotient.mk J (algebraMap k S x) =
      Ideal.Quotient.mk J (algebraMap k[X] S (algebraMap k k[X] x))
    rw [← IsScalarTower.algebraMap_apply]
  exact RingHom.finite_algebraMap.mp (h2 ▸ hφ.comp h1)

theorem isIntegrallyClosed_integralClosure_of_away (R D : Type) [CommRing R] [CommRing D]
    [IsDomain D] [IsIntegrallyClosed D] [Algebra R D] (g : R) (hg0 : algebraMap R D g ≠ 0)
    (hg : ∀ d : D, ∃ n : ℕ, IsIntegral R (algebraMap R D g ^ n * d)) :
    IsIntegrallyClosed (integralClosure R D) := by
  set N := integralClosure R D
  let K := FractionRing D
  have hinjD := IsFractionRing.injective D K
  have hinj : Function.Injective (algebraMap N K) := hinjD.comp Subtype.val_injective
  have : FaithfulSMul N K := (faithfulSMul_iff_algebraMap_injective N K).mpr hinj
  have hg1 : algebraMap R D g ∈ N := isIntegral_algebraMap
  have hgN : ∀ d : D, ∃ (n : ℕ) (y : N), (y : D) = algebraMap R D g ^ n * d := fun d ↦ by
    obtain ⟨n, hn⟩ := hg d
    exact ⟨n, ⟨_, hn⟩, rfl⟩
  have : IsFractionRing N K := by
    refine IsFractionRing.of_field N K fun z ↦ ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    obtain ⟨n, y, hy⟩ := hgN a
    obtain ⟨m, w, hw⟩ := hgN b
    refine ⟨⟨_, N.mul_mem (N.pow_mem hg1 m) y.2⟩, ⟨_, N.mul_mem (N.pow_mem hg1 n) w.2⟩, ?_⟩
    change algebraMap D K a / algebraMap D K b =
      algebraMap D K (algebraMap R D g ^ m * y) / algebraMap D K (algebraMap R D g ^ n * w)
    rw [hy, hw]
    have hG : algebraMap D K (algebraMap R D g) ≠ 0 := (map_ne_zero_iff _ hinjD).mpr hg0
    have hb' : algebraMap D K b ≠ 0 :=
      (map_ne_zero_iff _ hinjD).mpr (nonZeroDivisors.ne_zero hb)
    simp only [map_mul, map_pow]
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hG) (mul_ne_zero (pow_ne_zero _ hG) hb')),
      div_mul_eq_mul_div, div_eq_iff hb']
    ring
  rw [isIntegrallyClosed_iff K]
  intro x hx
  have hxD : IsIntegral D x := hx.tower_top
  obtain ⟨d, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hxD
  have : IsScalarTower R N K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap D K (algebraMap R D r)
    exact IsScalarTower.algebraMap_apply R D K r
  have hxR : IsIntegral R (algebraMap D K d) := isIntegral_trans (A := N) _ hx
  have hdR : IsIntegral R d :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R D K) hinjD).mp hxR
  exact ⟨⟨d, hdR⟩, rfl⟩

section Domain

variable (D : Type) [CommRing D] [IsDomain D] [Algebra k D] [Algebra k[X] D]
  [IsScalarTower k k[X] D] [Algebra.FiniteType k[X] D]

end Domain

end WeilConjectures.TraceFormula.Finiteness


