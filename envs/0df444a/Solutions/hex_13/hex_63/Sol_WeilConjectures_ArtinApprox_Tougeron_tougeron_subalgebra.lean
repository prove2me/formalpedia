-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Tougeron.tougeron_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:42.217163+00:00
-- url     : https://prove2.me/submissions/b9ed822a-ff6f-4ff2-95d4-abd172eb353b

import Mathlib
import Definitions.hex_20.hex_3f.Def_WeilConjectures_ArtinApprox_TougeronHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Tougeron.tougeron_subalgebra`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Tougeron

open MvPolynomial IsLocalRing

universe u

/-- Tougeron's lemma in a henselian subalgebra of $K[[x]]$ -/
theorem _root_.solution {K : Type*} [Field K] {n m h : ℕ}
    (R : Subalgebra K (MvPowerSeries (Fin n) K)) [HenselianLocalRing R]
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0)
    (f : Fin h → MvPolynomial (Fin n ⊕ Fin m) K) (col : Fin h → Fin m) (c : ℕ) (hc : c ≠ 0)
    (y₀ : Fin m → R)
    (hf : ∀ i, ∃ e : R, (e : MvPowerSeries (Fin n) K) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c ∧
      aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K)) (f i) =
        aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K))
          (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det ^ 2 * e) :
    ∃ y : Fin m → R,
      (∀ i, aeval (Sum.elim MvPowerSeries.X fun j ↦ (y j : MvPowerSeries (Fin n) K)) (f i) = 0) ∧
      (∀ j, ∃ e : R, (e : MvPowerSeries (Fin n) K) ∈
          Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c ∧
        (y j : MvPowerSeries (Fin n) K) - y₀ j =
          aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K))
            (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det * e) ∧
      ∀ j, j ∉ Set.range col → y j = y₀ j := by
  set 𝔵 : Ideal (MvPowerSeries (Fin n) K) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) with h𝔵
  let xR : Fin n → R := fun i ↦ ⟨MvPowerSeries.X i, hX i⟩
  have hval : ∀ (z : Fin m → R) (p : MvPolynomial (Fin n ⊕ Fin m) K),
      ((aeval (Sum.elim xR z) p : R) : MvPowerSeries (Fin n) K) =
        aeval (Sum.elim MvPowerSeries.X fun j ↦ (z j : MvPowerSeries (Fin n) K)) p := by
    intro z p
    change R.val _ = _
    rw [← AlgHom.comp_apply]
    congr 1
    exact MvPolynomial.algHom_ext fun v ↦ by cases v <;> simp [xR]
  let 𝔞 : Ideal R := (𝔵 ^ c).comap R.val
  have h𝔞 : 𝔞 ≤ maximalIdeal R := by
    intro e he
    rw [hmax]
    have h1 : (e : MvPowerSeries (Fin n) K) ∈ 𝔵 := Ideal.pow_le_self hc he
    have h2 : 𝔵 ≤ RingHom.ker (MvPowerSeries.constantCoeff (R := K) (σ := Fin n)) := by
      rw [h𝔵, Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
    exact h2 h1
  obtain ⟨y, hy, hyy, hyc⟩ := tougeron_param f col 𝔞 h𝔞 xR y₀ fun i ↦ by
    obtain ⟨e, he, hfe⟩ := hf i
    refine Ideal.mem_span_singleton_mul.mpr ⟨e, he, Subtype.val_injective ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hval, hval, hfe]
  refine ⟨y, fun i ↦ ?_, fun j ↦ ?_, hyc⟩
  · rw [← hval, hy i, ZeroMemClass.coe_zero]
  · obtain ⟨e, he, hye⟩ := Ideal.mem_span_singleton_mul.mp (hyy j)
    refine ⟨e, he, ?_⟩
    have := congrArg (fun r : R ↦ (r : MvPowerSeries (Fin n) K)) hye
    simp only [Subalgebra.coe_mul, hval, AddSubgroupClass.coe_sub] at this
    exact this.symm

end WeilConjectures.ArtinApprox.Tougeron
end

end
