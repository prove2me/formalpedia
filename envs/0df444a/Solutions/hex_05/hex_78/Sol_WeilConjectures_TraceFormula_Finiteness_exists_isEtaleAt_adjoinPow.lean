-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isEtaleAt_adjoinPow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:44.916456+00:00
-- url     : https://prove2.me/submissions/891e584e-72f8-40f0-9d83-d58c46782627

import Mathlib
import Definitions.hex_7b.hex_80.Def_WeilConjectures_TraceFormula_AdjoinPowSubalgebra
import Theorems.hex_32.hex_03.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_injective_of_isSeparable
import Theorems.hex_64.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_pow_mem_separableClosure
import Theorems.hex_82.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_isField_atPrime_of_minimal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isEtaleAt_adjoinPow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open IntermediateField

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

variable {R : Type u} [CommRing R]

section Fib

variable {B : Type u} [CommRing B] [Algebra R B]

attribute [local instance] Ideal.Quotient.field

set_option synthInstance.maxHeartbeats 400000 in

/-- High powers generate a generically étale subalgebra -/
theorem _root_.solution [IsReduced R] [IsReduced B] [Module.Finite R B] (p : Ideal R)
    [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    ∃ n : ℕ, ∀ (P : Ideal (adjoinPow (R := R) B (ringExpChar (Localization.AtPrime p)) n))
      [P.IsPrime], P.comap (algebraMap R _) = p → Algebra.IsEtaleAt R P := by
  let K := Localization.AtPrime p
  let _ : Field K := (isField_atPrime_of_minimal p hp).toField
  set q := ringExpChar K
  let E := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  let _ : Algebra K E := localizationAlgebra p.primeCompl B
  have : IsScalarTower R K E := isScalarTower_localizationAlgebra ..
  have : Module.Finite K E := inferInstance
  have : IsArtinianRing E := .of_finite K E
  have hn : ∀ M : MaximalSpectrum E, ∃ n : ℕ, ∀ y : E ⧸ M.asIdeal,
      y ^ q ^ n ∈ separableClosure K (E ⧸ M.asIdeal) :=
    fun M ↦ exists_pow_mem_separableClosure K _ q
  choose N hN using hn
  have : Fintype (MaximalSpectrum E) := Fintype.ofFinite _
  set n := Finset.univ.sup N with hn_def
  set C0 := adjoinPow (R := R) B q n with hC0
  refine ⟨n, fun P _ hP ↦ ?_⟩
  have hpow : ∀ (M : MaximalSpectrum E) (y : E ⧸ M.asIdeal),
      y ^ q ^ n ∈ separableClosure K (E ⧸ M.asIdeal) := by
    intro M y
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := N) (Finset.mem_univ M))
    rw [show n = N M + k from hk, pow_add, pow_mul]
    exact pow_mem (hN M y) _
  let A := Localization (Algebra.algebraMapSubmonoid C0 p.primeCompl)
  let _ : Algebra K A := localizationAlgebra p.primeCompl C0
  have : IsScalarTower R K A := isScalarTower_localizationAlgebra ..
  let ι : A →ₐ[K] E := IsLocalization.mapₐ p.primeCompl K A E C0.val
  have hι : Function.Injective ι :=
    IsLocalization.mapₐ_injective_of_injective _ _ _ _ C0.val Subtype.val_injective
  have hsep : ∀ (a : A) (M : Ideal E) [M.IsMaximal],
      IsSeparable K (Ideal.Quotient.mk M (ι a)) := by
    intro a M hM
    let ψ : E →+* E ⧸ M := Ideal.Quotient.mk M
    have hK : ∀ r : R, ψ (algebraMap R E r) ∈ separableClosure K (E ⧸ M) := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R K E]
      exact (separableClosure K (E ⧸ M)).algebraMap_mem _
    have hB : ∀ c ∈ C0, ψ (algebraMap B E c) ∈ separableClosure K (E ⧸ M) := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        rw [map_pow, map_pow]
        exact hpow ⟨M, hM⟩ _
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply]
        exact hK r
      | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
    obtain ⟨c, m, rfl⟩ := IsLocalization.exists_mk'_eq
      (Algebra.algebraMapSubmonoid C0 p.primeCompl) a
    obtain ⟨r, hr, hrm⟩ := m.2
    let y : Algebra.algebraMapSubmonoid B p.primeCompl := ⟨algebraMap R B r, r, hr, rfl⟩
    have hmy : ((m : C0) : B) = (y : B) := by
      rw [← hrm]
      rfl
    have hι' : ι (IsLocalization.mk' A c m) = IsLocalization.mk' E (c : B) y := by
      change IsLocalization.map (M := Algebra.algebraMapSubmonoid C0 p.primeCompl) E
        C0.val.toRingHom (Algebra.algebraMapSubmonoid_le_comap p.primeCompl C0.val)
        (IsLocalization.mk' A c m) = _
      rw [IsLocalization.map_mk' (M := Algebra.algebraMapSubmonoid C0 p.primeCompl) (S := A)]
      congr 1
      exact Subtype.ext hmy
    have hspec := congrArg ψ (IsLocalization.mk'_spec E (c : B) y)
    rw [map_mul] at hspec
    have hunit : IsUnit (ψ (algebraMap B E y)) := IsUnit.map ψ (IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B p.primeCompl) E y)
    rw [← mem_separableClosure_iff, hι', eq_div_of_mul_eq hunit.ne_zero hspec]
    refine div_mem (hB _ c.2) ?_
    rw [show (y : B) = algebraMap R B r from rfl, ← IsScalarTower.algebraMap_apply]
    exact hK r
  have hEt : Algebra.Etale K A := etale_of_injective_of_isSeparable ι hι hsep
  have : Algebra.FormallyEtale R A := Algebra.FormallyEtale.comp R K A
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid C0 p.primeCompl : Set C0) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrP
    apply hr
    rw [← hP]
    exact hrP
  have hle : Algebra.algebraMapSubmonoid C0 p.primeCompl ≤ P.primeCompl := fun x hx hxP ↦
    Set.disjoint_left.mp hdisj hx hxP
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe A (Localization.AtPrime P) _ _ hle
  have : IsScalarTower C0 A (Localization.AtPrime P) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A (Localization.AtPrime P) _ _ hle
  have : IsLocalization (P.primeCompl.map (algebraMap C0 A)) (Localization.AtPrime P) :=
    IsLocalization.isLocalization_of_submonoid_le A (Localization.AtPrime P) _ _ hle
  have : Algebra.FormallyEtale A (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization (P.primeCompl.map (algebraMap C0 A))
  have : IsScalarTower R A (Localization.AtPrime P) := by
    refine IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := Localization.AtPrime P) ?_
    rw [IsScalarTower.algebraMap_eq R C0 A, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq C0 A (Localization.AtPrime P),
      ← IsScalarTower.algebraMap_eq R C0 (Localization.AtPrime P)]
  exact Algebra.FormallyEtale.comp R A _

end Fib

end WeilConjectures.TraceFormula.Finiteness
end

end
