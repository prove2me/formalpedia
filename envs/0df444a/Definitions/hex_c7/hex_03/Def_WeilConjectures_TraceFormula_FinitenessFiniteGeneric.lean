-- Prove2me | Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteGeneric
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.188052+00:00
-- url     : https://prove2.me/theorems/c703543f-10fc-5d8d-9bcc-864dc0087cbe
-- title:
--   Hypotheses for the generic behaviour of finite pushforwards
-- statement:
--   - `IsPurelyInsepFactor β`: $\beta:C\to D$ is finite, injective, and every element of $D$ has a $q^n$-th power in $C$ for a prime $q$ zero in $C$.
--   - `RadicialPushforwardHyp`: pushforward along $\operatorname{Spec}\beta$ for such $\beta$ preserves finite locally constant sheaves.
--   - `GenericSepFactorHyp`: a finite map $R\to B$ of reduced rings, $R$ noetherian, factors near each minimal prime of $R$ as a finite étale map followed by an isomorphism or a purely inseparable factor.
--
--   **Formalization Note.** Localizations of noetherian rings are registered as noetherian.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_c0.Def_WeilConjectures_TraceFormula_FinitenessFiniteLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Hypotheses for the generic behaviour of finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- `β` is finite, injective and purely inseparable: some `q^n`-th power of each element lies in the image. -/
def IsPurelyInsepFactor {C D : CommRingCat.{u}} (β : C ⟶ D) : Prop :=
  β.hom.Finite ∧ Function.Injective β ∧
    ∃ q : ℕ, q.Prime ∧ (q : C) = 0 ∧ ∀ d : D, ∃ n : ℕ, d ^ (q ^ n) ∈ Set.range β

/-- Pushforward along a purely inseparable finite map preserves finite locally constant sheaves. -/
def RadicialPushforwardHyp : Prop :=
  ∀ (C D : CommRingCat.{u}) (β : C ⟶ D), IsPurelyInsepFactor β →
    ∀ G : SmallEtaleAbelianSheaf (Spec D), IsFiniteLocallyConstant G →
      IsFiniteLocallyConstant ((smallEtalePushforward (Spec.map β)).obj G)

/-- Finite maps of reduced rings factor generically as finite étale followed by purely inseparable. -/
def GenericSepFactorHyp : Prop :=
  ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [IsNoetherianRing R] [IsReduced R]
    [IsReduced B] [Module.Finite R B] (p : Ideal R), p ∈ minimalPrimes R →
    ∃ s ∉ p, ∃ (C : CommRingCat.{u}) (α : CommRingCat.of (Localization.Away s) ⟶ C)
      (β : C ⟶ CommRingCat.of (Localization.Away s ⊗[R] B)),
      α.hom.Finite ∧ α.hom.Etale ∧ (Function.Bijective β ∨ IsPurelyInsepFactor β) ∧
      α ≫ β = CommRingCat.ofHom
        (algebraMap (Localization.Away s) (Localization.Away s ⊗[R] B))

section Away

variable {R : Type u} [CommRing R]

/-- A localization `R_s` of a noetherian ring is noetherian. Registered as an instance. -/
instance instIsNoetherianRingAway (s : R) [IsNoetherianRing R] : IsNoetherianRing (Localization.Away s) :=
  IsLocalization.isNoetherianRing (Submonoid.powers s) _ inferInstance

lemma mem_range_SpecAway {p : Ideal R} [p.IsPrime] {s : R} (hs : s ∉ p) :
    (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))) := by
  change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away s)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
  exact hs

lemma mem_minimalPrimes_of_comap {s : R} {p : Ideal R} (hp : p ∈ minimalPrimes R)
    (w : PrimeSpectrum (Localization.Away s))
    (hw : w.asIdeal.comap (algebraMap R (Localization.Away s)) = p) :
    w.asIdeal ∈ minimalPrimes (Localization.Away s) := by
  have h := IsLocalization.minimalPrimes_map (Submonoid.powers s) (Localization.Away s)
    (⊥ : Ideal R)
  rw [Ideal.map_bot] at h
  change w.asIdeal ∈ (⊥ : Ideal (Localization.Away s)).minimalPrimes
  rw [h]
  change w.asIdeal.comap (algebraMap R (Localization.Away s)) ∈ (⊥ : Ideal R).minimalPrimes
  rw [hw]
  exact hp

end Away

lemma surjective_SpecQuotNil (B : Type u) [CommRing B] :
    Function.Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical B)))) := by
  intro x
  have hx : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical B))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_nilradical]
    trivial
  exact hx

end WeilConjectures.TraceFormula.Finiteness


