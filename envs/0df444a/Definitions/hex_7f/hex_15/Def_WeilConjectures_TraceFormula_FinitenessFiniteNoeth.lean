-- Prove2me | Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteNoeth
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:07.14317+00:00
-- url     : https://prove2.me/theorems/7f15b5e4-0dce-5155-8ffe-125588b0f8c0
-- title:
--   Stratifications by locally constant pieces
-- statement:
--   - `LccStrata F Z`: $Z$ is a finite disjoint union of images of immersions on which $F$ is finite locally constant.
--   - `GenericStratumStep F`: every nonempty closed $Z$ contains a nonempty locally closed piece, with closed complement in $Z$, on which $F$ is finite locally constant.
--   - `GenericPushforwardLcc`: finite pushforwards of constructible sheaves over a noetherian reduced ring are finite locally constant near each minimal prime.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stratifications by locally constant pieces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Noeth

variable {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)

/-- `Z` is a finite disjoint union of immersed pieces on which `F` is finite locally constant. -/
def LccStrata (Z : Set X) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (T : ι → Scheme.{u}) (t : ∀ i, T i ⟶ X),
    (∀ i, IsImmersion (t i)) ∧ (∀ i, IsFiniteLocallyConstant ((smallEtalePullback (t i)).obj F)) ∧
    (Pairwise fun i k ↦ Disjoint (Set.range (t i)) (Set.range (t k))) ∧
    ⋃ i, Set.range (t i) = Z

/-- Each nonempty closed subset contains a nonempty piece, closed complement, on which `F` is finite locally constant. -/
def GenericStratumStep : Prop :=
  ∀ Z : TopologicalSpace.Closeds X, (Z : Set X).Nonempty →
    ∃ (T : Scheme.{u}) (t : T ⟶ X), IsImmersion t ∧
      IsFiniteLocallyConstant ((smallEtalePullback t).obj F) ∧
      (Set.range t).Nonempty ∧ Set.range t ⊆ Z ∧ IsClosed ((Z : Set X) \ Set.range t)

variable {F}

end Noeth

/-- Finite pushforwards of constructible sheaves are generically finite locally constant. -/
def GenericPushforwardLcc : Prop :=
  ∀ (R : CommRingCat.{u}) [IsNoetherianRing R] [IsReduced R] (p : Ideal R)
    (hp : p ∈ minimalPrimes R) {Y : Scheme.{u}} (π : Y ⟶ Spec R) [IsFinite π]
    (G : SmallEtaleAbelianSheaf Y), IsConstructibleTorsion G →
    ∃ (T : Scheme.{u}) (t : T ⟶ Spec R), IsOpenImmersion t ∧
      (⟨p, hp.1.1⟩ : PrimeSpectrum R) ∈ Set.range t ∧
      IsFiniteLocallyConstant ((smallEtalePullback t).obj ((smallEtalePushforward π).obj G))

lemma isOpen_image_specQuotNil (R : CommRingCat.{u}) {O : Set (Spec (.of (R ⧸ nilradical R)))}
    (hO : IsOpen O) :
    IsOpen (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))) '' O) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
  have hsurj : Function.Surjective q := by
    intro x
    have hx : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical R))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker, PrimeSpectrum.zeroLocus_nilradical]
      trivial
    exact hx
  have hbij : Function.Bijective q := ⟨q.isClosedEmbedding.injective, hsurj⟩
  have e : q '' O = (q '' Oᶜ)ᶜ := by
    rw [Set.image_compl_eq hbij, compl_compl]
  rw [e]
  exact (q.isClosedEmbedding.isClosedMap _ hO.isClosed_compl).isOpen_compl

end WeilConjectures.TraceFormula.Finiteness


