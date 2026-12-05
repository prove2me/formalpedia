-- Prove2me | Definitions.hex_0e.hex_c0.Def_WeilConjectures_TraceFormula_FinitenessFiniteLcc
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteLcc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:00.821327+00:00
-- url     : https://prove2.me/theorems/0ec09cc3-2c57-5162-b783-51f894cf92b2
-- title:
--   Interiors of strata
-- statement:
--   In a noetherian quasi-sober space a maximal-generalization point of a locally closed set is in its interior; over an integral extension, points over a minimal prime have no proper generization; `intOpen S k` is the interior of the stratum $k$, over which $G$ stays finite locally constant (`isFiniteLocallyConstant_interior`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_f2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Interiors of strata -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma mem_interior_of_isLocallyClosed {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T] {y : T}
    (hy : ∀ y' : T, y' ⤳ y → y' = y) {E : Set T} (hE : IsLocallyClosed E) (hyE : y ∈ E) :
    y ∈ interior E := by
  obtain ⟨U, C, hU, hC, rfl⟩ := hE
  set Z := irreducibleComponent y
  have hZ : Z ∈ irreducibleComponents T := irreducibleComponent_mem_irreducibleComponents y
  have hZc : IsClosed Z := isClosed_irreducibleComponent

  have hZy : Z ⊆ closure {y} := by
    obtain ⟨η, hη⟩ := QuasiSober.sober isIrreducible_irreducibleComponent hZc
    have hyη : η ⤳ y := by
      rw [specializes_iff_mem_closure, hη.def]
      exact mem_irreducibleComponent
    rw [← hy η hyη, hη.def]
  have hα : (irreducibleComponents T).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let O : Set T := (⋃₀ (irreducibleComponents T \ {Z}))ᶜ
  have hO : IsOpen O := by
    change IsOpen (⋃₀ (irreducibleComponents T \ {Z}))ᶜ
    rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact hα.sdiff.isClosed_biUnion fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have hyO : y ∈ O := by
    rintro ⟨W, ⟨hW, hWZ⟩, hyW⟩
    have hZW : Z ⊆ W := hZy.trans
      ((isClosed_of_mem_irreducibleComponents W hW).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hyW))
    exact hWZ (Set.mem_singleton_iff.mpr (le_antisymm (hZ.2 hW.1 hZW) hZW))
  have hOZ : O ⊆ Z := by
    intro x hx
    have hx' : x ∈ ⋃₀ irreducibleComponents T := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨W, hW, hxW⟩ := hx'
    by_contra hxZ
    exact hx ⟨W, ⟨hW, fun h ↦ hxZ (by rw [Set.mem_singleton_iff] at h; rwa [h] at hxW)⟩, hxW⟩
  have hZC : Z ⊆ C := hZy.trans (hC.closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr hyE.2))
  exact mem_interior.mpr ⟨U ∩ O, fun x hx ↦ ⟨hx.1, hZC (hOZ hx.2)⟩, hU.inter hO, hyE.1, hyO⟩

section Ring

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

lemma eq_of_specializes_of_comap_eq [Algebra.IsIntegral R B] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) {y y' : PrimeSpectrum B}
    (hy : y.asIdeal.comap (algebraMap R B) = p) (h : y' ⤳ y) : y' = y := by
  have hle : y'.asIdeal ≤ y.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr h
  have hc : y'.asIdeal.comap (algebraMap R B) = p := by
    have h1 : y'.asIdeal.comap (algebraMap R B) ≤ p := hy ▸ Ideal.comap_mono hle
    exact le_antisymm h1 (hp.2 ⟨Ideal.IsPrime.comap _, bot_le⟩ h1)
  by_contra hne
  have hlt : y'.asIdeal < y.asIdeal := lt_of_le_of_ne hle (fun h ↦ hne (PrimeSpectrum.ext h))
  have := Ideal.IsIntegral.comap_lt_comap (R := R) hlt
  rw [hc, hy] at this
  exact lt_irrefl _ this

end Ring

/-- The interior of the stratum `k` of a stratification, as an open subscheme. -/
def intOpen {Y : Scheme.{u}} (S : ConstructibleEtaleStratification Y) (k : S.ι) : Y.Opens :=
  ⟨interior (Set.range (S.map k)), isOpen_interior⟩

theorem isFiniteLocallyConstant_interior {Y : Scheme.{u}} [IsReduced Y]
    (S : ConstructibleEtaleStratification Y) {G : SmallEtaleAbelianSheaf Y}
    (hS : ∀ k, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G)) (k : S.ι) :
    IsFiniteLocallyConstant ((smallEtalePullback (intOpen S k).ι).obj G) := by
  set W := intOpen S k
  let q := pullback.snd (S.map k) W.ι
  have hrange : Set.range q = Set.univ := by
    rw [Scheme.Pullback.range_snd, Set.eq_univ_iff_forall]
    intro w
    rw [Set.mem_preimage, Scheme.Opens.ι_apply]
    exact interior_subset w.2
  have hsurj : Function.Surjective q := Set.range_eq_univ.mp hrange
  have : Surjective q := ⟨hsurj⟩
  have : IsClosedImmersion q :=
    IsClosedImmersion.of_isPreimmersion q (by rw [hrange]; exact isClosed_univ)
  have : IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
  have : IsIso q := isIso_of_isClosedImmersion_of_surjective q
  have hw : inv q ≫ pullback.fst (S.map k) W.ι ≫ S.map k = W.ι := by
    rw [pullback.condition, IsIso.inv_hom_id_assoc]
  have h1 : IsFiniteLocallyConstant ((smallEtalePullback (inv q ≫ pullback.fst (S.map k) W.ι)).obj
      ((smallEtalePullback (S.map k)).obj G)) := isFiniteLocallyConstant_pullback _ (hS k)
  have h2 := (isFiniteLocallyConstant_iso
    ((smallEtalePullbackComp (inv q ≫ pullback.fst (S.map k) W.ι) (S.map k)).app G)).mpr h1
  rw [Category.assoc, hw] at h2
  exact h2

section Main

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [IsNoetherianRing R]
  [Module.Finite R B]

end Main

end WeilConjectures.TraceFormula.Finiteness


