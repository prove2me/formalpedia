-- Prove2me | Definitions.hex_eb.hex_43.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegral
-- name    : WeilConjectures_TraceFormula_FinitenessSteinGenIntegral
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:42:13.965789+00:00
-- url     : https://prove2.me/theorems/eb43bbb5-060a-5fe6-bb12-87d6ec1cc11d
-- title:
--   Integrality of the complement and of its covers
-- statement:
--   The complement of $D_0$ is integral and $p$ is surjective; over $A_a$ the base-changed cover is nonempty and integral.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessDevissageP1
import Definitions.hex_5e.hex_db.Def_WeilConjectures_TraceFormula_FinitenessNormalRad

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Integrality of the complement and of its covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [IsDomain A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  [Etale p] [IsIntegral U']

include p in
lemma isIntegral_U : AlgebraicGeometry.IsIntegral (openCompl i0).toScheme := by
  have : Nonempty (openCompl i0).toScheme := ⟨p (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion (openCompl i0).ι

lemma surjective_p : Function.Surjective p := by
  have := isIntegral_U i0 p
  have hcl : IsClosed (Set.range p) := p.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range p) := p.isOpenMap.isOpen_range
  have hne : (Set.range p).Nonempty := ⟨_, (Nonempty.some inferInstance : U'), rfl⟩
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hcl, hop⟩ hne)

lemma nonempty_U'B_away {a : A} (ha : a ≠ 0) :
    Nonempty (U'B i0 p (Localization.Away a)) := by
  have := isIntegral_U i0 p
  have hU : IsOpen (Set.range (jCompl i0 ≫ P1.π A)) :=
    (jCompl i0 ≫ P1.π A).isOpenMap.isOpen_range
  have hD : IsOpen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
    (PrimeSpectrum.basicOpen a).isOpen
  have hne1 : (Set.range (jCompl i0 ≫ P1.π A)).Nonempty :=
    ⟨_, (Nonempty.some inferInstance : (openCompl i0).toScheme), rfl⟩
  have hne2 : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)).Nonempty :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [PrimeSpectrum.mem_basicOpen] using ha⟩
  obtain ⟨_, ⟨x, rfl⟩, hxa⟩ := nonempty_preirreducible_inter hU hD hne1 hne2
  obtain ⟨u, rfl⟩ := surjective_p i0 p x
  have hmem : u ∈ Set.range (pullback.fst p
      (pullback.fst (jCompl i0) (P1.bcMap A (Localization.Away a)))) := by
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, Scheme.Pullback.range_fst, Set.mem_preimage,
      ← P1.bcIso_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (P1.bcIso _ _).hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst, Set.mem_preimage]
    change (P1.π A) (jCompl i0 (p u)) ∈ Set.range (PrimeSpectrum.comap
      (algebraMap A (Localization.Away a)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
    exact hxa
  obtain ⟨w, -⟩ := hmem
  exact ⟨w⟩

lemma isIntegral_U'B_away {a : A} (ha : a ≠ 0) :
    AlgebraicGeometry.IsIntegral (U'B i0 p (Localization.Away a)) := by
  have := nonempty_U'B_away i0 p ha
  exact isIntegral_of_isOpenImmersion (pullback.fst p
    (pullback.fst (jCompl i0) (P1.bcMap A (Localization.Away a))))

variable {K : Type} [Field K] [Algebra K A]

end WeilConjectures.TraceFormula.Finiteness


