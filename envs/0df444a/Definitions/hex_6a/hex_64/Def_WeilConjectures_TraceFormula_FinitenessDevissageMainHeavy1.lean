-- Prove2me | Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:19:12.47793+00:00
-- url     : https://prove2.me/theorems/6a64d6c2-51d0-5057-ab6b-1d060a034cef
-- title:
--   Existence of a trivializing cover
-- statement:
--   For $A$ a noetherian integrally closed domain and $L$ finite locally constant on $\mathbb P^1_A\setminus D_0$ killed by $n$, `TrivData i0 n L` is nonempty (`nonempty_trivData`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
import Definitions.hex_99.hex_6c.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy3
import Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Existence of a trivializing cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)

attribute [instance] TrivData.finite TrivData.etale TrivData.integral TrivData.fin

variable [IsDomain A] [IsIntegrallyClosed A]

theorem nonempty_trivData [IsNoetherianRing A] [Nonempty (openCompl i0).toScheme]
    (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) (hL : IsFiniteLocallyConstant L)
    (hnL : n • 𝟙 L = 0) : Nonempty (TrivData i0 n L) := by
  have : CompactSpace (openCompl i0).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : AlgebraicGeometry.IsNoetherian (openCompl i0).toScheme := ⟨⟩
  have := connectedSpace_U i0
  obtain ⟨U', p, hc, hf, he, hs, M, hM, ⟨e⟩⟩ := exists_finiteEtale_trivializing' L hL
  have : Nonempty U' := by
    obtain ⟨u⟩ := ‹Nonempty (openCompl i0).toScheme›
    obtain ⟨u', -⟩ := hs.surj u
    exact ⟨u'⟩
  have : IsLocallyNoetherian U' := LocallyOfFiniteType.isLocallyNoetherian p

  have : AlgebraicGeometry.IsIntegral U' := by
    refine isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk U'
      fun x ↦ ?_
    let eΓ : Γ(Spec (.of A), ⊤) ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Spec (.of A), ⊤) := MulEquiv.isDomain A eΓ.toMulEquiv
    have : IsIntegrallyClosed Γ(Spec (.of A), ⊤) := IsIntegrallyClosed.of_equiv eΓ.symm
    have : Smooth (p ≫ jCompl i0 ≫ P1.π A) := inferInstance
    exact (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
      (p ≫ jCompl i0 ≫ P1.π A) x).1
  let e' : (restr p).obj L ≅ const U' M := (restrIsoPullback p).app L ≪≫ e
  have : (restr p).Additive := Functor.additive_of_preserves_binary_products _
  have hc0 : n • 𝟙 (const U' M) = 0 := by
    have h1 : n • 𝟙 ((restr p).obj L) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hnL, Functor.map_zero]
    rw [← cancel_epi e'.hom, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp e'.hom, ← Preadditive.nsmul_comp, h1, zero_comp]
  exact ⟨{ U' := U', p := p, surj := hs, M := M, kill := nsmul_eq_zero_of_const n hc0, e := e' }⟩

section LES

variable {Y X X' : Scheme.{0}} (f : Y ⟶ X) (g : X' ⟶ X)
  {S : ShortComplex (SmallEtaleAbelianSheaf Y)} (hS : S.ShortExact)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ X'} {t : Spec (.of Ω') ⟶ X'}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s) (q : ℕ)

end LES

section Main

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))

end Main

end WeilConjectures.TraceFormula.Finiteness


