-- Prove2me | Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
-- name    : WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:18.585222+00:00
-- url     : https://prove2.me/theorems/a83be172-e26d-561b-a59a-6fff82a7d2ad
-- title:
--   Base change of complexes is a quasi-isomorphism
-- statement:
--   Under the same hypothesis, the base change map of complexes `bcCx`, followed by the comparison of resolutions, is a quasi-isomorphism (`quasiIso_bcCx`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_70.hex_c2.Thm_WeilConjectures_TraceFormula_Proj_bcCx_extend
import Definitions.hex_00.hex_b8.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of complexes is a quasi-isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

theorem quasiIso_bcCx (hbc : ∀ q, IsIso (higherDirectImageBaseChange h q F)) :
    QuasiIso (bcCx h R.cochainComplex ≫ (cxPush f').map (ψZ (smallEtalePullback g') R R' ψ)) := by
  have := isIso_extendMapG_id (smallEtalePushforward f ⋙ smallEtalePullback g)
    ComplexShape.embeddingUpNat R.cocomplex
  have := isIso_extendMapG_id (smallEtalePushforward f') ComplexShape.embeddingUpNat R'.cocomplex
  rw [quasiIso_iff_of_arrow_mk_iso _
      (HomologicalComplex.extendMap (betaBC h R R' ψ) ComplexShape.embeddingUpNat)
      (Arrow.isoMk (asIso (mExt₁ R)) (asIso (mExt₂ R')) (WeilConjectures.TraceFormula.Proj.bcCx_extend h R R' ψ).symm),
    HomologicalComplex.quasiIso_extendMap_iff]
  exact quasiIso_betaBC h R R' ψ hψ hbc

end Int

end WeilConjectures.TraceFormula.Proj


