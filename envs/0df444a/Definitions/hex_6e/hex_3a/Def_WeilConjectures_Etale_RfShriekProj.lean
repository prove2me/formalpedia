-- Prove2me | Definitions.hex_6e.hex_3a.Def_WeilConjectures_Etale_RfShriekProj
-- name    : WeilConjectures_Etale_RfShriekProj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:04:13.423417+00:00
-- url     : https://prove2.me/theorems/6e3af520-c5a8-581d-b367-a6b61ce5588c
-- title:
--   Integrality of residue field extensions at points with values in a field
-- statement:
--   For a point $x$ of a scheme $X$ and a field map $\psi:\kappa(x)\to L$, the residue field map of the induced point $\operatorname{Spec}L\to X$ is integral iff $\psi$ is (`isIntegral_descResidueField_iff`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_d6.hex_a2.Def_WeilConjectures_Etale_RfShriekStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Integrality of residue field extensions at points with values in a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Additivity

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem isIntegral_descResidueField_iff {X : Scheme.{0}} {L : Type} [Field L] (x : X)
    (ψ : X.residueField x ⟶ CommRingCat.of L) :
    (X.descResidueField (Scheme.stalkClosedPointTo
      (Spec.map ψ ≫ X.fromSpecResidueField x))).hom.IsIntegral ↔ ψ.hom.IsIntegral := by
  have h : (Scheme.SpecToEquivOfField L X) (Spec.map ψ ≫ X.fromSpecResidueField x) = ⟨x, ψ⟩ :=
    (Scheme.SpecToEquivOfField L X).apply_symm_apply ⟨x, ψ⟩
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.1 h
  change X.descResidueField (Scheme.stalkClosedPointTo _) = _ at he
  rw [he, CommRingCat.hom_comp]
  have hs : Function.Surjective (X.residueFieldCongr e).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr e).hom).2
  exact ⟨fun h ↦ RingHom.IsIntegral.tower_top _ _ h,
    fun h ↦ RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ hs) h⟩

end WeilConjectures.Etale.RfShriek


