-- Prove2me | Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
-- name    : WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:35.820896+00:00
-- url     : https://prove2.me/theorems/7a5b6f91-a81e-59e5-91e6-19cddeccb915
-- title:
--   Separable polynomials over residue fields for an étale local splitting
-- statement:
--   For finite $A\to B$, a prime $P$ of $A$, a prime $q$ of $B$ over $P$ and a prime $Q$ of an étale $B$-algebra $C$ over $q$, there is a separable polynomial $h$ over the residue field of $P$ whose roots generate the residue field extensions involved (`exists_poly_ratPt`).
-- source:
--   Étale local structure of finite morphisms (EGA IV₄, §18); formulation of this project; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
import Theorems.hex_03.hex_e2.Thm_WeilConjectures_Etale_exists_separable_forall_splits_nonempty_algHom
import Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Separable polynomials over residue fields for an étale local splitting -/

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

set_option backward.isDefEq.respectTransparency false in

theorem exists_poly_ratPt (P : Ideal A) [P.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver P]
    (Q : Ideal C) [Q.IsPrime] [Q.LiesOver q] :
    ∃ h : P.ResidueField[X], h.Separable ∧
      ∀ (B₂ : Type u) [CommRing B₂] [Algebra B B₂] [Algebra A B₂] [IsScalarTower A B B₂]
        (q₂ : Ideal B₂) [q₂.IsPrime] [q₂.LiesOver q],
        have : q₂.LiesOver P := Ideal.LiesOver.trans q₂ q P
        (h.map (Ideal.ResidueField.map P q₂ (algebraMap A B₂) (q₂.over_def P))).Splits →
        ∃ ψ : C →+* q₂.ResidueField,
          ψ.comp (algebraMap B C) = (algebraMap B₂ q₂.ResidueField).comp (algebraMap B B₂) := by
  have : Q.LiesOver P := Ideal.LiesOver.trans Q q P
  let _ := Localization.AtPrime.algebraOfLiesOver P q
  let _ := Localization.AtPrime.algebraOfLiesOver q Q
  let _ := Localization.AtPrime.algebraOfLiesOver P Q
  have : Algebra.QuasiFiniteAt A q := inferInstance
  have : Module.Finite P.ResidueField q.ResidueField := inferInstance
  have : Algebra.IsAlgebraic P.ResidueField q.ResidueField := inferInstance
  have : Algebra.IsUnramifiedAt B Q := inferInstance
  have : Module.Finite q.ResidueField Q.ResidueField := inferInstance
  have : Algebra.IsSeparable q.ResidueField Q.ResidueField := inferInstance
  have : IsScalarTower P.ResidueField q.ResidueField Q.ResidueField := inferInstance
  obtain ⟨h, hs, hemb⟩ := exists_separable_forall_splits_nonempty_algHom.{u, u, u, u}
    P.ResidueField q.ResidueField Q.ResidueField
  refine ⟨h, hs, fun B₂ _ _ _ _ q₂ _ _ hspl ↦ ?_⟩
  have : q₂.LiesOver P := Ideal.LiesOver.trans q₂ q P
  let _ := Localization.AtPrime.algebraOfLiesOver q q₂
  let _ := Localization.AtPrime.algebraOfLiesOver P q₂
  have : IsScalarTower P.ResidueField q.ResidueField q₂.ResidueField := inferInstance
  have hmap : algebraMap P.ResidueField q₂.ResidueField =
      Ideal.ResidueField.map P q₂ (algebraMap A B₂) (q₂.over_def P) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply A P.ResidueField q₂.ResidueField,
      Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ν⟩ := hemb q₂.ResidueField (by rwa [hmap])
  refine ⟨ν.toRingHom.comp (algebraMap C Q.ResidueField), ?_⟩
  ext b
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← IsScalarTower.algebraMap_apply B C Q.ResidueField,
    IsScalarTower.algebraMap_apply B q.ResidueField Q.ResidueField, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply B B₂ q₂.ResidueField]

end RatPt

end WeilConjectures.Etale


