-- Prove2me | Definitions.hex_fc.hex_84.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclic
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:08.60784+00:00
-- url     : https://prove2.me/theorems/fc84ae72-000b-51b3-b390-f244836b3d06
-- title:
--   Injective $\mathbb Z/n$-module sheaves are acyclic as abelian sheaves
-- statement:
--   An injective sheaf of $\mathbb Z/n$-modules, viewed as an abelian sheaf, is acyclic for $\operatorname{Hom}(P,-)$ when $P$ has projective stalks, in particular for global sections.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injective $\mathbb Z/n$-module sheaves are acyclic as abelian sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Abelian WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)

theorem forget_injective_extAcyclic {X : Scheme.{0}} (P : SmallEtaleAbelianSheaf X)
    (hp : ∀ x : Discrete X, Projective (((Godement.fibres X).obj P).obj x))
    (I : Sheaves X n) [Injective I] :
    IsExtAcyclic P ((forgetFunctor X n).obj I) := by
  let F : Sheaves X n ⥤ SmallEtaleAbelianSheaf X := forgetFunctor X n
  let A := F.obj I
  let J : Sheaves X n := liftSheaf X n
    ⟨(Godement.step X).obj A, Godement.nsmul_step X (forget_killed X n I)⟩
  let u : I ⟶ J := F.preimage ((Godement.unit X).app A)
  have hu : F.map u = (Godement.unit X).app A := F.map_preimage _
  letI : Mono (F.map u) := by rw [hu]; infer_instance
  letI : Mono u := ⟨fun {T} f g w => F.map_injective (by
    apply (cancel_mono (F.map u)).1
    simpa only [← Functor.map_comp] using congrArg F.map w)⟩
  let r : J ⟶ I := Injective.factorThru (𝟙 I) u
  have hr : u ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) u
  have hJ : IsExtAcyclic P (F.obj J) :=
    Godement.family_extAcyclic_of_projective P hp ((Godement.fibres X).obj A)
  intro q
  apply subsingleton_of_forall_eq 0
  intro ξ
  have hξ : ξ = (ξ.comp (Ext.mk₀ (F.map u)) (add_zero _)).comp
      (Ext.mk₀ (F.map r)) (add_zero _) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      ← F.map_comp, hr, F.map_id, Ext.comp_mk₀_id]
  rw [hξ, (hJ q).elim (ξ.comp _ _) 0, Ext.zero_comp]

theorem underlyingNativeInjective_acyclic (I : Sheaves X n) [Injective I] :
    IsExtAcyclic (Godement.integralSheaf X) ((forgetFunctor X n).obj I) :=
  forget_injective_extAcyclic n (Godement.integralSheaf X)
    (Godement.projective_fibre_integralSheaf X) I

end WeilConjectures.CurveTrace.CoefficientComplex


