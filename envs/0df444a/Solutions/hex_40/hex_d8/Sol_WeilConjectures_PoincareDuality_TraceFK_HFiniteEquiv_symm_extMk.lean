-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_extMk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:53.691382+00:00
-- url     : https://prove2.me/submissions/a6bd60e4-65b7-4bc5-aa2f-354c5b0b110e

import Mathlib
import Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
import Theorems.hex_12.hex_d1.Thm_WeilConjectures_TraceFormula_Proj_mapExactFunctor_extMk
import Theorems.hex_0a.hex_73.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_mapExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_extMk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardFiniteHFiniteCocycleReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution)
open WeilConjectures.TraceFormula.Proj (mapExactFunctor_extMk)
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Cohomology along a finite map, on cocycles -/
theorem _root_.solution
    {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F)
    {n : ℕ} (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X n)
    (m : ℕ) (hm : n + 1 = m) (hc : c ≫ R.cocomplex.d n m = 0) :
    let Pp := smallEtalePushforward p
    let J := exactMappedInjectiveResolution Pp R
    let cQ := betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d n m = 0 := by
      change (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d n m) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    (HFiniteEquiv p F n).symm (R.extMk c m hm hc) = J.extMk cQ m hm hcQ := by
  intro Pp J cQ hcQ
  let ψ : (Pp.mapHomologicalComplex (.up ℕ)).obj R.cocomplex ⟶ J.cocomplex :=
    𝟙 J.cocomplex
  have hι : Pp.map (R.ι.f 0) ≫ ψ.f 0 = J.ι.f 0 := by
    change Pp.map (R.ι.f 0) ≫ 𝟙 _ =
      ((singleMapHomologicalComplex Pp (.up ℕ) 0).inv.app F).f 0 ≫ Pp.map (R.ι.f 0)
    have h := singleZero_coefficient_transport Pp F
      (Y := J.cocomplex.X 0) (Pp.map (R.ι.f 0))
    erw [CochainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp] at h
    exact (Category.comp_id _).trans h.symm
  have hmap := mapExactFunctor_extMk Pp R J ψ hι c m hm hc
  simp only [ψ, HomologicalComplex.id_f, Category.comp_id] at hmap
  rw [HFiniteEquiv_symm_mapExact p F n, hmap, InjectiveResolution.mk₀_comp_extMk]
  congr 1

end WeilConjectures.PoincareDuality.TraceFK
end

end
