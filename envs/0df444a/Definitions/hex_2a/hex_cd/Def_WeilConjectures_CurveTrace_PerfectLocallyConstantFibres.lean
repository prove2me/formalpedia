-- Prove2me | Definitions.hex_2a.hex_cd.Def_WeilConjectures_CurveTrace_PerfectLocallyConstantFibres
-- name    : WeilConjectures_CurveTrace_PerfectLocallyConstantFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:21.941171+00:00
-- url     : https://prove2.me/theorems/2acd1c0e-bdf0-5055-8c91-1815f3fffd5b
-- title:
--   Stalks of the sheaf of locally constant functions
-- statement:
--   For a geometric point $s$ with separably closed field and an abelian group $A$, `fibreIso s A`: the stalk at $s$ of the sheaf of locally constant $A$-valued functions is $A$, a germ $t$ going to its value at $s$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_df.Def_WeilConjectures_CurveTrace_ActionModulesStalks
import Definitions.hex_97.hex_bc.Def_WeilConjectures_CurveTrace_PerfectConstantFibres
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the sheaf of locally constant functions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU
open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.LocallyConstantFibres

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (A : Ab.{1})

local instance psi_fibre_iso :
    IsIso ((Scheme.pointSmallEtale s).presheafFiber.map (psiLC (X := X) A)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((Scheme.pointSmallEtale s).toPresheafFiber_map_bijective _)

/-- The stalk of locally constant functions identified with the group of values. -/
def fibreIso : (Scheme.pointSmallEtale s).sheafFiber.obj (LC A) ≅ A := by
  let Φ := Scheme.pointSmallEtale s
  exact (asIso (Φ.presheafFiber.map (psiLC (X := X) A))).symm ≪≫
    ConstantFibres.presheafIso Φ A

@[reassoc (attr := simp)] theorem germ_constant (V : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (psiLC A).app (op V) ≫ (Scheme.pointSmallEtale s).toPresheafFiber V x (LCpre A) ≫
      (fibreIso s A).hom = 𝟙 A := by
  change ((psiLC A).app (op V) ≫
    (Scheme.pointSmallEtale s).toPresheafFiber V x (LCpre A)) ≫
      (asIso ((Scheme.pointSmallEtale s).presheafFiber.map (psiLC A))).inv ≫
        (ConstantFibres.presheafIso (Scheme.pointSmallEtale s) A).hom = 𝟙 A
  rw [← (Scheme.pointSmallEtale s).toPresheafFiber_naturality, Category.assoc]
  change (Scheme.pointSmallEtale s).toPresheafFiber V x ((Functor.const X.Etaleᵒᵖ).obj A) ≫
    (asIso ((Scheme.pointSmallEtale s).presheafFiber.map (psiLC A))).hom ≫
      (asIso ((Scheme.pointSmallEtale s).presheafFiber.map (psiLC A))).inv ≫
        (ConstantFibres.presheafIso (Scheme.pointSmallEtale s) A).hom = 𝟙 A
  rw [Iso.hom_inv_id_assoc]
  exact ConstantFibres.germ_presheafIso _ _ V x

theorem fibreIso_germ (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (t : LocallyConstant V.left A) :
    (fibreIso s A).hom ((Scheme.pointSmallEtale s).toPresheafFiber V x (LCpre A) t) =
      t (x.left (default : Spec (.of Ω))) := by
  let a := t (x.left (default : Spec (.of Ω)))
  let V' := pcObj t a
  let k : V' ⟶ V := pcHom t a
  have hrange : Set.range x.left ⊆ Set.range (pcOpen t a).ι := by
    change Set.range (show Spec (.of Ω) ⟶ V.left from x.left) ⊆ _
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    change t (x.left p) = a
    rw [show p = (default : Spec (.of Ω)) from Subsingleton.elim _ _]
  let l := IsOpenImmersion.lift (pcOpen t a).ι x.left hrange
  have hl : l ≫ k.left = x.left := IsOpenImmersion.lift_fac _ _ _
  let x' : (Scheme.pointSmallEtale s).fiber.obj V' := Over.homMk l (by
    change l ≫ k.left ≫ V.hom = s
    rw [← Category.assoc, hl]
    exact Over.w x)
  have hx' : (Scheme.pointSmallEtale s).fiber.map k x' = x := Over.OverMorphism.ext hl
  have ht : (LCpre A).map k.op t = LocallyConstant.const V'.left a := by
    apply LocallyConstant.ext
    exact apply_pcHom t a
  have h := (Scheme.pointSmallEtale s).toPresheafFiber_w_apply k x' (LCpre A) t
  rw [hx', ht] at h
  rw [← h]
  exact congrArg (fun f : A ⟶ A => f.hom a) (germ_constant s A V' x')

end WeilConjectures.CurveTrace.LocallyConstantFibres


