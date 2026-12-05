-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.supportedTrace_higherZero_baseChange_of_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:25.153248+00:00
-- url     : https://prove2.me/submissions/279cd33d-bf4c-42cc-a02a-bbdb1946a5f1

import Mathlib
import Theorems.hex_f3.hex_0b.Thm_WeilConjectures_Etale_TraceFlat_supportedTrace_baseChange_of_coefficient
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.supportedTrace_higherZero_baseChange_of_coefficient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

private theorem transportZero {A B : Type*} [Category* A] [Category* B] (I : A ⥤ B)
    {x y z : A} {w₀ w₁ w₂ w₃ : B}
    {a : x ⟶ y} {t : y ⟶ z} {b : I.obj x ⟶ w₀} {e : I.obj y ⟶ w₁}
    {c₀ : w₀ ⟶ w₂} {c₁ : w₁ ⟶ w₃} {h₀ : w₀ ⟶ w₁} {h₁ : w₂ ⟶ w₃} {t' : w₃ ⟶ I.obj z}
    (ht : I.map t = e ≫ c₁ ≫ t') (hz : b ≫ h₀ = I.map a ≫ e)
    (hc : c₀ ≫ h₁ = h₀ ≫ c₁) :
    I.map (a ≫ t) = b ≫ c₀ ≫ h₁ ≫ t' := by
  rw [I.map_comp, ht, reassoc_of% hc, reassoc_of% hz]

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P)
  (p : P ⟶ Y)
  (j' : U' ⟶ P')
  (p' : P' ⟶ Y')
  [IsOpenImmersion j]
  [IsOpenImmersion j']
  [IsFinite p]
  [IsFinite p']
  {i : P' ⟶ P}
  {v : Y' ⟶ Y}
  (hP : IsPullback i p' p v)
  [Flat (j ≫ p)]
  [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')]
  [LocallyOfFinitePresentation (j' ≫ p')]
  (F : SmallEtaleAbelianSheaf Y)

local notation "D" => (Functor.obj (PB (j ≫ p) ⋙ shriek j) F)
local notation "D'" => (Functor.obj (PB (j' ≫ p') ⋙ shriek j') (Functor.obj (PB v) F))

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace commutes with base change, through $R^0p_*$ -/
theorem _root_.solution
    (c : (PB i).obj D ⟶ D')
    (hforget : (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      c ≫ (forgetSupport j' p').app ((PB v).obj F)) :
    (PB v).map ((higherDirectImageZeroIso p).hom.app D ≫ (supportedTrace j p).app F) =
      higherDirectImageBaseChange hP 0 D ≫
        (higherDirectImage p' 0).map c ≫ (higherDirectImageZeroIso p').hom.app D' ≫
        (supportedTrace j' p').app ((PB v).obj F) := by
  let B := PB v
  let Z := (higherDirectImageZeroIso p').hom
  let a := (higherDirectImageZeroIso p).hom.app D
  let b := higherDirectImageBaseChange hP 0 D
  let e := (bcMap hP).app D
  let t := (supportedTrace j p).app F
  let t' := (supportedTrace j' p').app (B.obj F)
  have ht : B.map t = e ≫ (PF p').map c ≫ t' :=
    supportedTrace_baseChange_of_coefficient j p j' p' hP F c hforget
  have hz : b ≫ Z.app ((PB i).obj D) = B.map a ≫ e :=
    TraceFormula.Proj.higherDirectImageBaseChange_zero hP
  have hc : (higherDirectImage p' 0).map c ≫ Z.app D' =
      Z.app ((PB i).obj D) ≫ (PF p').map c :=
    Z.naturality c
  change B.map (a ≫ t) = b ≫ (higherDirectImage p' 0).map c ≫ Z.app D' ≫ t'
  exact transportZero B ht hz hc

end WeilConjectures.Etale.TraceFlat
end

end
