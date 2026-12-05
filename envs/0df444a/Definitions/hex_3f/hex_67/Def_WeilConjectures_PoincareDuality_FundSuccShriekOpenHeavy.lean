-- Prove2me | Definitions.hex_3f.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccShriekOpenHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccShriekOpenHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:44.490669+00:00
-- url     : https://prove2.me/theorems/3f67cc7f-f751-5c5d-bf25-b24534a9a60c
-- title:
--   Higher direct images and extension by zero along an open
-- statement:
--   For an open $\iota$ in a pullback square: base change $\iota^*R^qf_*\cong R^q(f_T)_*a^*$ (`openBCIso`) and the comparison map $\iota_!R^q(f_T)_*\to R^qf_*a_!$ (`openLocMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d6.hex_a2.Def_WeilConjectures_Etale_RfShriekStalk
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images and extension by zero along an open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Vanish

variable {C : Type} [CommRing C] (D : ElemFibData C) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of C))

variable {T : Scheme.{0}} (ι : T ⟶ Spec (.of C)) [IsOpenImmersion ι] {P' : Scheme.{0}}
  {a : P' ⟶ D.X} {fT : P' ⟶ T} (h : IsPullback a fT D.f ι) [IsOpenImmersion a]

end Vanish

section Map

variable {C : Type} [CommRing C] (D : ElemFibData C) {T : Scheme.{0}} (ι : T ⟶ Spec (.of C))
  [IsOpenImmersion ι] {P' : Scheme.{0}} {a : P' ⟶ D.X} {fT : P' ⟶ T} (h : IsPullback a fT D.f ι)
  [IsOpenImmersion a] [QuasiCompact fT] [QuasiSeparated fT] (q : ℕ)

/-- Higher direct images commute with restriction to an open. -/
def openBCIso : higherDirectImage D.f q ⋙ smallEtalePullback ι ≅
    smallEtalePullback a ⋙ higherDirectImage fT q :=
  have : IsIso (higherDirectImageBaseChangeNat h q) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun G ↦
      ShStalk.isIso_higherDirectImageBaseChange_of_etale h q G
  asIso (higherDirectImageBaseChangeNat h q)

/-- The comparison map before extension by zero. -/
def openLocPre : higherDirectImage fT q ⟶ (shriek a ⋙ higherDirectImage D.f q) ⋙ restr ι :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight ((shriekAdj a).unit ≫
      Functor.whiskerLeft (shriek a) (restrIsoPullback a).hom) (higherDirectImage fT q) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (shriek a) (openBCIso D ι h q).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerLeft (shriek a ⋙ higherDirectImage D.f q) (restrIsoPullback ι).inv

/-- The comparison map `ι_! ∘ R^q f_{T*} ⟶ R^q f_* ∘ a_!`. -/
def openLocMap : higherDirectImage fT q ⋙ shriek ι ⟶ shriek a ⋙ higherDirectImage D.f q :=
  Functor.whiskerRight (openLocPre D ι h q) (shriek ι) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (shriekAdj ι).counit ≫ (Functor.rightUnitor _).hom

/-- The comparison map before extension by zero is an isomorphism. Registered as an instance. -/
instance isIso_openLocPre_app (H : SmallEtaleAbelianSheaf P') :
    IsIso ((openLocPre D ι h q).app H) := by
  simp only [openLocPre, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_inv_app,
    Category.id_comp, Functor.map_comp]
  infer_instance

end Map

end WeilConjectures.PoincareDuality.FundSucc


