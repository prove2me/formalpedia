-- Prove2me | Definitions.hex_cc.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerGerm
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerGerm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:36.648899+00:00
-- url     : https://prove2.me/theorems/cc5e31f4-616c-5237-a02a-be6a3ffcac8f
-- title:
--   The germ of the Kummer map
-- statement:
--   The germ of the Kummer map at a geometric point sends $1$ to the germ of the Kummer class.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The germ of the Kummer map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Sp (constGerm cAdjX tP)
open WeilConjectures.TraceFormula.Finiteness (zmodToAb zmodToAb_apply)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem constAdj_germ {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (M : Ab.{1}) (F : SmallEtaleAbelianSheaf X)
    (a : M ⟶ F.obj.obj (op (topEtale X))) (z : ToType M) :
    (Scheme.pointSmallEtale s).sheafFiber.map (((cAdjX X).homEquiv M F).symm a) (constGerm s M z) =
      (Scheme.pointSmallEtale s).toPresheafFiber (topEtale X) (tP s) F.obj (a z) := by
  let Φ := Scheme.pointSmallEtale s
  let φ := ((cAdjX X).homEquiv M F).symm a
  have he := Adjunction.homEquiv_unit (cAdjX X) M F φ
  rw [show (cAdjX X).homEquiv M F φ = a from Equiv.apply_symm_apply _ _] at he
  have h := Φ.toPresheafFiber_naturality_apply φ.hom (topEtale X) (tP s) ((cAdjX X).unit.app M z)
  have hz := ConcreteCategory.congr_hom he z
  exact h.trans (congrArg (fun w ↦ Φ.toPresheafFiber (topEtale X) (tP s) F.obj w)
    ((ConcreteCategory.comp_apply _ _ _).symm.trans hz.symm))

set_option backward.isDefEq.respectTransparency.types false in

theorem projectiveLineKummerMap_germ_one (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) :
    (Scheme.pointSmallEtale s).sheafFiber.map (projectiveLineKummerMap A m hζ hu hm)
      (constGerm s (ZN.{0} m) ⟨1⟩) =
    (Scheme.pointSmallEtale s).toPresheafFiber (topEtale _) (tP s)
      ((higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m)).obj
      (higherGlobalSection (P1.π A) 2 (projectiveLineKummerClass A m hζ hu hm)) := by
  unfold projectiveLineKummerMap
  rw [constAdj_germ]
  congr 1
  have eval (B : Ab.{1}) (x : ToType B) (hx : m • x = 0) :
      (zmodToAb B m x hx) ⟨1⟩ = x := by
    change (zmodToAb B m x hx).hom ⟨1⟩ = x
    simpa only [Int.cast_one, one_zsmul] using zmodToAb_apply B m x hx 1
  exact eval _ _ _

end WeilConjectures.PoincareDuality.TraceFK


