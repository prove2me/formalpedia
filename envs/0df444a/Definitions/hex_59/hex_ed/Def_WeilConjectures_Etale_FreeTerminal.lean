-- Prove2me | Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
-- name    : WeilConjectures_Etale_FreeTerminal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:59:32.697994+00:00
-- url     : https://prove2.me/theorems/59ed3989-2314-4f1c-97f9-9642960bd543
-- title:
--   The free abelian sheaf on a terminal object
-- statement:
--   Let $(C,J)$ be a site as for the free abelian sheaf, and $T$ a terminal object of $C$.
--
--   - For every $U$, the free abelian group on $\operatorname{Hom}(U,T)$ is $\mathbb Z$; so the free presheaf on $T$ is the constant presheaf $\mathbb Z$ and the free abelian sheaf $\mathbb Z[T]$ is the constant sheaf $\mathbb Z$.
--   - Consequently, if $\operatorname{Ext}^n(\mathbb Z[T],F)$ has at most one element then so does $H^n(F)$.
--
--   The isomorphism $\operatorname{Ext}^n(\mathbb Z[T],F)\cong H^n(F)$ is not stated as such; only this consequence is.
-- source:
--   Elementary; no published statement was used. Sheaf cohomology as `Ext` from the constant sheaf: Mathlib (`CategoryTheory.Sheaf.H`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The free abelian sheaf on a terminal object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] {T : C} (hT : IsTerminal T)

/-- The free abelian group on the one-element set of morphisms to a terminal object is the group of integers. -/
def freeTerminalEquiv (U : C) :
    FreeAbelianGroup (ULift.{u + 1} (U ⟶ T)) ≃+ ULift.{u + 1} ℤ :=
  letI : Unique (ULift.{u + 1} (U ⟶ T)) :=
    ⟨⟨⟨hT.from U⟩⟩, fun _ ↦ ULift.ext _ _ (hT.hom_ext _ _)⟩
  (FreeAbelianGroup.uniqueEquiv _).trans AddEquiv.ulift.symm

include hT in
lemma freeTerminalEquiv_of (U : C) (x : ULift.{u + 1} (U ⟶ T)) :
    freeTerminalEquiv hT U (FreeAbelianGroup.of x) = ULift.up 1 := by
  simp [freeTerminalEquiv, FreeAbelianGroup.uniqueEquiv]
  rfl

/-- The free abelian presheaf on a terminal object is the constant presheaf of integers. -/
def freePresheafTerminalIso :
    freePresheaf T ≅ (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) :=
  NatIso.ofComponents (fun U ↦ (freeTerminalEquiv hT U.unop).toAddCommGrpIso) fun {U V} _ ↦ by
    ext1
    apply FreeAbelianGroup.lift_ext
    intro x
    change freeTerminalEquiv hT V.unop (FreeAbelianGroup.of _) =
      freeTerminalEquiv hT U.unop (FreeAbelianGroup.of x)
    rw [freeTerminalEquiv_of, freeTerminalEquiv_of]

/-- The free abelian sheaf on a terminal object is the constant sheaf of integers. -/
def freeSheafTerminalIso :
    freeSheaf J T ≅ (constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) :=
  (presheafToSheaf J Ab.{u + 1}).mapIso (freePresheafTerminalIso hT)

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

include hT in

theorem subsingleton_H_of_ext (F : Sheaf J Ab.{u + 1}) (n : ℕ)
    (h : Subsingleton (Ext (freeSheaf J T) F n)) : Subsingleton (F.H n) := by
  let e := freeSheafTerminalIso J hT
  have hinj : Function.Injective fun x : F.H n ↦ (Ext.mk₀ e.hom).comp x (zero_add n) := by
    intro x y hxy
    have := congr_arg (fun z ↦ (Ext.mk₀ e.inv).comp z (zero_add n)) hxy
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp] at this
    exact this
  exact ⟨fun x y ↦ hinj (Subsingleton.elim _ _)⟩

end WeilConjectures.Etale


