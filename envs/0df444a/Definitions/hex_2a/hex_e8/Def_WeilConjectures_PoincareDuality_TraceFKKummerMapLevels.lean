-- Prove2me | Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels
-- name    : WeilConjectures_PoincareDuality_TraceFKKummerMapLevels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:37:47.349515+00:00
-- url     : https://prove2.me/theorems/2ae8d69d-c05e-4f87-b11a-ca39c3b6b12e
-- title:
--   Levels of the Kummer map
-- statement:
--   `level ℓ ν` $=\ell^{\nu+1}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
import Definitions.hex_00.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Levels of the Kummer map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Sp (cAdjX)
open WeilConjectures.TraceFormula.Finiteness (zmodToAb zmodToAb_apply)
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

namespace WeilConjectures.PoincareDuality.TraceFK

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

/-- The level `ℓ^{ν+1}`. -/
private abbrev level : ℕ := ℓ ^ (ν + 1)

omit [Fact ℓ.Prime] in
private lemma ext_level_one {B : Ab.{1}}
    {f g : ZN.{0} (level ℓ ν) ⟶ B} (h : f ⟨1⟩ = g ⟨1⟩) : f = g := by
  ext ⟨k⟩
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  have e : (⟨(j : ZMod (level ℓ ν))⟩ : ULift.{1} (ZMod (level ℓ ν))) = j • ⟨1⟩ :=
    ULift.ext _ _ (zsmul_one j).symm
  change f ⟨(j : ZMod (level ℓ ν))⟩ = g ⟨(j : ZMod (level ℓ ν))⟩
  rw [e, map_zsmul, map_zsmul, h]

private lemma zmodToAb_one (m : ℕ) (B : Ab.{1}) (x : ToType B) (hx : m • x = 0) :
    zmodToAb B m x hx ⟨1⟩ = x := by
  change (zmodToAb B m x hx).hom ⟨1⟩ = x
  simpa only [Int.cast_one, one_zsmul] using zmodToAb_apply B m x hx 1

set_option backward.isDefEq.respectTransparency.types false in
private theorem constant_kummer_transition {Y : Scheme.{0}} {F F' : SmallEtaleAbelianSheaf Y}
    (f : F ⟶ F') (x : ToType (F.obj.obj (op (topEtale Y))))
    (y : ToType (F'.obj.obj (op (topEtale Y))))
    (hx : level ℓ ν • x = 0) (hy : level ℓ (ν + 1) • y = 0)
    (h : f.hom.app (op (topEtale Y)) x = ℓ • y) :
    ((cAdjX Y).homEquiv _ F).symm (zmodToAb _ (level ℓ ν) x hx) ≫ f =
      (constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map (iotaLam.{0} ℓ ν) ≫
        ((cAdjX Y).homEquiv _ F').symm (zmodToAb _ (level ℓ (ν + 1)) y hy) := by
  let adj := cAdjX Y
  let a := zmodToAb _ (level ℓ ν) x hx
  let b := zmodToAb _ (level ℓ (ν + 1)) y hy
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
  apply congrArg ((adj.homEquiv _ F').symm)
  apply ext_level_one ℓ ν
  have hi : iotaLam.{0} ℓ ν ⟨1⟩ = (⟨(ℓ : ZMod (level ℓ (ν + 1)))⟩ :
      ULift.{1} (ZMod (level ℓ (ν + 1)))) := by
    apply ULift.ext
    change mulEll ℓ ν (1 : ZMod (level ℓ ν)) = _
    simpa only [Int.cast_one, mul_one] using mulEll_intCast ℓ ν 1
  have hb := zmodToAb_apply _ (level ℓ (ν + 1)) y hy (ℓ : ℤ)
  change (a ≫ f.hom.app (op (topEtale Y))) ⟨1⟩ = (iotaLam.{0} ℓ ν ≫ b) ⟨1⟩
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, zmodToAb_one, h, hi]
  change ℓ • y = (zmodToAb _ (level ℓ (ν + 1)) y hy).hom ⟨(ℓ : ZMod _)⟩
  simpa only [Int.cast_natCast, natCast_zsmul] using hb.symm

end WeilConjectures.PoincareDuality.TraceFK


