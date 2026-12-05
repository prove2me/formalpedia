-- Prove2me | Definitions.hex_1f.hex_d3.Def_WeilConjectures_Etale_SmallGenerators
-- name    : WeilConjectures_Etale_SmallGenerators
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:16.422356+00:00
-- url     : https://prove2.me/theorems/1fd31f4e-ab10-5c6f-b0ad-4ddc4b7094ba
-- title:
--   Torsion stalk elements are germs of sections over small affine étale objects
-- statement:
--   Let $X$ be a scheme, $G$ an abelian sheaf on $X_{ét}$ and $s$ a geometric point with separably closed field. Every element $z$ of the stalk $G_s$ with $Nz=0$, $N>0$, is the germ of a generating section $(V,N,t)$ with $V$ affine and mapping into an affine open of $X$ (`exists_gen_germ_small`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion stalk elements are germs of sections over small affine étale objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject

namespace WeilConjectures.Etale.EmbedGlobal

open WeilConjectures.Etale.Embed (stk fibPtOf)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local instance hasFiniteBiproducts_sheafGG (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}}

lemma exists_gen_germ_small {G : SmallEtaleAbelianSheaf X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (z : ToType ((stk s).obj G)) {N : ℕ} (hN : 0 < N) (hz : N • z = 0) :
    ∃ (a : Gen G) (v : (Scheme.pointSmallEtale s).fiber.obj a.V), IsSmallEt a.V ∧
      (Scheme.pointSmallEtale s).toPresheafFiber a.V v G.obj a.s = z := by
  obtain ⟨V, v, k, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective z
  have h0 : (Scheme.pointSmallEtale s).toPresheafFiber V v G.obj (N • k) =
      (Scheme.pointSmallEtale s).toPresheafFiber V v G.obj 0 := by
    rw [map_nsmul, map_zero]
    exact hz
  obtain ⟨Y, f, y, hy, hk⟩ := ((Scheme.pointSmallEtale s).toPresheafFiber_eq_iff' _ _ _ _).1 h0
  let k₁ : ToType (G.obj.obj (op Y)) := G.obj.map f.op k
  have hk₁ : N • k₁ = 0 := by
    change N • G.obj.map f.op k = 0
    rw [← map_nsmul, hk, map_zero]
  obtain ⟨O, hO, hpO, hsmall⟩ := exists_small_nbhd Y (fibPtOf s y)
  let O' : Y.left.Opens := O
  have hrange : Set.range y.left ⊆ (O' : Set Y.left) := by
    rintro _ ⟨a, rfl⟩
    change Spec (.of Ω) at a
    have ha : a = default := Subsingleton.elim _ _
    subst ha
    exact hpO
  let l : Spec (.of Ω) ⟶ O'.toScheme := IsOpenImmersion.lift O'.ι y.left (by
    rw [Scheme.Opens.range_ι]
    exact hrange)
  have hl : l ≫ O'.ι = y.left := IsOpenImmersion.lift_fac _ _ _
  let y' : (Scheme.pointSmallEtale s).fiber.obj (LocConstU.openObj O') :=
    Over.homMk l (by
      change l ≫ O'.ι ≫ Y.hom = s
      rw [← Category.assoc, hl]
      exact Over.w y)
  have hy' : (Scheme.pointSmallEtale s).fiber.map (LocConstU.openHom O') y' = y := by
    apply Over.OverMorphism.ext
    exact hl
  have : IsAffine O'.toScheme := hO
  let a : Gen G := ⟨LocConstU.openObj O', this, N, hN, G.obj.map (LocConstU.openHom O').op k₁, by
    rw [← map_nsmul, hk₁, map_zero]⟩
  refine ⟨a, y', hsmall, ?_⟩
  change (Scheme.pointSmallEtale s).toPresheafFiber _ y' G.obj
    (G.obj.map (LocConstU.openHom O').op (G.obj.map f.op k)) = _
  rw [GrothendieckTopology.Point.toPresheafFiber_w_apply, hy',
    GrothendieckTopology.Point.toPresheafFiber_w_apply, hy]
  rfl

end WeilConjectures.Etale.EmbedGlobal


