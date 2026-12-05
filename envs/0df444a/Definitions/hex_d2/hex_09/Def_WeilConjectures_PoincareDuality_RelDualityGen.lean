-- Prove2me | Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen
-- name    : WeilConjectures_PoincareDuality_RelDualityGen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T13:10:20.691424+00:00
-- url     : https://prove2.me/theorems/d209e63b-bb01-540d-944a-cedd6d5f60a7
-- title:
--   Generator sheaves and their maps
-- statement:
--   Here, for étale $j:V\to U$, `shriekGen ℓ j ν` $=j_!\Lambda_\nu$ is the generator sheaf with $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and `shriekGenMap` the map $j'_!\Lambda_\nu\to j_!\Lambda_\nu$ induced by $h:V'\to V$. `shriekGenIso`: $j_!\Lambda_\nu$ as the extension by zero of the constant sheaf; `genHomOf m`: the map of generator sheaves induced by a morphism of étale objects; finite disjoint unions of étale maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves and their maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

local instance finite_Lam (ν : ℕ) : Finite (ToType (Lam.{0} ℓ ν)) :=
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  inferInstanceAs (Finite (ULift (ZMod (ℓ ^ (ν + 1)))))

/-- The generator sheaf as the extension by zero of the constant sheaf `Λ_ν`. -/
def shriekGenIso {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) :
    shriekGen ℓ j ν ≅ (shriek j).obj (const V (Lam.{0} ℓ ν)) :=
  ((shriekShAdj j).leftAdjointUniq (shriekAdj j)).app _ ≪≫
    (shriek j).mapIso ((restrIsoPullback j).app _ ≪≫ constIso j _)

section Map

variable {U V W : Scheme.{0}} (j : V ⟶ U) [Etale j] (h : W ⟶ V) [Etale h] (ν : ℕ)

/-- The étale object `V ⟶ U`. -/
abbrev shriekGenObj : U.Etale := MorphismProperty.Over.mk ⊤ j ‹_›

/-- The morphism of étale objects given by `h`. -/
abbrev shriekGenObjHom : shriekGenObj (h ≫ j) ⟶ shriekGenObj j :=
  MorphismProperty.Over.homMk h rfl trivial

/-- The canonical section of the generator sheaf over `h ≫ j`. -/
abbrev shriekGenSec :
    ToType ((genSheaf (shriekGenObj j) (ℓ ^ (ν + 1))).obj.obj (op (shriekGenObj (h ≫ j)))) :=
  (genSheaf (shriekGenObj j) (ℓ ^ (ν + 1))).obj.map (shriekGenObjHom j h).op
    (eSec (shriekGenObj j) (ℓ ^ (ν + 1)))

lemma nsmul_shriekGenSec : (ℓ ^ (ν + 1)) • shriekGenSec ℓ j h ν = 0 := by
  rw [shriekGenSec, ← map_nsmul, nsmul_eSec, map_zero]

/-- The map of generator sheaves `(h ≫ j)_! Λ_ν ⟶ j_! Λ_ν`. -/
def shriekGenMap : shriekGen ℓ (h ≫ j) ν ⟶ shriekGen ℓ j ν :=
  (shriekGenIso ℓ (h ≫ j) ν).hom ≫
    gen (V := shriekGenObj (h ≫ j)) (N := ℓ ^ (ν + 1)) (shriekGenSec ℓ j h ν)
      (nsmul_shriekGenSec ℓ j h ν) ≫ (shriekGenIso ℓ j ν).inv

end Map

section Disj

local instance hasFiniteBiproducts_sheafGen (X : Scheme.{0}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {U : Scheme.{0}} (N : ℕ)

/-- The map of generator sheaves induced by a morphism of étale objects. -/
def genHomOf {A B : U.Etale} (m : A ⟶ B) : genSheaf A N ⟶ genSheaf B N :=
  gen (V := A) (N := N) ((genSheaf B N).obj.map m.op (eSec B N))
    (by rw [← map_nsmul, nsmul_eSec, map_zero])

lemma genHomOf_app_eSec {A B : U.Etale} (m : A ⟶ B) :
    (genHomOf N m).hom.app (op A) (eSec A N) = (genSheaf B N).obj.map m.op (eSec B N) :=
  gen_app_eSec _ _

lemma genHomOf_comp {A B C : U.Etale} (m₁ : A ⟶ B) (m₂ : B ⟶ C) :
    genHomOf N m₁ ≫ genHomOf N m₂ = genHomOf N (m₁ ≫ m₂) := by
  apply hom_ext_eSec
  rw [genHomOf_app_eSec]
  change (genHomOf N m₂).hom.app (op A) ((genHomOf N m₁).hom.app (op A) (eSec A N)) = _
  rw [genHomOf_app_eSec, NatTrans.naturality_apply (genHomOf N m₂).hom, genHomOf_app_eSec,
    op_comp, (genSheaf C N).obj.map_comp, ConcreteCategory.comp_apply]

end Disj

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

/-- A finite disjoint union of étale maps is étale. Registered as an instance. -/
instance etale_sigmaDesc_hk : Etale (Sigma.desc hk) :=
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun k ↦ inferInstance

/-- The inclusion of a summand, as a morphism of étale objects. -/
abbrev sigmaObjHom (k : Fin n) : shriekGenObj (hk k ≫ j) ⟶ shriekGenObj (Sigma.desc hk ≫ j) :=
  MorphismProperty.Over.homMk (Sigma.ι Wk k) (Sigma.ι_desc_assoc _ _ _) trivial

end Sigma

end WeilConjectures.PoincareDuality


