-- Prove2me | Definitions.hex_c7.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPush
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidPush
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:07:35.305529+00:00
-- url     : https://prove2.me/theorems/c74618bc-418b-5fc8-9b70-e89be72025f6
-- title:
--   Extension by zero commutes with finite pushforward
-- statement:
--   For an open immersion $j:U\to X$ and a closed $i:Z\to X$ covering $X$ disjointly, and $f:X''\to X$ finite: `shriekPushforwardMap`: the natural map $j_!(f_U)_*N\to f_*(j'')_!N$; `isIso_of_restr_of_pullback`: a morphism of sheaves is an isomorphism if it is so on $U$ and on $Z$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero commutes with finite pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section OpenClosed

variable {U Z X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)

lemma isIso_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} (f : A ⟶ B) : IsIso (F.map f) ↔ IsIso (G.map f) := by
  constructor <;> intro h
  · rw [← NatIso.naturality_1 e f]; infer_instance
  · rw [← NatIso.naturality_2 e f]; infer_instance

include hcov in

theorem isIso_of_restr_of_pullback {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (h1 : IsIso ((restr j).map φ)) (h2 : IsIso ((smallEtalePullback i).map φ)) : IsIso φ := by
  rw [((isConservative_openClosed j i hcov).jointlyReflectIsomorphisms Ab.{u + 1}).isIso_iff]
  rintro ⟨_, ⟨t⟩⟩
  cases t with
  | inl t =>
    change IsIso ((Point.ulift.{u, u + 1}
      (Scheme.pointSmallEtale (ocPt j i (.inl t)))).sheafFiber.map φ)
    rw [isIso_map_iff_of_iso (sheafFiberOpenIso j i t)]
    change IsIso ((sf _).map ((restr j).map φ))
    infer_instance
  | inr t =>
    change IsIso ((Point.ulift.{u, u + 1}
      (Scheme.pointSmallEtale (ocPt j i (.inr t)))).sheafFiber.map φ)
    rw [isIso_map_iff_of_iso (sheafFiberClosedIso j i t)]
    change IsIso ((sf _).map ((smallEtalePullback i).map φ))
    infer_instance

end OpenClosed

section Push

variable {U Z X X'' : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

/-- Base change of `j` along `f`. -/
abbrev jpp : pullback j f ⟶ X'' := pullback.snd j f

/-- Base change of `f` over `U`. -/
abbrev fp : pullback j f ⟶ U := pullback.fst j f

/-- Base change of `i` along `f`. -/
abbrev ipp : pullback f i ⟶ X'' := pullback.fst f i

/-- The base changes of `U` and `Z` are disjoint. Registered as an instance. -/
instance instIsEmptyCarrierCarrierCommRingCatPullbackSchemeJppIpp : IsEmpty ↑(pullback (jpp j f) (ipp i f)) := by
  refine ⟨fun w ↦ ?_⟩
  let u := pullback.fst (jpp j f) (ipp i f) w
  let z := pullback.snd (jpp j f) (ipp i f) w
  have h1 : (jpp j f) u = (ipp i f) z := by
    simp only [u, z, ← Scheme.Hom.comp_apply, pullback.condition]
  have h2 : j (fp j f u) = i (pullback.snd f i z) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, h1,
      ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h2
  exact IsEmpty.false p

/-- The natural map `j_! (f_U)_* N ⟶ f_* (j'')_! N`. -/
def shriekPushforwardMap (N : SmallEtaleAbelianSheaf (pullback j f)) :
    (shriek j).obj ((smallEtalePushforward (fp j f)).obj N) ⟶
      (smallEtalePushforward f).obj ((shriek (jpp j f)).obj N) :=
  ((shriekAdj j).homEquiv _ _).symm
    ((smallEtalePushforward (fp j f)).map ((shriekAdj (jpp j f)).unit.app N) ≫
      (restrPushforwardIso j f).inv.app ((shriek (jpp j f)).obj N))

end Push

end WeilConjectures.TraceFormula.Finiteness


