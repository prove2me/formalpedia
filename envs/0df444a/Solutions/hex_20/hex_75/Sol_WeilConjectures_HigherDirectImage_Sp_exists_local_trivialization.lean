-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:10.717771+00:00
-- url     : https://prove2.me/submissions/32afb45b-c119-4dd3-84bd-3cb91fc0b266

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Theorems.hex_ce.hex_50.Thm_WeilConjectures_HigherDirectImage_Sp_exists_fac_geomPt
import Theorems.hex_ff.hex_7e.Thm_WeilConjectures_HigherDirectImage_Sp_exists_section
import Theorems.hex_ed.hex_8f.Thm_WeilConjectures_HigherDirectImage_Sp_isOpen_of_specializes_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {F : SmallEtaleAbelianSheaf S}

/-- Local trivialization from bijective specializations -/
theorem _root_.solution (hfin : FiniteStalks F) (hsp : SpBijective F) (x : S) :
    ∃ (V : Scheme.{u}) (g : V ⟶ S) (_ : Etale g), x ∈ Set.range g ∧
      IsFiniteLocallyConstant ((smallEtalePullback g).obj F) := by
  let s := geomPt S x
  have : Finite (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F)) := hfin _ s
  obtain ⟨W, hWaff, l, σ, hσ⟩ := exists_section s F
  let σ' : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F) → ToType (F.obj.obj (op W)) :=
    fun m ↦ σ m

  let E : Set W.left := {w | BijAt F W σ' w}
  have hE : ∀ a b : W.left, a ⤳ b → (a ∈ E ↔ b ∈ E) :=
    fun a b h ↦ (bijAt_iff_of_specializes W σ' hsp h).symm
  have : IsLocallyNoetherian W.left := isLocallyNoetherian_left W
  have : IsNoetherian W.left := {}
  have hEo : IsOpen E := isOpen_of_specializes_iff E hE

  have hl : l.left (default : Spec (.of (SeparableClosure (S.residueField x)))) ∈ E := by
    change BijAt F W σ' _
    rw [← bijective_germMap_iff_bijAt W σ' hsp l]
    have hid : germMap F W σ' l = id := funext hσ
    rw [hid]
    exact Function.bijective_id

  let U : W.left.Opens := ⟨E, hEo⟩
  have : Etale W.hom := W.prop
  let W' : S.Etale := Scheme.Etale.mk (U.ι ≫ W.hom)
  let r : W' ⟶ W := MorphismProperty.Over.homMk U.ι rfl trivial
  let τ : (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶ F.obj.obj (op W') :=
    σ ≫ F.obj.map r.op
  have hb : ∀ u : W'.left, BijAt F W' (fun m ↦ τ m) u := by
    intro u
    have hgerm : germMap F W' (fun m ↦ τ m) (ptW W' (geomPt W'.left u)) =
        germMap F W σ' ((Scheme.pointSmallEtale _).fiber.map r (ptW W' (geomPt W'.left u))) := by
      funext m
      exact ConcreteCategory.congr_hom
        ((Scheme.pointSmallEtale _).toPresheafFiber_w r (ptW W' (geomPt W'.left u)) F.obj) (σ m)
    rw [BijAt, hgerm, bijective_germMap_iff_bijAt W σ' hsp]
    change BijAt F W σ' (U.ι (geomPt W'.left u default))
    rw [geomPt_default]
    exact u.2
  refine ⟨W'.left, W'.hom, W'.prop, ⟨⟨_, hl⟩, ?_⟩, ?_⟩
  · change W.hom (U.ι ⟨_, hl⟩) = x
    rw [Scheme.Opens.ι_apply]
    change (l.left ≫ W.hom) (default : Spec (.of (SeparableClosure (S.residueField x)))) = x
    have hw : l.left ≫ W.hom = s := Over.w l
    rw [hw]
    exact geomPt_default S x
  · exact isFiniteLocallyConstant_pullback_of_bijAt F W' _ τ hb

end WeilConjectures.HigherDirectImage.Sp
end

end
