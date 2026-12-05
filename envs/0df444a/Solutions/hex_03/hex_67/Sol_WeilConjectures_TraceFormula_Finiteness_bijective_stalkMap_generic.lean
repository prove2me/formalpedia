-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.bijective_stalkMap_generic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:24.811531+00:00
-- url     : https://prove2.me/submissions/ce5afe79-bd76-4ea1-a868-1f73a40321ac

import Mathlib
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Theorems.hex_aa.hex_82.Thm_WeilConjectures_TraceFormula_Finiteness_exists_spread_pt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.bijective_stalkMap_generic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField

set_option maxHeartbeats 1600000 in
include c in

/-- Stalks of the pushforward from the generic point -/
theorem _root_.solution {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField)
    (H : SmallEtaleAbelianSheaf (Spec X.functionField)) :
    Function.Bijective (stalkMap (genericMap X) (ξ ≫ genericMap X) H ⟨ξ, rfl⟩).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨V, x, σ, rfl⟩ :=
      (Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber_jointly_surjective z
    let xl : Spec (CommRingCat.of Ω) ⟶ V.left := x.left
    obtain ⟨U, hU, _, B, φ, hφ, _, fc, hv⟩ := exists_chart c V (xl default)
    obtain ⟨xc, hxc⟩ := exists_lift_pt fc x (fun xl h ↦ h ▸ hv)
    have key : ∀ σc : ToType (((smallEtalePushforward (genericMap X)).obj H).obj.obj
        (op (chart hU φ hφ))),
        (stalkMap (genericMap X) (ξ ≫ genericMap X) H ⟨ξ, rfl⟩).hom
          ((Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber _ xc
            ((smallEtalePushforward (genericMap X)).obj H).obj σc) = 0 →
        (Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber _ xc
            ((smallEtalePushforward (genericMap X)).obj H).obj σc = 0 := by
      intro σc hz
      change stalkMap (genericMap X) (ξ ≫ genericMap X) H ⟨ξ, rfl⟩ _ = 0 at hz
      erw [toPresheafFiber_stalkMap_apply] at hz
      obtain ⟨W, kW, y, hy, hσ⟩ := ((Scheme.pointSmallEtale ξ).toPresheafFiber_eq_iff' _ _ _ _).1
        (hz.trans (map_zero _).symm)
      obtain ⟨V', f, ρ, v', hρ, hv'⟩ := exists_spread_pt c ξ hU φ hφ kW y
      have hf : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.map f v' = xc := by
        have h1 : liftPt (genericMap X) (ξ ≫ genericMap X) ⟨ξ, rfl⟩
            ((Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.map f v') =
            liftPt (genericMap X) (ξ ≫ genericMap X) ⟨ξ, rfl⟩ xc := by
          rw [← liftPt_map, ← hρ, Functor.map_comp_apply, hv', hy]
        apply Over.OverMorphism.ext
        have h2 := congrArg (fun p ↦ p.left ≫ pullback.fst _ (genericMap X)) h1
        exact (fibLift_fst (genericMap X) (ξ ≫ genericMap X) _
          (Over.w ((Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.map f v')) ⟨ξ, rfl⟩).symm.trans
          (h2.trans (fibLift_fst (genericMap X) (ξ ≫ genericMap X) _ (Over.w xc) ⟨ξ, rfl⟩))
      rw [← hf, ← GrothendieckTopology.Point.toPresheafFiber_w_apply]
      change (Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber V' v'
        ((smallEtalePushforward (genericMap X)).obj H).obj
        (H.obj.map ((smallEtaleBaseChange (genericMap X)).map f).op σc) = 0
      rw [← hρ, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hσ, map_zero, map_zero]
      exact map_zero _
    rw [← hxc, ← GrothendieckTopology.Point.toPresheafFiber_w_apply] at hz ⊢
    exact key _ hz
  · intro z
    obtain ⟨W, w, h, rfl⟩ := (Scheme.pointSmallEtale ξ).toPresheafFiber_jointly_surjective z
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨_, hxU⟩⟩
    let φ : Γ(X, U) ⟶ Γ(X, U) := 𝟙 _
    have hφ : φ.hom.Etale := RingHom.Etale.of_bijective (f := φ.hom) Function.bijective_id
    let ψ : W ⟶ (smallEtaleBaseChange (genericMap X)).obj (chart hU φ hφ) :=
      MorphismProperty.Over.homMk
        (pullback.lift (W.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(X, U) X.functionField))) W.hom (by
            change _ ≫ Spec.map φ ≫ hU.fromSpec = _
            rw [genericMap_eq hU, Spec.map_id, Category.id_comp, Category.assoc]) :
          W.left ⟶ pullback (chart hU φ hφ).hom (genericMap X))
        (pullback.lift_snd _ _ _) trivial
    obtain ⟨V', f, ρ, v', -, hv'⟩ := exists_spread_pt c ξ hU φ hφ ψ w
    refine ⟨(Scheme.pointSmallEtale (ξ ≫ genericMap X)).toPresheafFiber V' v'
      ((smallEtalePushforward (genericMap X)).obj H).obj (H.obj.map ρ.op h), ?_⟩
    change stalkMap (genericMap X) (ξ ≫ genericMap X) H ⟨ξ, rfl⟩ _ = _
    erw [toPresheafFiber_stalkMap_apply]
    refine (GrothendieckTopology.Point.toPresheafFiber_w_apply (Scheme.pointSmallEtale ξ) ρ _
      H.obj h).trans ?_
    rw [hv']
    rfl

end WeilConjectures.TraceFormula.Finiteness
end

end
