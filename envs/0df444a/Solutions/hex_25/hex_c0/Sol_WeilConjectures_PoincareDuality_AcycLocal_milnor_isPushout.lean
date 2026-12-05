-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:18.383077+00:00
-- url     : https://prove2.me/submissions/932ea75f-8293-49f9-8a67-7ac654796009

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [instance] EtNbhd.etale

section Local

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}}
  (f : X ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  (a : Spec (.of Ω) ⟶ X)

end Local

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

section PushoutProof

set_option backward.isDefEq.respectTransparency false

/-- The Milnor ring is a pushout -/
theorem _root_.solution :
    IsPushout (baseA f a) (baseK t) (oshToMilnor t f a) (kToMilnor t f a) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (milnor_comm t f a)
    (milnorDesc t f a) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hl hr ↦ ?_))
  · refine (isColimitAff a (shDiagram a)).hom_ext fun j ↦ ?_
    change colimit.ι (shDiagram a) j.obj ≫ oshToMilnor t f a ≫ milnorDesc t f a s =
      colimit.ι (shDiagram a) j.obj ≫ s.inl
    rw [← Category.assoc, ι_oshToMilnor, Category.assoc, ι_milnorDesc, stageDesc,
      IsPushout.inl_desc]
  · obtain ⟨R, g, _, ψ, h, ⟨b⟩⟩ := exists_specNbhd a (nbhdId a)
    let j : (affNbhd a).FullSubcategory :=
      ⟨Opposite.op (specNbhd a R g ψ h), (inferInstance : IsAffine (Spec R))⟩
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd ((nbhdId a).1.hom ≫ f) t).appTop ≫
      colimit.ι (milnorDiagram t f a) (Opposite.op (nbhdId a))) ≫ milnorDesc t f a s = s.inr
    rw [← milnor_ι_snd t f a j.obj.unop, Category.assoc, Category.assoc]
    erw [ι_milnorDesc t f a s j]
    rw [stageDesc, IsPushout.inr_desc, Iso.inv_hom_id_assoc]
  · refine (isColimitAff a (milnorDiagram t f a)).hom_ext fun j ↦ ?_
    change colimit.ι (milnorDiagram t f a) j.obj ≫ m =
      colimit.ι (milnorDiagram t f a) j.obj ≫ milnorDesc t f a s
    rw [ι_milnorDesc]
    apply (stage_isPushout t f a j.obj.unop j.property).hom_ext
    · rw [stageDesc, IsPushout.inl_desc, ← Category.assoc, ← ι_oshToMilnor, Category.assoc, hl]
    · rw [stageDesc, IsPushout.inr_desc, ← Category.assoc, milnor_ι_snd, ← hr]
      simp only [kToMilnor, Category.assoc, Iso.hom_inv_id_assoc]

end PushoutProof

end Milnor

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal
end

end
