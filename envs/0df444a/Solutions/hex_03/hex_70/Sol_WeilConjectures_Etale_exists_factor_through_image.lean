-- Prove2me | solution 1 for WeilConjectures.Etale.exists_factor_through_image
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:02.650468+00:00
-- url     : https://prove2.me/submissions/5dcefef1-5b1c-4cf5-b0ae-2786439cab62

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_factor_through_image`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Factorization through the scheme-theoretic image -/
theorem _root_.solution {X Y Y' : Scheme.{0}} (i : X ⟶ Y) [QuasiCompact i]
    (i' : X ⟶ Y') (g : i.image ⟶ Y') (hg : i.toImage ≫ g = i') :
    ∃ g' : i.image ⟶ i'.image, g' ≫ i'.imageι = g ∧ i.toImage ≫ g' = i'.toImage := by
  let e := pullback.fst g i'.imageι
  let t := pullback.lift i.toImage i'.toImage (by rw [hg, Scheme.Hom.toImage_imageι])
  have ht : t ≫ e = i.toImage := pullback.lift_fst _ _ _
  have hker : (e ≫ i.imageι).ker = i.imageι.ker := by
    refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
    have hi : t ≫ e ≫ i.imageι = i := by
      rw [← Category.assoc, ht, Scheme.Hom.toImage_imageι]
    calc (e ≫ i.imageι).ker ≤ (t ≫ e ≫ i.imageι).ker := Scheme.Hom.le_ker_comp _ _
      _ = i.ker := by rw [hi]
      _ = i.imageι.ker := (Scheme.IdealSheafData.ker_subschemeι _).symm
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq (e ≫ i.imageι) i.imageι e rfl hker
  refine ⟨inv e ≫ pullback.snd g i'.imageι, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  · rw [← ht, Category.assoc, IsIso.hom_inv_id_assoc, pullback.lift_snd]

end WeilConjectures.Etale
end

end
