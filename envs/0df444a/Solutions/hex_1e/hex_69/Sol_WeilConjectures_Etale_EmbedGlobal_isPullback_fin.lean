-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.isPullback_fin
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:52.121295+00:00
-- url     : https://prove2.me/submissions/d92cb879-178b-49ee-9669-140b2e8f9fc5

import Mathlib
import Definitions.hex_6e.hex_ea.Def_WeilConjectures_Etale_IntegralMultiplesRelativeSpec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.isPullback_fin`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.EmbedGlobal

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Scheme.AffineZariskiSite

variable {X X' : Scheme.{u}} (f : X' ⟶ X) (T : Set Γ(X', ⊤))

variable [QuasiCompact f] [QuasiSeparated f]

set_option backward.isDefEq.respectTransparency false in

/-- Over an affine open, the finite part of the global embedding is the spectrum of the corresponding algebra -/
theorem _root_.solution (W : X.affineOpens) :
    IsPullback ((finOpenCover f T).f W) (Spec.map ((finDiagramMap f T).app (.op W.1)))
      (fromFin f T) W.2.fromSpec := by
  have h := ((finGlueData f T).isPullback_natTrans_ι_toBase W).flip
  refine h.of_iso (Iso.refl _) (Iso.refl _) W.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp]
    simp [finGlueData, relativeGluingData]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, IsAffineOpen.fromSpec]
    simp

end WeilConjectures.Etale.EmbedGlobal
end

end
