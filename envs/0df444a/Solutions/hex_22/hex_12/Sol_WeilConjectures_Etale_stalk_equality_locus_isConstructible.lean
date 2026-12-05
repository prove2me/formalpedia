-- Prove2me | solution 1 for WeilConjectures.Etale.stalk_equality_locus_isConstructible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:31.539378+00:00
-- url     : https://prove2.me/submissions/b89130f0-8719-4d41-8450-fc2bc9d7930a

import Mathlib
import Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_isConstructibleTorsion_image
import Theorems.hex_9a.hex_2c.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_isConstructible_support
import Theorems.hex_0b.hex_ed.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_sf_map_eq_zero_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stalk_equality_locus_isConstructible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open Topology TopologicalSpace

open WeilConjectures WeilConjectures.Etale in

/-- The locus where two maps of constructible sheaves agree on stalks is constructible -/
theorem _root_.solution
    {S : Scheme.{0}} [TopologicalSpace.NoetherianSpace S]
    {F G : SmallEtaleAbelianSheaf S} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    Topology.IsConstructible
      {x : S | (sf (Scheme.pointSmallEtale (geomPt S x))).map a =
        (sf (Scheme.pointSmallEtale (geomPt S x))).map b} := by
  classical
  have hImage := WeilConjectures.Etale.isConstructibleTorsion_image (a - b) hF hG
  have hSupport := WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_support hImage
  have hLocus :
      {x : S | (sf (Scheme.pointSmallEtale (geomPt S x))).map a =
        (sf (Scheme.pointSmallEtale (geomPt S x))).map b} =
      (WeilConjectures.PoincareDuality.FundSuccOneNbhd.support (Limits.image (a - b)))ᶜ := by
    ext x
    change ((sf (Scheme.pointSmallEtale (geomPt S x))).map a =
      (sf (Scheme.pointSmallEtale (geomPt S x))).map b) ↔
      ¬ ¬ IsZero ((sf (Scheme.pointSmallEtale (geomPt S x))).obj (Limits.image (a - b)))
    haveI stalkEqualityFibreAdditive : (sf (Scheme.pointSmallEtale (geomPt S x))).Additive :=
      Functor.additive_of_preserves_binary_products _
    rw [not_not, ← WeilConjectures.PoincareDuality.FundSuccOneNbhd.sf_map_eq_zero_iff,
      CategoryTheory.Functor.map_sub, sub_eq_zero]
  rw [hLocus]
  exact Topology.isConstructible_compl.mpr hSupport

end
