-- Prove2me | solution 1 for WeilConjectures.Etale.constructible_equality_locus_and_eventual_equality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:03.793834+00:00
-- url     : https://prove2.me/submissions/2ae1e8ee-3f19-47cd-94c5-d41d5e253fe4

import Mathlib
import Theorems.hex_87.hex_d8.Thm_WeilConjectures_Etale_exists_pullback_map_eq_at_stage
import Theorems.hex_22.hex_12.Thm_WeilConjectures_Etale_stalk_equality_locus_isConstructible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.constructible_equality_locus_and_eventual_equality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Equality locus of two maps of constructible sheaves, and equality at a stage -/
theorem _root_.solution
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map b) :
    Topology.IsConstructible
      {x : D.obj i | (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map a =
        (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map b} ∧
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a =
      (smallEtalePullback (D.map g)).map b := by
  exact ⟨WeilConjectures.Etale.stalk_equality_locus_isConstructible a b hF hG,
    WeilConjectures.Etale.exists_pullback_map_eq_at_stage D c hc i a b hF hG heq⟩
end

end
