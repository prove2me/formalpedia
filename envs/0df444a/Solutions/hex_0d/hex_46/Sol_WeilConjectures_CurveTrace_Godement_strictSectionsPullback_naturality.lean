-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:16:10.935321+00:00
-- url     : https://prove2.me/submissions/5d8d30e7-7f4c-498e-9f7f-6b5e95faa63a

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_5e.hex_b9.Thm_WeilConjectures_CurveTrace_Godement_strictSectionsPullback_naturality_left
import Theorems.hex_1f.hex_b7.Thm_WeilConjectures_CurveTrace_Godement_strictSectionsPullback_naturality_right

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality`

SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution) (naturality of the resolution in the sheaf and along isomorphisms). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {F H : SmallEtaleAbelianSheaf Y} (u : F ⟶ H)

set_option maxHeartbeats 800000 in
/-- **Naturality of the strict section pullback** (SGA 4 XII 3.4): along an isomorphism `f`, the strict pullback of
Godement section complexes commutes with the maps induced by `u` and by `f^* u`. -/
theorem _root_.solution :
    CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (Normalized.plusCoefficientMap Y u) ≫
        strictSectionsPullback f H =
      strictSectionsPullback f F ≫ CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (Normalized.plusCoefficientMap X ((smallEtalePullback f).map u)) := by
  apply ObjectProperty.hom_ext
  change ((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap ((Normalized.complexFunctor Y).map u) ComplexShape.embeddingUpNat) ≫
      (strictSectionsPullback f H).hom =
    (strictSectionsPullback f F).hom ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap ((Normalized.complexFunctor X).map ((smallEtalePullback f).map u)) ComplexShape.embeddingUpNat)
  apply (cancel_mono (mapExtendIso (CompactSupportModel.sectionsFunctor (X := X)) (Normalized.complex X ((smallEtalePullback f).obj H))).hom).1
  calc
    _ = _ := strictSectionsPullback_naturality_left f u
    _ = (mapExtendIso (CompactSupportModel.sectionsFunctor (X := Y)) (Normalized.complex Y F)).hom ≫
        extendMap (natSectionsPullback f F ≫
          (Normalized.natSectionsFunctor X).map ((smallEtalePullback f).map u))
          ComplexShape.embeddingUpNat := by
      rw [natSectionsPullback_naturality]
    _ = _ := strictSectionsPullback_naturality_right f u
end WeilConjectures.CurveTrace.Godement
