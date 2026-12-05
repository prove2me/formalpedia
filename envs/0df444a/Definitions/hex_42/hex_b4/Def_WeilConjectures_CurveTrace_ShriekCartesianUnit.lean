-- Prove2me | Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
-- name    : WeilConjectures_CurveTrace_ShriekCartesianUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:56.985166+00:00
-- url     : https://prove2.me/theorems/42b49b01-3e36-5434-8398-334ff77964fd
-- title:
--   Base change for extension by zero along a cartesian square
-- statement:
--   For a cartesian square of schemes with open immersions $j:U\to X$, $j':U'\to X'$ and $f:X'\to X$, $p:U'\to U$:
--   - restriction to $U$ commutes with $f_*$: $j^*f_*\simeq p_*j'^*$ (`restrCartesianPushforwardIso`);
--   - extension by zero commutes with pullback: $f^*j_!\simeq j'_!p^*$ (`shriekCartesianIso`), compatibly with the units of the adjunctions (`shriekCartesianIso_unit`).
-- source:
--   SGA 4, Exp. XVII, 5.1.2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change for extension by zero along a cartesian square -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting

universe u
variable {U X Y P : Scheme.{u}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

def restrCartesianPushforwardIso :
    smallEtalePushforward f ⋙ restr j ≅ restr j' ⋙ smallEtalePushforward p := by
  letI := Functor.isContinuous_comp (smallEtaleBaseChange p) (etaleMap j')
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology P) (smallEtaleSiteTopology Y)
  exact Functor.sheafPushforwardContinuousComp' (shriekCartesianSiteIso j f p j' H).symm Ab.{u + 1}
      (smallEtaleSiteTopology U) (smallEtaleSiteTopology X) (smallEtaleSiteTopology Y) ≪≫
    (Functor.sheafPushforwardContinuousComp (smallEtaleBaseChange p) (etaleMap j') Ab.{u + 1}
      (smallEtaleSiteTopology U) (smallEtaleSiteTopology P) (smallEtaleSiteTopology Y)).symm

def shriekCartesianIso :
    shriek j ⋙ smallEtalePullback f ≅ smallEtalePullback p ⋙ shriek j' :=
  ((shriekAdj j).comp (smallEtalePullbackPushforwardAdjunction f)).leftAdjointUniq
    (((smallEtalePullbackPushforwardAdjunction p).comp (shriekAdj j')).ofNatIsoRight
      (restrCartesianPushforwardIso j f p j' H).symm)

theorem shriekCartesianIso_unit (F : SmallEtaleAbelianSheaf U) :
    ((shriekAdj j).comp (smallEtalePullbackPushforwardAdjunction f)).unit.app F ≫
      (smallEtalePushforward f ⋙ restr j).map ((shriekCartesianIso j f p j' H).hom.app F) =
    ((smallEtalePullbackPushforwardAdjunction p).comp (shriekAdj j')).unit.app F ≫
      (restrCartesianPushforwardIso j f p j' H).inv.app
        ((smallEtalePullback p ⋙ shriek j').obj F) :=
  Adjunction.unit_leftAdjointUniq_hom_app
    ((shriekAdj j).comp (smallEtalePullbackPushforwardAdjunction f))
    (((smallEtalePullbackPushforwardAdjunction p).comp (shriekAdj j')).ofNatIsoRight
      (restrCartesianPushforwardIso j f p j' H).symm) F

end WeilConjectures.CurveTrace.ParallelComponents.Pasting


