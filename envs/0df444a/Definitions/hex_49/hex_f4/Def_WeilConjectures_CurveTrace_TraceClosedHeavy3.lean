-- Prove2me | Definitions.hex_49.hex_f4.Def_WeilConjectures_CurveTrace_TraceClosedHeavy3
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:07.437339+00:00
-- url     : https://prove2.me/theorems/49f49e5b-7c4c-5092-9932-d02b3c318e5d
-- title:
--   Naturality of the closed comparisons
-- statement:
--   The comparisons `closedShriekPhiAb` and `closedShriekPhiΛ` are natural in the sheaf (`closedShriekPhiAb_naturality`, `closedShriekPhiΛ_naturality`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** A declaration of this bundle carries a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b3.hex_18.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPsi_naturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the closed comparisons -/

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

theorem closedShriekPhiAb_naturality {G G' : SmallEtaleAbelianSheaf Z} (x : G ⟶ G') :
    (shriek ι).map ((smallEtalePullback π).map ((smallEtalePushforward iZ).map x)) ≫
        closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G' =
      closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G ≫
        (smallEtalePushforward ib).map ((shriek ιZ).map ((smallEtalePullback πZ).map x)) := by
  have h := (bcMap H).naturality x
  simp only [Functor.comp_map] at h
  simp only [closedShriekPhiAb]
  rw [← CategoryTheory.Functor.map_comp_assoc, h, CategoryTheory.Functor.map_comp_assoc,
    closedShriekPsi_naturality, Category.assoc]

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

set_option maxHeartbeats 400000 in
theorem closedShriekPhiΛ_naturality {N N' : Sheaves Z n} (u : N ⟶ N') :
    (nativeShriek ι n).map ((coefficientPullback n π).map ((CoefficientFibre.coefficientPushforward n iZ).map u)) ≫
        closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N' =
      closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N ≫
        (CoefficientFibre.coefficientPushforward n ib).map ((nativeShriek ιZ n).map
          ((coefficientPullback n πZ).map u)) := by
  apply (forgetFunctor Xb n).map_injective
  have hA := closedShriekPhiAb_naturality ι ib ip ιZ S1 iZ π πZ H ((forgetFunctor Z n).map u)
  simp only [CategoryTheory.Functor.map_comp, closedShriekPhiΛ_forget, nativeShriek_forget_map,
    PullbackCoh.forget_pullback_map, closedShriek_forget_push_map, closedShriekeS, closedShriekeT,
    Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_app_assoc, PullbackCoh.fmap_inv_hom_assoc,
    PullbackCoh.fmap2_inv_hom_assoc, Functor.comp_obj]
  rw [reassoc_of% hA]

variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace


