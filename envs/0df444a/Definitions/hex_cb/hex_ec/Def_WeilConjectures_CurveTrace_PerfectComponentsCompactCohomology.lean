-- Prove2me | Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
-- name    : WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:41:17.155125+00:00
-- url     : https://prove2.me/theorems/cbec0333-d548-5365-b185-2b6be2fe199d
-- title:
--   Compactly supported pushforwards split along connected components
-- statement:
--   For $j:U\to X$ open, $p:Y\to U$ finite with $Y$ noetherian, and $Y=\coprod_iY_i$ its connected components (closed immersions, instance; $Y_i\to U$ finite, instance):
--   - `supportFunctor j p` $=j_!p_*$; `componentSupport`, `componentSupportIso`, `compactSupportSheafIso`: $j_!p_*F\cong\bigoplus_ij_!(p|_{Y_i})_*(F|_{Y_i})$.
--   - `restrictedConstantIso`, `constantComponentSupport`, `constantCompactSupportSheafIso`: the same for constant sheaves.
--   - `frameComponentSupport`: the components for the geometric frame cover over $\bar k$; its total space is noetherian.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforwards split along connected components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Coproduct

/-- The inclusion of a connected component is a closed immersion. Registered as an instance. -/
instance componentInclusion_closed {Y : Scheme.{0}} [IsNoetherian Y] (i : Index Y) :
    IsClosedImmersion (inclusion Y i) :=
  .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact (componentOpen_clopen (enumeration Y i)).isClosed)

variable {X U Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  (p : Y ⟶ U) [IsFinite p] [IsNoetherian Y]

/-- A connected component maps finitely to the base. Registered as an instance. -/
instance componentProjection_finite (i : Index Y) : IsFinite (inclusion Y i ≫ p) := by
  infer_instance

/-- The functor `j_! ∘ p_*`. -/
abbrev supportFunctor := smallEtalePushforward p ⋙ shriek j

/-- The contribution of one connected component. -/
abbrev componentSupport (F : SmallEtaleAbelianSheaf Y) (i : Index Y) :=
  (shriek j).obj ((smallEtalePushforward (inclusion Y i ≫ p)).obj
    ((restr (inclusion Y i)).obj F))

/-- The contribution of a component through the decomposition. -/
def componentSupportIso (F : SmallEtaleAbelianSheaf Y) (i : Index Y) :
    (supportFunctor j p).obj (componentSheaf Y F i) ≅ componentSupport j p F i :=
  (shriek j).mapIso ((smallEtalePushforwardComp (inclusion Y i) p).app _)

/-- `j_! p_* F` as the direct sum over connected components. -/
def compactSupportSheafIso (F : SmallEtaleAbelianSheaf Y) :
    (supportFunctor j p).obj F ≅ ⨁ (componentSupport j p F) :=
  (supportFunctor j p).mapIso (sheafDecomposition Y F) ≪≫
    (supportFunctor j p).mapBiproduct _ ≪≫
      biproduct.mapIso (componentSupportIso j p F)

/-- The restriction of a constant sheaf to a component is constant. -/
def restrictedConstantIso (A : Ab.{1}) (i : Index Y) :
    (restr (inclusion Y i)).obj (const Y A) ≅ const (piece Y i).toScheme A :=
  (restrIsoPullback (inclusion Y i)).app _ ≪≫ constIso (inclusion Y i) A

/-- The contribution of a component for a constant sheaf. -/
abbrev constantComponentSupport (A : Ab.{1}) (i : Index Y) :=
  (shriek j).obj ((smallEtalePushforward (inclusion Y i ≫ p)).obj
    (const (piece Y i).toScheme A))

/-- `j_! p_* A` as the direct sum over connected components. -/
def constantCompactSupportSheafIso (A : Ab.{1}) :
    (supportFunctor j p).obj (const Y A) ≅ ⨁ (constantComponentSupport j p A) :=
  compactSupportSheafIso j p (const Y A) ≪≫ biproduct.mapIso (fun i =>
    (shriek j).mapIso ((smallEtalePushforward (inclusion Y i ≫ p)).mapIso
      (restrictedConstantIso A i)))

section Frame
variable {k : Type} [Field k] [Finite k] {S : Scheme.{0}}
  (c : S ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c]
  (V : S.Opens) {L : SmallEtaleAbelianSheaf V.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)

theorem frameTotal_noetherian : IsNoetherian (Comparison.frameTotal c V R) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian c
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian S := ⟨⟩
  have : IsNoetherian (geom (frameStructure (V.ι ≫ c) R)) :=
    geometricFrameNoetherian (V.ι ≫ c) R
  have : IsLocallyNoetherian (Comparison.frameTotal c V R) :=
    isLocallyNoetherian_of_isOpenImmersion (Comparison.frameTotalGeometricIso c V R).hom
  have : CompactSpace (Comparison.frameTotal c V R) :=
    (Comparison.frameTotalGeometricIso c V R).hom.homeomorph.symm.compactSpace
  exact ⟨⟩

local instance perfectParallelComponentsCompactCohomologyIsNoetherian : IsNoetherian (Comparison.frameTotal c V R) := frameTotal_noetherian c V R
local instance perfectParallelComponentsCompactCohomologyIsFinite : IsFinite (Comparison.frameProjection c V R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

/-- The component contributions for the geometric frame cover. -/
abbrev frameComponentSupport (n : ℕ) :=
  constantComponentSupport (Comparison.openInclusion V.ι (pullback.fst c (toBase k)))
    (Comparison.frameProjection c V R) (TorsionColim.zmodAb.{0} n)

end Frame

end WeilConjectures.CurveTrace.ParallelComponents.Coproduct


