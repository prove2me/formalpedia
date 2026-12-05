-- Prove2me | Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheaf
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:00.038269+00:00
-- url     : https://prove2.me/theorems/8e471f17-fe07-5829-9e0b-228ec1d92aa5
-- title:
--   Extension by zero pulled back along a morphism, and the fibre-vanishing condition
-- statement:
--   Fix $p:X'\to X$ and a locally closed $W\subset X$ (`LocClosed`). Here a `LocClosed X` is a closed immersion $i_Z:Z\to X$ together with a closed immersion $k:T\to Z$; $W=Z\setminus T$ is the open complement with inclusion $j:W\to Z$, so $W$ is locally closed in $X$, and `L.extZero` $=i_{Z*}\circ j_!$ is extension by zero from $W$ to $X$.
--   - `iZ'`, `j'`: the base changes of $i_Z$ and $j$ along $p$; `EZ` and `extZeroPull'` are $j'_!G'$ and its extension to $X'$, for a sheaf $G'$ on $p^{-1}(W)$.
--   - `Fq q G'` is $R^q(p_Z)_*$ of $j'_!G'$, a sheaf on $Z$; `restrFqIso` identifies its restriction to $W$ with $R^q(p_W)_*G'$.
--   - `ShriekFibreVanish p L G'`: for all $q$ and all $t\in T$, the stalk of $R^qp_*(\mathrm{extZeroPull'}\,G')$ at the geometric point over $i_Z(k(t))$ is zero.
--   - `isZero_of_restr_of_pullback`: a sheaf on $Z$ whose restrictions to $Z\setminus T$ and to $T$ vanish is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_00.Def_WeilConjectures_TraceFormula_AdditivityStalk
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero pulled back along a morphism, and the fibre-vanishing condition -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

open ZeroObject in

lemma isZero_of_restr_of_pullback {Z T : Scheme.{0}} (k : T ⟶ Z) [IsClosedImmersion k]
    (F : SmallEtaleAbelianSheaf Z) (hW : IsZero ((restr (jCompl k)).obj F))
    (hT : IsZero ((smallEtalePullback k).obj F)) : IsZero F := by
  have hP := isConservative_openClosed (jCompl k) k (openCompl_cover k)
  let f : F ⟶ 0 := 0
  have : ∀ Φ : (ocPoints (jCompl k) k).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map f) := by
    rintro ⟨_, ⟨t⟩⟩
    cases t with
    | inl t =>
      exact isIso_of_source_target_iso_zero _
        (((sheafFiberOpenIso (jCompl k) k t).app F).trans
          (Functor.map_isZero (sf (Scheme.pointSmallEtale (geomPt _ t))) hW).isoZero)
        ((Functor.map_isZero _ (isZero_zero _))).isoZero
    | inr t =>
      exact isIso_of_source_target_iso_zero _
        (((sheafFiberClosedIso (jCompl k) k t).app F).trans
          (Functor.map_isZero (sf (Scheme.pointSmallEtale (geomPt _ t))) hT).isoZero)
        ((Functor.map_isZero _ (isZero_zero _))).isoZero
  have := (hP.jointlyReflectIsomorphisms Ab.{1}).isIso f
  exact IsZero.of_iso (isZero_zero _) (asIso f)

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

/-- Base change of the closed immersion `L.iZ` along `p`. -/
abbrev iZ' : pullback L.iZ p ⟶ X' := pullback.snd L.iZ p

/-- Base change of the open immersion `L.j` along `p`. -/
abbrev j' : pullback L.j (bcZ L p) ⟶ pullback L.iZ p := pullback.snd L.j (bcZ L p)

/-- Extension by zero of `G'` from `p⁻¹(W)` to `p⁻¹(Z)`. -/
abbrev EZ (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    SmallEtaleAbelianSheaf (pullback L.iZ p) :=
  (shriek (j' p L)).obj G'

/-- Extension by zero of `G'` from `p⁻¹(W)` to `X'`. -/
abbrev extZeroPull' (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    SmallEtaleAbelianSheaf X' :=
  (smallEtalePushforward (iZ' p L)).obj (EZ p L G')

/-- The `q`-th higher direct image along `p_Z` of the extension by zero of `G'`, a sheaf on `Z`. -/
abbrev Fq (q : ℕ) (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    SmallEtaleAbelianSheaf L.Z :=
  (higherDirectImage (bcZ L p) q).obj (EZ p L G')

lemma iZ'_comp : iZ' p L ≫ p = bcZ L p ≫ L.iZ := pullback.condition.symm

/-- Restriction of `Fq q G'` to `W` is `R^q (p_W)_* G'`. -/
def restrFqIso (q : ℕ) (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    (restr L.j).obj (Fq p L q G') ≅ (higherDirectImage (bcW L p) q).obj G' :=
  higherDirectImageRestrIso L.j (bcZ L p) q (EZ p L G') ≪≫
    (higherDirectImage (bcW L p) q).mapIso (asIso ((shriekAdj (j' p L)).unit.app G')).symm

/-- All higher direct images along `p` of the extension by zero of `G'` vanish at the geometric points of `T`. -/
def ShriekFibreVanish (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) : Prop :=
  ∀ (q : ℕ) (t : L.T), IsZero ((Scheme.pointSmallEtale ((geomPt L.T t ≫ L.k) ≫ L.iZ)).sheafFiber
    (A := Ab.{1}).obj ((higherDirectImage p q).obj (extZeroPull' p L G')))

end Setup

end WeilConjectures.TraceFormula.Additivity


