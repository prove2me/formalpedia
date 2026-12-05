-- Prove2me | Definitions.hex_f7.hex_9e.Def_WeilConjectures_PoincareDuality_ProperTopTraceHeavy
-- name    : WeilConjectures_PoincareDuality_ProperTopTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T08:07:34.086583+00:00
-- url     : https://prove2.me/theorems/f79e44a0-ef7b-5fc7-97b1-50d4259ea4df
-- title:
--   Top levels of a proper scheme
-- statement:
--   `properTopLevels`: for $X$ proper and locally projective of dimension $d$ over an algebraically closed field, the compatible system $H^{2d}(X,\Lambda_\nu)\to\Lambda_\nu$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy
import Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Top levels of a proper scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

open WeilConjectures.TraceFormula.Assembly (iotaLam)
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.Etale.TraceFlat

/-- The compatible system `H^{2d}(X, Λ_ν) ⟶ Λ_ν` for a proper scheme. -/
def properTopLevels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K))
    [IsProper g] (hproj : TraceFormula.Additivity.LocallyProjective K g)
    (d : ℕ) [SmoothOfRelativeDimension d g] :
    {t : LamSeq ℓ X ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d) ⟶ CurveTr.Lseq ℓ //
      ConnectedSpace X → IsIso t} := by
  haveI : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by simpa only [Category.id_comp]
    using (inferInstance : SmoothOfRelativeDimension d g)
  let T := generatorTraces ℓ hℓ (𝟙 X) g hproj d
  let e := properLevelIso X (2 * d)
  let t : LamSeq ℓ X ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d) ⟶ CurveTr.Lseq ℓ :=
    NatTrans.ofSequence (fun ν ↦ e.inv.app _ ≫ T.tr (𝟙 X) ν) (by
      intro ν
      have hn := e.inv.naturality ((Const X).map (iotaLam.{0} ℓ ν))
      have hL : (CurveTr.Lseq ℓ).map (homOfLE (ν.le_add_right 1)) = iotaLam.{0} ℓ ν :=
        Functor.ofSequence_map_homOfLE_succ _ ν
      simp only [Functor.comp_map, hL]
      change ((Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((Const X).map (iotaLam.{0} ℓ ν))) ≫
          (e.inv.app _ ≫ T.tr (𝟙 X) (ν + 1)) = (e.inv.app _ ≫ T.tr (𝟙 X) ν) ≫ iotaLam.{0} ℓ ν
      have ht :
          (shriek (𝟙 X) ⋙ shriek (𝟙 X) ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
            ((Const X).map (iotaLam.{0} ℓ ν)) ≫ T.tr (𝟙 X) (ν + 1) =
          T.tr (𝟙 X) ν ≫ iotaLam.{0} ℓ ν := T.levels (𝟙 X) ν
      rw [← Category.assoc, hn, Category.assoc, ht]
      exact (Category.assoc (e.inv.app (const X (Lam.{0} ℓ ν))) (T.tr (𝟙 X) ν)
        (iotaLam.{0} ℓ ν)).symm)
  refine ⟨t, fun h ↦ ?_⟩
  haveI : ConnectedSpace X := h
  haveI : ∀ ν, IsIso (t.app ν) := by
    intro ν
    change IsIso (e.inv.app _ ≫ T.tr (𝟙 X) ν)
    have : IsIso (T.tr (𝟙 X) ν) := T.connected (𝟙 X) ν
    infer_instance
  exact NatIso.isIso_of_isIso_app t

end WeilConjectures.PoincareDuality.TraceFK


