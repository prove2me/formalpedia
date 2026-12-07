-- Prove2me | Definitions.hex_23.hex_a8.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproductHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKCompactCoproductHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:54.049907+00:00
-- url     : https://prove2.me/theorems/23a89959-3b30-5b9b-9aaf-2ffeed34f6e8
-- title:
--   Compactly supported cohomology of a finite sum
-- statement:
--   `compactHCoproduct`: $H^q_c(U,\bigoplus_iG_i)\cong\bigoplus_iH^q_c(U,G_i)$ for finite sums.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology of a finite sum -/

open private WeilConjectures.PoincareDuality.TraceFK.preservesSum from Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private preservesSum from Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported cohomology of a finite coproduct is the coproduct. -/
def compactHCoproduct {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [CompactSpace P] [QuasiSeparatedSpace P] (q : ℕ)
    {I : Type} (G : I → SmallEtaleAbelianSheaf U) [HasCoproduct G] :
    IsColimit (Cofan.mk ((compactH j q).obj (∐ G)) (fun i ↦ (compactH j q).map (Sigma.ι G i)) :
      Cofan fun i ↦ (compactH j q).obj (G i)) := by
  let D := liftToFinsetObj (Discrete.functor G)
  let J := shriek j
  let H := Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) q
  let E := extFunctorObj.{1} (freeSheaf (Scheme.smallEtaleTopology P) (topEtale P)) q
  have : IsIso (colimit.post (D ⋙ J) E) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (CohColim.bijective_colimit_post_top (X := P) q (D ⋙ J))
  haveI : PreservesColimit (D ⋙ J) E := preservesColimit_of_isIso_post _ _
  haveI : PreservesColimit (D ⋙ J) H := preservesColimit_of_natIso _ (CurveTr.extH P q)
  haveI : PreservesColimit D (J ⋙ H) := inferInstance
  exact preservesSum (J ⋙ H) G

end WeilConjectures.PoincareDuality.TraceFK


