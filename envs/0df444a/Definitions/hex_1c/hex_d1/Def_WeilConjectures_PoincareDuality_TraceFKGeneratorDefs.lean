-- Prove2me | Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:43.242454+00:00
-- url     : https://prove2.me/theorems/1cd1819c-850c-5be5-94da-e51d06b5df98
-- title:
--   Generator traces
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. `etaleAug a A`: the augmentation $a_!A\to A$; `genTransition`: the transition $(a\circ b)_!A\to a_!A$; `GeneratorTraces ℓ j d`: compatible traces $H^{2d}_c(U,a_!\Lambda_\nu)\to\Lambda_\nu$ for all étale $a$ and all $\nu$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator traces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The constant sheaf functor on `X`. -/
abbrev Const (X : Scheme.{0}) := constantSheaf (smallEtaleSiteTopology X) Ab.{1}

/-- Compactly supported cohomology `H^r(P, j_! -)` on `U`. -/
abbrev compactH {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (r : ℕ) : SmallEtaleAbelianSheaf U ⥤ Ab.{1} :=
  shriek j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) r

/-- The augmentation `a_! A ⟶ A`. -/
def etaleAug {V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (A : Ab.{1}) :
    (shriek a).obj (const V A) ⟶ const U A :=
  (shriek a).map (((restrIsoPullback a).app (const U A)) ≪≫ constIso a A).inv ≫
    (shriekAdj a).counit.app (const U A)

/-- The transition map `(b ≫ a)_! A ⟶ a_! A`. -/
def genTransition {W V U : Scheme.{0}} (a : V ⟶ U) [Etale a]
    (b : W ⟶ V) [Etale b] (A : Ab.{1}) :
    (shriek (b ≫ a)).obj (const W A) ⟶ (shriek a).obj (const V A) :=
  (shriekCompIso b a).hom.app _ ≫ (shriek a).map (etaleAug b A)

/-- Compatible traces `H^{2d}_c(U, a_! Λ_ν) ⟶ Λ_ν` for étale `a` and all `ν`. -/
structure GeneratorTraces (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d : ℕ) where
  tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
    (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν
  transition : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b]
    (ν : ℕ), (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν =
      tr (b ≫ a) ν
  levels : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
    (compactH j (2 * d)).map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫
      tr a (ν + 1) = tr a ν ≫ iotaLam.{0} ℓ ν
  connected : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] [ConnectedSpace V] (ν : ℕ),
    IsIso (tr a ν)

end WeilConjectures.PoincareDuality.TraceFK


