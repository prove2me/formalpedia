-- Prove2me | Definitions.hex_27.hex_45.Def_WeilConjectures_Etale_O4e8shEqHeavy3
-- name    : WeilConjectures_Etale_O4e8shEqHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T01:33:52.149502+00:00
-- url     : https://prove2.me/theorems/27450672-c9d6-5602-b120-03636651a9c7
-- title:
--   The model trace of a chart at one level
-- statement:
--   `o4e8mtl` is the component at $\nu$ of the model trace `modelTraceLevels` of a chart $u:W\to\mathbb A^d_K$ with finite model $a$, read in a model $c$ of $W\to\operatorname{Spec}K$: a map $H^{2d}(c.P,c.j_!\Lambda_\nu)\to\Lambda_\nu$.\n\n**Formalization Note.** This bundle holds only this map; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy
import Definitions.hex_9e.hex_f2.Def_WeilConjectures_Etale_O4e8shEq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The model trace of a chart at one level -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The component at `ν` of `modelTraceLevels`: a map `H^{2d}(c.P, c.j_! Λ_ν) ⟶ Λ_ν`. -/
noncomputable def o4e8mtl (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {W : Scheme.{0}} {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).obj ((shriek c.j).obj (const W (Lam.{0} ℓ ν))) ⟶
      Lam.{0} ℓ ν :=
  (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν

end WeilConjectures.Etale


