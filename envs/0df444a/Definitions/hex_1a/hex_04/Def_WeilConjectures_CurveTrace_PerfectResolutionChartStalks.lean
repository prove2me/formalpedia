-- Prove2me | Definitions.hex_1a.hex_04.Def_WeilConjectures_CurveTrace_PerfectResolutionChartStalks
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:08:59.730342+00:00
-- url     : https://prove2.me/theorems/1a04fcbe-8ff1-555f-9e00-20889c93c594
-- title:
--   Stalks of free sheaves
-- statement:
--   For an étale $U$ and a point $\Phi$: `fibreIndex U Φ`: the fibre of $U$ at $\Phi$; `freeFibreIso`: the stalk of $\mathbb Z[U]$ is the free abelian group on it; `fibreIso`, `fibreLinearEquiv`: the stalk of $\mathbb Z[U]/n$ is $\mathbb Z/n^{(\text{fibre})}$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_03.hex_6b.Def_WeilConjectures_CurveTrace_PerfectFunctorCoefficientQuotients
import Definitions.hex_7a.hex_ed.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFreeReduction
import Definitions.hex_bb.hex_52.Def_WeilConjectures_CurveTrace_PerfectResolutionChartBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of free sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ResolutionChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Etale)
  (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X))

/-- The fibre of an étale object at a point of the site. -/
abbrev fibreIndex : Type 1 := Φ.presheafFiber.obj (uliftYoneda.{1}.obj U)

/-- The stalk of a free sheaf as a free abelian group. -/
def freeFibreIso : Φ.sheafFiber.obj (freeSheaf (smallEtaleSiteTopology X) U) ≅
    AddCommGrpCat.free.obj (fibreIndex U Φ) :=
  (Φ.presheafToSheafCompSheafFiberIso Ab.{1}).app (freePresheaf U) ≪≫
    (Φ.presheafFiberCompIso AddCommGrpCat.free.{1}).app (uliftYoneda.{1}.obj U)

local instance perfectParallelResolutionChartStalksAdditive : (Φ.sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (n : ℕ)

/-- The stalk of the free sheaf modulo `n` as finitely supported functions. -/
def fibreIso : Φ.sheafFiber.obj (generator U n) ≅
    AddCommGrpCat.of (fibreIndex U Φ →₀ ZMod n) :=
  functorCoefficientQuotientIso Φ.sheafFiber (freeSheaf (smallEtaleSiteTopology X) U) n ≪≫
    cokernel.mapIso _ _ (freeFibreIso U Φ) (freeFibreIso U Φ) (by
      simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, Category.comp_id]) ≪≫
    FreeReduction.iso (fibreIndex U Φ) n

/-- The same identification as `ZMod n`-modules. -/
def fibreLinearEquiv :
    let B := Φ.sheafFiber.obj (generator U n)
    letI := TorsionActions.coefficientModule n B
      (TorsionActions.throughKilled Φ.sheafFiber n (generator U n) (killed U n))
    B ≃ₗ[ZMod n] (fibreIndex U Φ →₀ ZMod n) := by
  let B := Φ.sheafFiber.obj (generator U n)
  letI := TorsionActions.coefficientModule n B
    (TorsionActions.throughKilled Φ.sheafFiber n (generator U n) (killed U n))
  let e := (fibreIso U Φ n).addCommGroupIsoToAddEquiv
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

end WeilConjectures.CurveTrace.ResolutionChart


