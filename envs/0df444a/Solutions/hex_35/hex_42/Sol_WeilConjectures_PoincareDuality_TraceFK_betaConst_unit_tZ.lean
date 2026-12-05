-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.betaConst_unit_tZ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:05.63281+00:00
-- url     : https://prove2.me/submissions/be409b3a-cbb3-48a0-ac4f-557bba709e94

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.betaConst_unit_tZ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.GabberAffine

/-- The unit of constant sheaves under pullback -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ))).obj.map (tZ f).op
      ((betaConst f (AddCommGrpCat.of (ULift.{1} ℤ))).hom.app (op (termObj X))
        ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app
          (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1))) =
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} (termIsTerminal Y)).unit.app
      (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by
  let Z : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  have hi : pullbackCoeff f (betaConst f Z) 0 (Ext.mk₀ (𝟙 (const X Z))) =
      Ext.mk₀ (𝟙 (const Y Z)) := by
    rw [← pullbackH_eq_coeff]
    simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    change Ext.mk₀ ((constIso f Z).inv ≫ (smallEtalePullback f).map
      (𝟙 (const X Z)) ≫ (constIso f Z).hom) = Ext.mk₀ (𝟙 (const Y Z))
    congr 1
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have h := WeilConjectures.Etale.equivZero_pullbackCoeff f (betaConst f Z) (termIsTerminal X)
    (termIsTerminal Y) (tZ f) (Ext.mk₀ (𝟙 (const X Z)))
  rw [hi, equiv₀_mk₀, equiv₀_mk₀, Adjunction.homEquiv_id, Adjunction.homEquiv_id] at h
  exact h.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
