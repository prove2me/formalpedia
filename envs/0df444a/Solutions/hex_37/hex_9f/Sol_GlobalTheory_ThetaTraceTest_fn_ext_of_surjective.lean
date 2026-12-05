-- Prove2me | solution 1 for GlobalTheory.ThetaTraceTest.fn_ext_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:09.47552+00:00
-- url     : https://prove2.me/submissions/40b8f04b-b309-45d7-bd1c-549654939dfd

import Mathlib
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaTraceTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution {W Y : Scheme.{0}} (Ψ : W ⟶ Y) [Surjective Ψ] [IsReduced Y] {U : Y.Opens}
    {a b : Γ(Y, U)} (h : ∀ w, Ψ w ∈ U → gs Ψ w U a = gs Ψ w U b) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_basicOpen_eq_bot _ (eq_bot_iff.2 fun y hy => ?_)
  obtain ⟨w, rfl⟩ := Ψ.surjective y
  have hU : Ψ w ∈ U := Y.basicOpen_le _ hy
  have hw : w ∈ W.basicOpen ((Ψ.app U).hom (a - b)) := by
    rw [← Scheme.preimage_basicOpen]; exact hy
  rw [W.mem_basicOpen _ w hU] at hw
  have e := h w hU
  rw [gs_eq _ _ _ hU, gs_eq _ _ _ hU, ← sub_eq_zero, ← map_sub, ← map_sub] at e
  exact absurd (e ▸ hw) not_isUnit_zero
