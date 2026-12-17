-- Prove2me | solution 1 for GlobalTheory.T.linearIndependent_real_combinations_of_independent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:20:16.026071+00:00
-- url     : https://prove2.me/submissions/99f5439f-7d40-4fd4-8573-f396dbe13e39

import Mathlib
import Definitions.hex_02.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRealCombinationsOfIndependent
import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRealCombinationsOfIndependentStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (g r d : ℕ) (x : Fin r → Fin g → ℂ) (e : Fin d → Fin r → ℝ), LinearIndependent ℝ x → LinearIndependent ℝ e → LinearIndependent ℝ (fun i => ∑ m, (e i m : ℂ) • x m) := by
  intro g r d x e hx he
  rw [Fintype.linearIndependent_iff] at he hx ⊢
  intro c hc
  apply he c
  funext m
  have := hx (fun m => ∑ i, c i * e i m) ?_ m
  · simpa [Finset.sum_apply] using this
  · rw [← hc]
    simp only [Finset.smul_sum, Finset.sum_smul, Complex.coe_smul, smul_smul]
    exact Finset.sum_comm
