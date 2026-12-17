-- Prove2me | solution 1 for GlobalTheory.T.rat_linearIndependent_coords_of_real_independent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:20:38.866141+00:00
-- url     : https://prove2.me/submissions/56a190a6-a0be-4640-8f81-2e021a18be6a

import Mathlib
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependent
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependentStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
theorem _root_.solution : ∀ (g r r₀ : ℕ) (lam : Fin r → Fin g → ℂ) (u : Fin r₀ → Fin g → ℂ) (A : Fin r₀ → Fin r → ℤ), LinearIndependent ℝ u → (∀ i, u i = ∑ m, A i m • lam m) → LinearIndependent ℚ (fun i j => (A i j : ℚ)) := by
  intro g r r₀ lam u A hu hA
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc i
  have h1 : ∀ m, ∑ i, c i * (A i m : ℚ) = 0 := fun m => by
    have := congrFun hc m; simpa [Finset.sum_apply] using this
  have := hu (fun i => (c i : ℝ)) ?_ i
  · exact_mod_cast this
  · simp only [hA, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro m _
    have h3 : ∑ i, (c i : ℝ) • (A i m • lam m) = (∑ i, (c i:ℝ) * (A i m:ℝ)) • lam m := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, Int.cast_smul_eq_zsmul]
    have h2 : (∑ i, (c i:ℝ) * (A i m:ℝ)) = ((∑ i, c i * (A i m:ℚ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, h2, h1 m]; simp
