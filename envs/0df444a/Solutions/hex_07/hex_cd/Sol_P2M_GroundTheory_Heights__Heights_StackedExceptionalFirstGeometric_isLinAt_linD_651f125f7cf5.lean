-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:59.017126+00:00
-- url     : https://prove2.me/submissions/117b67b4-4346-4a9d-89e8-64096444d0b3

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_6c.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (m : T → ℤ) :
    IsLinAt b' (linD m) (∑ s, m s • (b' s : Fin i → K)) := by
  have h := isLinAt_X b'
  unfold IsLinAt at h ⊢
  rw [linD, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul (X ⟨(), s⟩ : MRing (dualBlocks T)) (m s), map_zsmul, h s, map_zsmul, map_zsmul,
    smul_mul_assoc]
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
