-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:09.434391+00:00
-- url     : https://prove2.me/submissions/01b94770-b8db-4d14-8dd5-1396c1898d5a

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
import Theorems.hex_e5.hex_52.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_graphMap_linS_b65f533c1716
import Theorems.hex_df.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587
import Theorems.hex_07.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
import Theorems.hex_30.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be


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
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
theorem _root_.solution {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} (a : T → ℤ)
    (m n m' n' : T → ℤ)
    (hq : formCoord (∑ s, (m s * a s) • (b' s : Fin i → K)) * formCoord (∑ s, n s • (b' s : Fin i → K)) =
      formCoord (∑ s, (m' s * a s) • (b' s : Fin i → K)) * formCoord (∑ s, n' s • (b' s : Fin i → K))) :
    linS m * fstEmb (linD n) - linS m' * fstEmb (linD n') ∈ stackedGraph b' a := by
  have h := Ideal.Quotient.eq.mpr (mem_dualIdeal_of_isLinAt_quad (isLinAt_linD b' fun s => m s * a s)
    (isLinAt_linD b' n) (isLinAt_linD b' fun s => m' s * a s) (isLinAt_linD b' n') hq)
  rw [map_mul, map_mul] at h
  have hC := congrArg (C : MRing (dualBlocks T) ⧸ dualIdeal b' →+* MvPolynomial Unit _) h
  rw [C_mul, C_mul] at hC
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, graphMap_linS, graphMap_linS, graphMap_fstEmb, graphMap_fstEmb]
  linear_combination (X () : MvPolynomial Unit (MRing (dualBlocks T) ⧸ dualIdeal b')) * hC
end GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
