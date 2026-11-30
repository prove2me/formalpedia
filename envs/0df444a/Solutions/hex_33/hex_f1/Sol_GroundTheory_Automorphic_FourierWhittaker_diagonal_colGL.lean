-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.diagonal_colGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:58.273927+00:00
-- url     : https://prove2.me/submissions/16386ba5-2732-42ff-b198-4e43e40e324e

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_db.hex_36.Thm_GroundTheory_Automorphic_FourierWhittaker_map_colGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply



set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (k : ℕ) (ξ : Fin k → K) :
    AdelicGLn.diagonal K n (colGL k ξ) = colGL k (fun i => algebraMap K 𝔸[K] (ξ i)) := by
  refine Units.ext ?_
  ext a b
  rw [AdelicGLn.diagonal_apply, ← map_colGL (algebraMap K 𝔸[K]), Matrix.map_apply]
end GroundTheory.Automorphic.FourierWhittaker
