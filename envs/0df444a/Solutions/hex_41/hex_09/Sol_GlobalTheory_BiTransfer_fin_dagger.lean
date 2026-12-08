-- Prove2me | solution 1 for GlobalTheory.BiTransfer.fin_dagger
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:30:31.077893+00:00
-- url     : https://prove2.me/submissions/a309f2e6-89c0-478b-b089-0c7b0c5c61ab

import Mathlib
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsBiSmooth
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_BiTransfer_finPart_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0f.hex_8b.Thm_GlobalTheory_MixModel_map_mul_eq_zero_left
import Theorems.hex_ac.hex_75.Thm_GlobalTheory_MixModel_map_mul_eq_zero_right
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.SeeSaw GlobalTheory.ChiGrid GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BiTransfer
variable {D : D7}
namespace GlobalTheory.BiTransfer
theorem _root_.solution (S T : HSp D) {x : WO S T} (hx : x.map (finPart D) = 0) : (dagger S T x).map (finPart D) = 0 := by
  refine map_mul_eq_zero_right _ _ (map_mul_eq_zero_left _ ?_ _)
  funext i j
  have := congrFun (congrFun hx j) i
  change finPart D (x j i) = 0 at this
  change finPart D (cA D (x j i)) = 0
  rw [finPart_conj, this, map_zero]
end GlobalTheory.BiTransfer
