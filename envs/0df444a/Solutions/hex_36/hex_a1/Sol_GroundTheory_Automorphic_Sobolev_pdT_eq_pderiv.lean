-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.pdT_eq_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:03.997666+00:00
-- url     : https://prove2.me/submissions/ebb0ffbf-3aa8-422c-91e0-2f6a3aa4e395

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_a7.hex_32.Thm_GroundTheory_Automorphic_Sobolev_dT_eq_dList
import Theorems.hex_7e.hex_a0.Thm_GroundTheory_Automorphic_Sobolev_dList_perm
import Theorems.hex_16.hex_1d.Thm_GroundTheory_Automorphic_Sobolev_ofFn_perm_flatMap
import Theorems.hex_be.hex_97.Thm_GroundTheory_Automorphic_Sobolev_mdirList_eq_map
import Theorems.hex_87.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_ofFn_mdir
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_44.hex_ec.Thm_P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : 𝔼 → ℂ} (hu : ContDiff ℝ ∞ u) {k : ℕ} (J : Fin k → Fin n) :
    pdT J u = pderiv (tupleCount J) u := by
  rw [pdT, pderiv_eq_dT', dT_eq_dList hu, dT_eq_dList hu, ofFn_mdir, mdirList_eq_map]
  apply dList_perm hu
  rw [show List.ofFn (fun l => ev (J l)) = (List.ofFn J).map ev by simp [List.map_ofFn, Function.comp_def]]
  exact (ofFn_perm_flatMap J).map ev
end GroundTheory.Automorphic.Sobolev
