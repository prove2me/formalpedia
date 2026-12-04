-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.restrict_smul_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:48:40.068498+00:00
-- url     : https://prove2.me/submissions/4ebe9bc4-3041-4d8c-81c0-09fd0cedde56

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_60.hex_3d.Thm_GroundTheory_PAdicHodge_PhiModule_coe_iterate_restrict
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {Φ : M →ₛₗ[φ] M} {N : Submodule R M}
    [Module.Free R N] [Module.Finite R N] (h : IsStable Φ N) (d : ℕ) (c : R) :
    restrict (c • iterate Φ d) N ((h.iterate d).smul c) = c • iterate (restrict Φ N h) d := by
  ext x
  simp [coe_iterate_restrict h d x]
end GroundTheory.PAdicHodge.PhiModule
