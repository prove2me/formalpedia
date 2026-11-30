-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.mem_lubinTateTorsion_ltPoly_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:59.681506+00:00
-- url     : https://prove2.me/submissions/ea8b13b7-27d1-44d3-97b7-0a8a9100a9c4

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_13.hex_d4.Thm_GroundTheory_LocalField_FormalGroup_ltPoly_pow_smul_val
import Theorems.hex_5f.hex_c3.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (n : ℕ)
    (x : IdealPoint Ω (lubinTateFormalGroup hπ (isLubinTateSeries_ltPoly π))) :
    x ∈ lubinTateTorsion Ω (isLubinTateSeries_ltPoly π) n ↔
      aeval x.val ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) = 0 := by
  rw [mem_lubinTateTorsion, ← ltPoly_pow_smul_val]
  exact ⟨fun h => by rw [h]; rfl, fun h => IdealPoint.ext h⟩
end GroundTheory.LocalField.FormalGroup
