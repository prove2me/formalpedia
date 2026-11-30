-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.ltPoly_pow_smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:07.740378+00:00
-- url     : https://prove2.me/submissions/98b8e72f-86ab-4396-8a27-dda5f7a668c2

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_52.hex_1e.Thm_GroundTheory_LocalField_FormalGroup_psEval_polynomial
import Theorems.hex_b1.hex_71.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_zero
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_f7.hex_c1.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_uniformizer_smul_val
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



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
    (π ^ n • x).val = aeval x.val ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) := by
  have := t2Space_of_isValuativeTopology Ω
  induction n with
  | zero => simp [ltPolyIter_zero]
  | succ n ih =>
    rw [pow_succ', mul_smul, lubinTate_uniformizer_smul_val, psEval_polynomial, ih,
      ltPolyIter_succ, Polynomial.map_comp, aeval_comp]
end GroundTheory.LocalField.FormalGroup
