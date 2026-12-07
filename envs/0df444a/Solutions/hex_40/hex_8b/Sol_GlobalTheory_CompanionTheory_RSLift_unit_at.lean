-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.unit_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:35.733874+00:00
-- url     : https://prove2.me/submissions/ef8b8f40-c972-4d4f-9156-aab0ed14a92d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_01.hex_09.Thm_GroundTheory_Global_IdeleGroup_mem_finiteLevel
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution {d : 𝔸fˣ} (hd : d ∈ IdeleGroup.finiteLevel 0) (v : Pl) :
    (d : 𝔸f) v ∈ v.adicCompletionIntegers ℚ ∧ ((d⁻¹ : 𝔸fˣ) : 𝔸f) v ∈ v.adicCompletionIntegers ℚ := by
  have h := IdeleGroup.mem_finiteLevel.1 hd v
  rw [Pi.zero_apply, unitsLevel_zero, Submonoid.mem_units_iff] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rwa [← map_inv] at h2
end GlobalTheory.CompanionTheory.RSLift
