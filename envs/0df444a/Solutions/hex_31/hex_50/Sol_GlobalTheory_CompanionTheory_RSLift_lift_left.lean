-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.lift_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:54.400504+00:00
-- url     : https://prove2.me/submissions/f08a1401-a230-4490-bfed-8ee8073178e6

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_CompanionTheory_RSLift_decU_spec
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_CompanionTheory_RSLift_lift_apply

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
variable (χ : DirichletCharacter ℂ N)
variable {χ} {A : GL (Fin 2) ℝ → ℂ}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (hA : Auto χ A) (δ : GL (Fin 2) ℚ) (g : AdelicGL ℚ 2) :
    lift χ A (diagonal ℚ 2 δ * g) = lift χ A g := by
  obtain ⟨hu, γ, hg⟩ := decU_spec (N := N) g
  have hpos := (decompGL_spec N g).1
  conv_lhs => rw [hg, ← mul_assoc, ← mul_assoc, ← map_mul]
  rw [lift_apply hA _ hpos hu]
  rfl
end GlobalTheory.CompanionTheory.RSLift
