-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.decU_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:06.379373+00:00
-- url     : https://prove2.me/submissions/cc5127bf-ce0f-4539-abbb-cf68cd98d64f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel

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
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (g : AdelicGL ℚ 2) : decU N g ∈ Gamma0Level N ∧
    ∃ γ : GL (Fin 2) ℚ, g = diagonal ℚ 2 γ * realEmb (decompGL N g) * finEmb ℚ 2 (decU N g) :=
  ⟨(decompGL_spec N g).2.choose_spec.choose_spec.1, _, (decompGL_spec N g).2.choose_spec.choose_spec.2⟩
end GlobalTheory.CompanionTheory.RSLift
