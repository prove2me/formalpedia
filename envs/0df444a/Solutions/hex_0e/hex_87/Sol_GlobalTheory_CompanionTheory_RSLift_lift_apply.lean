-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.lift_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:04.302816+00:00
-- url     : https://prove2.me/submissions/2e7c2ac2-bc6c-4015-91ea-64e13591c530

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_CompanionTheory_RSLift_decU_spec
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_CompanionTheory_RSLift_eq_of_decomp
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution (hA : Auto χ A) (γ : GL (Fin 2) ℚ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val)
    {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) :
    lift χ A (diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u) = A h * eta χ u := by
  set g := diagonal ℚ 2 γ * realEmb h * finEmb ℚ 2 u with hg
  obtain ⟨hu', γ', heq⟩ := decU_spec (N := N) g
  exact eq_of_decomp hA (decompGL_spec N g).1 hpos hu' hu (heq.symm.trans hg)
end GlobalTheory.CompanionTheory.RSLift
