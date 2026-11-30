-- Prove2me | Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
-- name    : Carlson_R_Continuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:59:26.989045+00:00
-- url     : https://prove2.me/theorems/48ae9401-eced-560e-8f89-4be805bc18f8
-- title:
--   Continuation
-- statement:
--   Definitions and structural lemmas for Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_b4.hex_5d.Thm_DirichletTransform_exists_entire_regDirichletContinuation_of_contDiffNear

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def IsRegCarlsonRContinuation (t : ℂ) (z : ι → ℂ) (G : (ι → ℂ) → ℂ) : Prop :=
  IsRegCarlsonContinuation (fun w ↦ w ^ t) z G
theorem contDiffNearStdSimplex_cpow_carlsonAffineForm (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (N : ℕ) :
    ContDiffNearStdSimplex N (fun u : ι → ℝ ↦ carlsonAffineForm z u ^ t) := by
  have hpow : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ t) slitPlane := by
    intro w hw
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem hw] with v hv
    exact differentiableAt_id.cpow_const hv
  have haffine : ContDiff ℝ N (fun u : ι → ℝ ↦ carlsonAffineForm z u) := by
    unfold carlsonAffineForm
    exact ContDiff.sum fun i _ ↦
      (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff).mul contDiff_const
  refine ⟨carlsonAffineForm z ⁻¹' slitPlane,
    isOpen_slitPlane.preimage (continuous_carlsonAffineForm z),
    fun u hu ↦ carlsonAffineForm_mem_slitPlane hz hu, ?_⟩
  exact (hpow.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp
    haffine.contDiffOn (fun _ hu ↦ hu)
theorem exists_isRegCarlsonRContinuation (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    ∃ G : (ι → ℂ) → ℂ, IsRegCarlsonRContinuation t z G := by
  obtain ⟨G, hG, hEq⟩ := exists_entire_regDirichletContinuation_of_contDiffNear
    (contDiffNearStdSimplex_cpow_carlsonAffineForm t hz)
  exact ⟨G, hG, fun b hb ↦ hEq hb⟩
def regCarlsonRContinued (t : ℂ) (z : ι → ℂ) (hz : z ∈ carlsonRVariableDomain) :
    (ι → ℂ) → ℂ :=
  (exists_isRegCarlsonRContinuation t hz).choose
end DirichletTransform
end CarlsonR


