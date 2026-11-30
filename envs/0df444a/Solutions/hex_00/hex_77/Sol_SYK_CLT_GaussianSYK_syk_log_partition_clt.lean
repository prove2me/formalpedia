-- Prove2me | solution 1 for SYK.CLT.GaussianSYK.syk_log_partition_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:18.632044+00:00
-- url     : https://prove2.me/submissions/81a48844-ab0a-4337-9fdc-e44f7ce5e053

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_32.hex_ab.Def_SYK_Main
public import Theorems.hex_df.hex_74.Thm_SYK_CLT_GaussianSYK_syk_partition_and_log_partition_clt

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT SYK.CLT.GaussianSYK
noncomputable section
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
variable {q : ℕ} (S : Model q)
namespace SYK.CLT.GaussianSYK
theorem _root_.solution (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 → LogPartitionCLTAt S hFE.ℓ β := by
  obtain ⟨βq, hβq, h⟩ := syk_partition_and_log_partition_clt S hFE
  exact ⟨βq, hβq, fun β hβ hβ0 ↦ (h β hβ hβ0).2⟩
end SYK.CLT.GaussianSYK
