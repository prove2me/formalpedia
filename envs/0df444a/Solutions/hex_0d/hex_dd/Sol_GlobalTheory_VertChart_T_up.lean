-- Prove2me | solution 1 for GlobalTheory.VertChart.T_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:04:33.666429+00:00
-- url     : https://prove2.me/submissions/8effaa04-1fc2-4964-b2ac-d59a05eb5353

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
variable {n : ℕ} {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
  {π : E → ι → ℂ} {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.VertChart
theorem _root_.solution (hF : IsFlagFamily Y U π A) (hE : IsUnitaryFlagFrame Y H π A e) {x : E}
    (hx : x ∈ Y) : Up ((A x)⁻¹ * e x) := by
  intro a i hia
  have hmem := hE.mem x hx i
  have key : ∀ v ∈ Submodule.span ℂ {v : Fin n → ℂ | ∃ j ≤ i, v = fun a => A x a j},
      ((A x)⁻¹ *ᵥ v) a = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, rfl⟩ := hv
      have hc : (fun a => A x a j) = A x *ᵥ Pi.single j 1 := by
        ext b; simp [mulVec, dotProduct, Pi.single_apply]
      rw [hc, mulVec_mulVec, nonsing_inv_mul _ (hF.isUnit x hx), one_mulVec]
      have : a ≠ j := fun h => by subst h; exact absurd (lt_of_le_of_lt hj hia) (lt_irrefl _)
      simp [Pi.single_apply, this]
    | zero => simp
    | add v w _ _ hv hw => simp [mulVec_add, hv, hw]
    | smul c v _ hv => simp [mulVec_smul, hv]
  have := key _ hmem
  simpa [mul_apply, mulVec, dotProduct] using this
end GlobalTheory.VertChart
