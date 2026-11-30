-- Prove2me | solution 1 for PositivityTheory.Xgp.GenFam.inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:48:11.239461+00:00
-- url     : https://prove2.me/submissions/aabbb4c7-8494-47f8-9b9b-d248aaec7e97

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.GenFam
variable {G : Type} [Field G] {S : Type} {r : S → ℕ}
variable {Ω : Type} [Field Ω] [Algebra Ω G]
namespace PositivityTheory.Xgp.GenFam
theorem _root_.solution {n : ℕ} (F : IntermediateField Ω G) (M : Matrix (Fin n) (Fin n) G) (hd : IsUnit M.det)
    (h : ∀ a b, M a b ∈ F) (a b : Fin n) : M⁻¹ a b ∈ F := by
  let M' : Matrix (Fin n) (Fin n) F := fun a b => ⟨M a b, h a b⟩
  have e : M = M'.map (algebraMap F G) := rfl
  have hd' : IsUnit M'.det := by
    rw [isUnit_iff_ne_zero] at hd ⊢
    intro h0
    apply hd
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have : M⁻¹ = (M'⁻¹).map (algebraMap F G) := by
    apply Matrix.inv_eq_right_inv
    rw [e, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hd', Matrix.map_one _ (map_zero _) (map_one _)]
  rw [this]
  exact (M'⁻¹ a b).2
end PositivityTheory.Xgp.GenFam
