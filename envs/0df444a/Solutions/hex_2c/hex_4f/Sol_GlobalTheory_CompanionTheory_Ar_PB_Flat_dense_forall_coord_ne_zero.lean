-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.dense_forall_coord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:00.506315+00:00
-- url     : https://prove2.me/submissions/0a8d9ee5-c993-4e5c-b5c6-aa7adfd5f8db

import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_fc.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
theorem _root_.solution : ∀ n : ℕ, Dense {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by
  intro n
  have h : {z : Fin n → ℂ | ∀ i, z i ≠ 0} = Set.pi Set.univ (fun _ => ({0}ᶜ : Set ℂ)) := by
    ext z
    simp
  rw [h]
  exact dense_pi Set.univ (fun _ _ => dense_compl_singleton 0)
end GlobalTheory.CompanionTheory.Ar.PB.Flat
