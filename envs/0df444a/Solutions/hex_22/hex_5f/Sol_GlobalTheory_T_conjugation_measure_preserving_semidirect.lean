-- Prove2me | solution 1 for GlobalTheory.T.conjugation_measure_preserving_semidirect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:39:52.741734+00:00
-- url     : https://prove2.me/submissions/434f2d75-9020-441e-93ca-d234a866891c

import Mathlib
import Definitions.hex_2e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirect
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
import Theorems.hex_a9.hex_7d.Thm_GlobalTheory_SupMeasInv_supMeas_inv_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), (∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N) → ∀ (νN : Measure N), (∀ n : N, MeasurePreserving (· * n) νN νN) → MeasurePreserving (fun n : N => n⁻¹) νN νN → (∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN) → MeasurePreserving (fun p : ↥(Q ⊔ N) => p⁻¹) (supMeas N Q νN) (supMeas N Q νN) := by
  first | exact @GlobalTheory.SupMeasInv.supMeas_inv_invariant | exact GlobalTheory.SupMeasInv.supMeas_inv_invariant | (intros; apply GlobalTheory.SupMeasInv.supMeas_inv_invariant <;> assumption)
end _root_.GlobalTheory.T
