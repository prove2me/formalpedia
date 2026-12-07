-- Prove2me | solution 1 for GlobalTheory.T.compact_free_set_projects_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:43:37.886483+00:00
-- url     : https://prove2.me/submissions/0ba774d2-7243-4b4f-8431-684b6178e3f3

import Mathlib
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFreeSetProjectsCompact
import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_1b.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFreeSetProjectsCompactStatement
import Theorems.hex_6e.hex_4c.Thm_GlobalTheory_CompanionTheory_SW_StageF_Tails_exists_compact_tails


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [CommRing K] [TopologicalSpace K] [T2Space K] (M n : ℕ) (Q : Set (Fin (n + 1) → Fin (M + 1) → K)), IsCompact Q → (∀ Y ∈ Q, LinearIndependent K Y) → ∃ C : Set (Fin n → Fin M → K), IsCompact C ∧ (∀ X ∈ C, LinearIndependent K X) ∧ ∀ (A : K) (c : Fin n → K) (X : Fin n → Fin M → K), vec A c X ∈ Q → X ∈ C := by
  first | exact @GlobalTheory.CompanionTheory.SW.StageF.Tails.exists_compact_tails | exact GlobalTheory.CompanionTheory.SW.StageF.Tails.exists_compact_tails | (intros; apply GlobalTheory.CompanionTheory.SW.StageF.Tails.exists_compact_tails <;> assumption)
end _root_.GlobalTheory.T
