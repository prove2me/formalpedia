-- Prove2me | solution 1 for GlobalTheory.T.fibre_volume_compact_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:27:18.486361+00:00
-- url     : https://prove2.me/submissions/9c3c18c6-9dad-41e5-811c-18918a9302df

import Mathlib
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactBound
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_3a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactBoundStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d4.hex_8d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_FibreBound_compactOpen_mass_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V K : Type) [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [T2Space K] (μ : Measure V) (lam : Measure K) (Q : V → K) (Z : Set V) (m : K → Measure V), Continuous Q → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ Q id Z lam Set.univ m → ∀ P : Set V, IsCompact P → IsOpen P → P ⊆ Z → ∃ c : ℝ≥0, ∀ S : Set K, MeasurableSet S → μ (P ∩ Q ⁻¹' S) ≤ (c : ℝ≥0∞) * lam S := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Free.FibreBound.compactOpen_mass_le | exact GlobalTheory.CompanionTheory.WeilSiegel.Free.FibreBound.compactOpen_mass_le | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Free.FibreBound.compactOpen_mass_le <;> assumption)
end _root_.GlobalTheory.T
