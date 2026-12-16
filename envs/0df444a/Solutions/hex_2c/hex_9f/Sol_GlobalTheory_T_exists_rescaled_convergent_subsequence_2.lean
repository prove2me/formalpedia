-- Prove2me | solution 2 for GlobalTheory.T.exists_rescaled_convergent_subsequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:06:15.123811+00:00
-- url     : https://prove2.me/submissions/596d8ca8-5a25-46a0-a3d3-4f6603498479

import Mathlib
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequence
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_CompanionTheory_LimVec_normalised_subseq_limit
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (g : ℕ → M), (∀ k, g k ≠ 0) → ∃ (c : ℕ → ℂ) (φ : ℕ → ℕ) (G : M), StrictMono φ ∧ G ≠ 0 ∧ ∀ ℓ : Module.Dual ℂ M, Tendsto (fun k => c k * ℓ (g (φ k))) atTop (𝓝 (ℓ G)) := by
  first | exact @GlobalTheory.CompanionTheory.LimVec.normalised_subseq_limit | exact GlobalTheory.CompanionTheory.LimVec.normalised_subseq_limit | (intros; apply GlobalTheory.CompanionTheory.LimVec.normalised_subseq_limit <;> assumption)
end _root_.GlobalTheory.T
