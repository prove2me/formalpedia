-- Prove2me | solution 1 for GlobalTheory.T.contracting_double_coset_volume_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:07.27962+00:00
-- url     : https://prove2.me/submissions/0bb10f1a-0f4b-4612-bb97-4944f4bd7f61

import Mathlib
import Definitions.hex_cb.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBound
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_b7.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBoundStatement
import Theorems.hex_fb.hex_70.Thm_GlobalTheory_CompanionTheory_ContractVolume_volume_lower_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), (∀ a, 0 < d a) → ∀ (t : kˣ), ValuativeRel.valuation k (t : k) < 1 → ∀ (j : Fin h), j.val + 1 < h → ∀ (m : ℕ), 1 ≤ m → ∀ [MeasurableSpace (AdGL k N)] [BorelSpace (AdGL k N)] (μ : MeasureTheory.Measure (AdGL k N)), μ.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ENNReal.ofReal (c * ((modulus k (fun a => Fin (d a)) (Zl.JC.zj d t j))⁻¹) ^ r) ≤ μ ((QuotientGroup.mk : GL (Fin N) k → AdGL k N) '' {g | ∃ x ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m, ∃ y ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m, g = x * (leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j)) ^ r * y}) := by
  first | exact @GlobalTheory.CompanionTheory.ContractVolume.volume_lower_bound | exact GlobalTheory.CompanionTheory.ContractVolume.volume_lower_bound | (intros; apply GlobalTheory.CompanionTheory.ContractVolume.volume_lower_bound <;> assumption)
end _root_.GlobalTheory.T
