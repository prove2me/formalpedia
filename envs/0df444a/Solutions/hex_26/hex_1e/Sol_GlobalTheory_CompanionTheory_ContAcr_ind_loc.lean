-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.ind_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:08:53.548876+00:00
-- url     : https://prove2.me/submissions/29a61302-9a35-4ee7-9dbd-4786a0c694b0

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_mem
import Theorems.hex_87.hex_2d.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_not_mem
import Theorems.hex_34.hex_10.Thm_CrystallineSemistableComparison_RL_cont_ex
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) {Γ : Type} [TopologicalSpace Γ]
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (h : A.contR Γ) (z : Γ) :
    ∃ V : Clopens Γ, z ∈ V ∧ ind A V * (h - A.contC Γ (h.1 z)) ∈ Ideal.span {A.contC Γ A.pi} := by
  have hl := h.2 1
  let V : Clopens Γ := ⟨_, hl.isClopen_fiber (Ideal.Quotient.mk _ (h.1 z))⟩
  refine ⟨V, rfl, ?_⟩
  have key := ((RL.cont_ex A Γ).2.2.2 1 (ind A V * (h - A.contC Γ (h.1 z)))).2
  rw [show A.contC Γ A.pi ^ 1 = A.contC Γ A.pi from pow_one _] at key
  refine key fun γ => ?_
  change (ind A V).1 γ * (h.1 γ - h.1 z) ∈ _
  by_cases hγ : γ ∈ V
  · rw [ind_mem A V hγ, one_mul]
    exact Ideal.Quotient.eq.1 hγ
  · rw [ind_not_mem A V hγ, zero_mul]
    exact zero_mem _
end GlobalTheory.CompanionTheory.ContAcr
