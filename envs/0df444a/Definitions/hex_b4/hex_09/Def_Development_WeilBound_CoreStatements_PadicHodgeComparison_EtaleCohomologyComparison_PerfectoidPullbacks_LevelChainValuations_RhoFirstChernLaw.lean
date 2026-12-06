-- Prove2me | Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:40:29.872603+00:00
-- url     : https://prove2.me/theorems/b409e6e0-be9a-52c0-825e-cc274bbf443d
-- title:
--   Rho First Chern Law
-- statement:
--   Definitions and structural lemmas for Rho First Chern Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoFirstChernLaw.lean

import Mathlib
import Definitions.hex_20.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineFirstChernLevelCompat
import Definitions.hex_9e.hex_1d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_FinDefs
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Theorems.hex_3a.hex_fc.Thm_CrystallineSemistableComparison_Pb_redIn_ex
import Theorems.hex_ee.hex_31.Thm_GlobalTheory_CompanionTheory_RedInEx_redIn_ex
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
section
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
def dOf (m n : ℕ) : RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) (S.L m).γ l n :=
  Classical.choose (redIn_ex (S.L m).γ (m + 1) (S.L m).lam ((hS.lev m).lat (m + 1) le_rfl).tf (hC m).1 (hC m).2 n)
theorem hcOf (m n : ℕ) (c : Acris l) :
    (dOf S hS hC m n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ ((S.L m).lam c) :=
  Classical.choose_spec (redIn_ex (S.L m).γ (m + 1) (S.L m).lam ((hS.lev m).lat (m + 1) le_rfl).tf (hC m).1 (hC m).2 n) c
abbrev chK (M : Model l K) (m s : ℕ) : Chain.{1} (per l K).A (S.L m).A (S.L m).B K :=
  chainOf (hS.lev m) M s (qb_le (hS.lev m) M s) (rHof (dOf S hS hC m) (hcOf S hS hC m) M s)
def rhoK {M : Model l K} (a : (dat Amp).Ch M) (j m : ℕ) (x : ((dat Amp).H a).N j)
    (f : Module.Dual K (HdR M.q j) →+ (S.L m).B) : Prop :=
  M.Sm ∧ ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → (chK S hS hC M m s).Rho (show (M.HS false j).lim from x).1 f
variable [FiniteDimensional ℚ_[l] K]
end
end CrystallineSemistableComparison.Pb.Kap


