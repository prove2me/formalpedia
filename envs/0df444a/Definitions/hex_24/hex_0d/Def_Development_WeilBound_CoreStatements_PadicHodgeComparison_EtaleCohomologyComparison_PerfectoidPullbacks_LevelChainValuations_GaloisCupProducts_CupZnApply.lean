-- Prove2me | Definitions.hex_24.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupZnApply
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_CupZnApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:34:26.349538+00:00
-- url     : https://prove2.me/theorems/240df854-36a2-5f03-bc9e-197f7c103b94
-- title:
--   Cup Zn Apply
-- statement:
--   Definitions and structural lemmas for Cup Zn Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/GaloisCupProducts/CupZnApply.lean

import Mathlib
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_bf.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RHof
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_ReductionChangeLevel
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin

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
variable (M : Model l K)
def cupS (n i j : ℕ) : M.Hc false n i →ₗ[Acris l] M.Hc false n j →ₗ[Acris l] M.Hc false n (i + j) :=
  (CrystallineSemistableComparison.P.cup_bilin (CH.mulP (B.OcA (B.schFn M.p) (okToOC l K) false n)) (rfl : i + j = i + j)).choose
end
section
variable {m : ℕ} (L : Lev (per l K) m) (M : Model l K) (s : ℕ)
def cupZn (n i j : ℕ) : HM (QA L M s) none ((l : L.A) ^ n) i →ₗ[L.A] HM (QA L M s) none ((l : L.A) ^ n) j →ₗ[L.A]
    HM (QA L M s) none ((l : L.A) ^ n) (i + j) :=
  (CrystallineSemistableComparison.P.cup_bilin (sqP (stdI (QA L M s) none ((l : L.A) ^ n))) (rfl : i + j = i + j)).choose
def cupZ (i j : ℕ) : HO (QA L M s) i →ₗ[L.A] HO (QA L M s) j →ₗ[L.A] HO (QA L M s) (i + j) :=
  (CrystallineSemistableComparison.P.cup_bilin (CH.mulP (sP (QA L M s)).A) (rfl : i + j = i + j)).choose
def cupW (i j : ℕ) : HO (QB L M s) i →ₗ[L.B] HO (QB L M s) j →ₗ[L.B] HO (QB L M s) (i + j) :=
  (CrystallineSemistableComparison.P.cup_bilin (CH.mulP (sP (QB L M s)).A) (rfl : i + j = i + j)).choose
end
section
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (M : Model l K) (s : ℕ)
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
namespace CupProductChain
end CupProductChain
end
section
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (M : Model l K) (s : ℕ)
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
def cupOf (rH : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s) none ((l : L.A) ^ n) j) :
    Cup (chainOf hL M s hQ rH) where
  cS n i j := cupS M n i j
  cZn n i j := cupZn L M s n i j
  cZ i j := cupZ L M s i j
  cW i j := cupW L M s i j
  cV i j := cupR M i j
  oneS n := CH.oneH (B.OcA (B.schFn M.p) (okToOC l K) false n)
  oneZ := CH.oneH (sP (QA L M s)).A
  oneV := oneK M.q
end
end CrystallineSemistableComparison.Pb.Kap


