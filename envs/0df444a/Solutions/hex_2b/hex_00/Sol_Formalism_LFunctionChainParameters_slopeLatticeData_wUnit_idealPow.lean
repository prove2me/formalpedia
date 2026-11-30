-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.slopeLatticeData.wUnit_idealPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T11:35:07.087335+00:00
-- url     : https://prove2.me/submissions/10ab0d8e-f779-4238-b95c-2db2bd562880

import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_66.hex_4c.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedMeanLemmaNeedsDegree
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Theorems.hex_72.hex_e0.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_one
import Theorems.hex_57.hex_72.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_mul
import Theorems.hex_32.hex_a8.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_zpow
import Theorems.hex_e5.hex_5e.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_other
import Theorems.hex_9b.hex_7b.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_self
import Theorems.hex_32.hex_f3.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealPow_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.slopeLatticeData
open Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.LFunctionChainParameters.slopeLatticeData
theorem _root_.solution (w : FinPl K) {ϖ : 𝓞 K} (h1 : ϖ ∈ w.1) (h2 : ϖ ∉ w.1 ^ 2)
    (n : FinPl K →₀ ℤ) : WUnit w.1 (idealPow n *
      ((FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K ϖ) : FI) ^
        (n w))⁻¹) := by
  classical
  have := w.2.isPrime
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; exact h2 (Ideal.zero_mem _)
  have hϖK : algebraMap (𝓞 K) K ϖ ≠ 0 := by
    intro h0
    exact hϖ0 (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  set Pw : FI := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K ϖ)
    with hPw
  have hPw0 : Pw ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.2 hϖK
  induction n using Finsupp.induction_linear with
  | zero =>
    have : idealPow (0 : FinPl K →₀ ℤ) = 1 := by unfold idealPow; exact Finsupp.prod_zero_index
    rw [this, Finsupp.zero_apply, zpow_zero, inv_one, mul_one]
    exact wUnit_one w.1
  | add f g hf hg =>
    rw [idealPow_add, Finsupp.add_apply, zpow_add₀ hPw0, mul_inv, mul_mul_mul_comm]
    exact wUnit_mul w.1 hf hg
  | single a k =>
    have : idealPow (Finsupp.single a k) = (a.1 : FI) ^ k := by
      unfold idealPow
      exact Finsupp.prod_single_index (zpow_zero _)
    rw [this, Finsupp.single_apply]
    by_cases ha : a = w
    · subst ha
      rw [if_pos rfl, ← inv_zpow, ← mul_zpow]
      exact wUnit_zpow a.1 (wUnit_self a h1 h2) k
    · rw [if_neg ha, zpow_zero, inv_one, mul_one]
      exact wUnit_zpow w.1 (wUnit_other w a ha) k
end Formalism.LFunctionChainParameters.slopeLatticeData
