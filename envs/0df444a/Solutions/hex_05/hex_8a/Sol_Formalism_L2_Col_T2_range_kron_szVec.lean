-- Prove2me | solution 1 for Formalism.L2.Col.T2.range_kron_szVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:47:09.535866+00:00
-- url     : https://prove2.me/submissions/091de920-5971-4222-90d7-a64937acf45e

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_6e.hex_e0.Thm_Formalism_L2_Col_T2_card_SzIdx
import Theorems.hex_6a.hex_ab.Thm_Formalism_L2_Col_T2_kron_szVec_injective
import Theorems.hex_75.hex_e4.Thm_Formalism_L2_Col_T2_kron_szVec_mem
import Theorems.hex_1c.hex_29.Thm_Formalism_L2_Col_RamFun_finrank_ramFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.T2
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type)
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.T2
theorem _root_.solution [FiniteDimensional K M] :
    LinearMap.range (kronMap K M (szVec G)) = RamFun.ramFun K G M := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨F, rfl⟩
    exact kron_szVec_mem G F
  · rw [LinearMap.finrank_range_of_inj (kron_szVec_injective G), RamFun.finrank_ramFun, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, card_SzIdx, smul_eq_mul, mul_comm]
end Formalism.L2.Col.T2
