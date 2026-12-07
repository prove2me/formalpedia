-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.centre_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:55.515482+00:00
-- url     : https://prove2.me/submissions/fdb8842f-0d30-4961-bd26-6d7cdf7aeacd

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_1d.hex_31.Thm_GlobalTheory_Unf_FlagSub_centre_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e6.hex_50.Thm_GlobalTheory_MixModel_HypDec_levi_mul_nC
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nC_add
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_MixModel_HypDec_nC_inv
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_MixModel_HypDec_nC_mul_nB
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_MixPer_Decomp_flag_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution : ((centre d).subgroupOf (flagN d)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (centre_le d)]
  rintro h k ⟨c, rfl⟩ hk
  obtain ⟨u, -, b, c', rfl⟩ := GlobalTheory.MixPer.Decomp.flag_decomp d hk
  refine ⟨skewConj u.1 c, ?_⟩
  have e1 : d.nC c' * d.nC c * (d.nC c')⁻¹ = d.nC c := by
    rw [d.nC_inv, ← d.nC_add, ← d.nC_add]
    congr 1
    abel
  have e2 : d.nB b * d.nC c * (d.nB b)⁻¹ = d.nC c := by
    rw [← d.nC_mul_nB (c := c) (b := b), mul_inv_cancel_right]
  have e3 : d.levi u * d.nC c * (d.levi u)⁻¹ = d.nC (skewConj u.1 c) := by
    rw [d.levi_mul_nC, mul_inv_cancel_right]
  symm
  calc d.levi u * (d.nB b * d.nC c') * d.nC c * (d.levi u * (d.nB b * d.nC c'))⁻¹
      = d.levi u * (d.nB b * (d.nC c' * d.nC c * (d.nC c')⁻¹) * (d.nB b)⁻¹) * (d.levi u)⁻¹ := by group
    _ = d.nC (skewConj u.1 c) := by rw [e1, e2, e3]
end GlobalTheory.Unf.FlagSub
