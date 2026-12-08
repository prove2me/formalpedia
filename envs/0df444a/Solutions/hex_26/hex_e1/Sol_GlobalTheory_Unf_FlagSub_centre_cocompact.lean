-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.centre_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:03:06.129621+00:00
-- url     : https://prove2.me/submissions/9ad74925-7cad-4394-907a-8ce0b052bf73

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_0e.hex_58.Thm_GlobalTheory_Unf_FlagSub_continuous_skPart
import Theorems.hex_00.hex_c4.Thm_GlobalTheory_Unf_FlagSub_skew_reduce
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0d.hex_d1.Thm_GlobalTheory_MixModel_HypDec_continuous_nC
import Theorems.hex_6d.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nC_add
import Theorems.hex_42.hex_39.Thm_GlobalTheory_MixModel_HypDec_nC_mem_GQ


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
attribute [local instance] GlobalTheory.Unf.FlagSub.topGrpGA
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution : ∃ K : Set (centre d), IsCompact K ∧
    ∀ m, ∃ γ ∈ (GQ V).subgroupOf (centre d), ∃ k ∈ K, m = γ * k := by
  obtain ⟨K0, hK0, hred⟩ := skew_reduce (D := D) (ρ := ρ)
  let f : Mx D ρ ρ → centre d := fun x => ⟨d.nC (skPart x), skPart x, rfl⟩
  have hf : Continuous f := (d.continuous_nC.comp continuous_skPart).subtype_mk _
  refine ⟨f '' K0, hK0.image hf, fun m => ?_⟩
  obtain ⟨g, c, rfl⟩ := m
  obtain ⟨s, hs, x, hx, rfl⟩ := hred c
  refine ⟨⟨d.nC s, s, rfl⟩, Subgroup.mem_subgroupOf.2 (d.nC_mem_GQ hs), f x, ⟨x, hx, rfl⟩, ?_⟩
  apply Subtype.ext
  change d.nC (s + skPart x) = d.nC s * d.nC (skPart x)
  rw [d.nC_add]
end GlobalTheory.Unf.FlagSub
