-- Prove2me | solution 2 for GlobalTheory.ThK.Bot.CoefFin.finprod_div_finprod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:19:13.261579+00:00
-- url     : https://prove2.me/submissions/aee641d2-2179-4c03-a317-947815c334c1

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_68.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartz
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocal
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_85.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralConvergent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.CoefFin
open GlobalTheory.TruncFix (truncU)
theorem _root_.solution {ι : Type} (a b : ι → ℂ) (ha : (Function.mulSupport a).Finite) (h0 : ∏ᶠ v, a v ≠ 0)
    (T : Finset ι) (hb : ∀ v ∉ T, b v = a v) : (∏ᶠ v, b v) / ∏ᶠ v, a v = ∏ v ∈ T, b v / a v := by
  classical
  set s := ha.toFinset ∪ T with hs
  have hsa : Function.mulSupport a ⊆ ↑s := by
    intro v hv; simp [s, Function.mem_mulSupport.mp hv]
  have hsb : Function.mulSupport b ⊆ ↑s := by
    intro v hv
    by_cases hT : v ∈ T
    · simp [s, hT]
    · have : a v ≠ 1 := by rw [← hb v hT]; exact hv
      simp [s, this]
  rw [finprod_eq_prod_of_mulSupport_subset a hsa] at h0
  rw [finprod_eq_prod_of_mulSupport_subset b hsb, finprod_eq_prod_of_mulSupport_subset a hsa]
  have hane : ∀ v ∈ s, a v ≠ 0 := Finset.prod_ne_zero_iff.mp h0
  rw [← Finset.prod_div_distrib]
  symm
  apply Finset.prod_subset Finset.subset_union_right
  intro v hv hvT
  rw [hb v hvT, div_self (hane v hv)]
