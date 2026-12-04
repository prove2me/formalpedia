-- Prove2me | solution 1 for GlobalTheory.CuspAE.setIntegral_constTermOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:18:31.160182+00:00
-- url     : https://prove2.me/submissions/e6ad3b33-9357-4381-a4f8-7c89ed2ce443

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Definitions.hex_3b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidalStatement
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Theorems.hex_80.hex_11.Thm_GlobalTheory_CuspAE_integrable_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_32.hex_52.Thm_GlobalTheory_AutomorphicL2Pointwise_integrable_prod
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_Cusp_Cocompact_isProbabilityMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspAE
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] {φ : G → ℂ} {S : Set G}
variable [LocallyCompactSpace N]
namespace GlobalTheory.CuspAE
theorem _root_.solution (hc : Cocompact Γ N) (hφ : LeftInv Γ φ) (hm : StronglyMeasurable φ)
    (hi : LocallyIntegrable φ μ) (hS : IsCompact S) :
    ∫ y in S, constTermOn Γ N φ y ∂μ = ∫ q, ∫ y in S, φ ((q.out : N) * y) ∂μ ∂probMeasure Γ N := by
  have := hc.isProbabilityMeasure
  exact (integral_integral_swap (f := fun (q : Quot (Γ.subgroupOf N)) y => φ ((q.out : N) * y))
    (integrable_prod hc hφ hm hi hS)).symm
end GlobalTheory.CuspAE
