-- Prove2me | solution 1 for GlobalTheory.Cusp.Cocompact.continuous_constTermOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:07:20.400903+00:00
-- url     : https://prove2.me/submissions/24f7169d-11ee-4f89-8c81-e603221e961c

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_Cusp_leftInv_integrand
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_Cusp_Cocompact_isProbabilityMeasure
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}
open GlobalTheory.Cusp.Cocompact
variable (hc : Cocompact Γ N)
include hc
namespace GlobalTheory.Cusp.Cocompact
theorem _root_.solution [LocallyCompactSpace G] (hφ : LeftInv Γ φ) (hφc : Continuous φ) :
    Continuous (constTermOn Γ N φ) := by
  have := hc.isProbabilityMeasure
  obtain ⟨K, hK, hs⟩ := id hc
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, hU, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC⟩ := (hK.prod hU).exists_bound_of_continuousOn (f := fun p : N × G => φ (p.1 * p.2)) (by fun_prop)
  refine continuousAt_of_dominated (bound := fun _ => C) (.of_forall fun y => (hc.integrable hφ hφc y).1)
    (Filter.Eventually.mono hx fun y hy => .of_forall fun q => ?_) (integrable_const C) (.of_forall fun q => by fun_prop)
  obtain ⟨γ, hγ, hk⟩ := hs q.out
  exact (congrArg norm (leftInv_integrand hφ y γ hγ q.out)).ge.trans (hC (_, y) ⟨hk, hy⟩)
end GlobalTheory.Cusp.Cocompact
