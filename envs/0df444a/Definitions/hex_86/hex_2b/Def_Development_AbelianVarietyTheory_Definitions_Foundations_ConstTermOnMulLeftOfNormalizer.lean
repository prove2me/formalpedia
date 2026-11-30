-- Prove2me | Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:14:07.411221+00:00
-- url     : https://prove2.me/theorems/862b63fc-9b75-52fa-a552-bb4dc06c6084
-- title:
--   Const Term On Mul Left Of Normalizer
-- statement:
--   Definitions and structural lemmas for Const Term On Mul Left Of Normalizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstTermOnMulLeftOfNormalizer.lean

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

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
namespace GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
def Cocompact : Prop := ∃ K : Set N, IsCompact K ∧ ∀ n : N, ∃ γ ∈ Γ.subgroupOf N, γ * n ∈ K
instance discreteTopology_subgroupOf [DiscreteTopology Γ] : DiscreteTopology (Γ.subgroupOf N) :=
  .of_continuous_injective (f := fun x : Γ.subgroupOf N => (⟨x.1.1, x.2⟩ : Γ))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Γ => z.1) h))
instance secondCountable_subgroup [SecondCountableTopology G] : SecondCountableTopology N :=
  TopologicalSpace.Subtype.secondCountableTopology _
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
def probMeasure : Measure (Quot (Γ.subgroupOf N)) :=
  (quotMeasure (Γ.subgroupOf N) Measure.haar univ)⁻¹ • quotMeasure (Γ.subgroupOf N) Measure.haar
def constTermOn (φ : G → ℂ) (x : G) : ℂ := ∫ q, φ ((q.out : N) * x) ∂probMeasure Γ N
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}
namespace Cocompact
variable (hc : Cocompact Γ N)
include hc
end Cocompact
end GlobalTheory.Cusp
end


