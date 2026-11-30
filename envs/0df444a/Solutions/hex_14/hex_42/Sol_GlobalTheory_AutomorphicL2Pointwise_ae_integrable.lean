-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Pointwise.ae_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:40.38666+00:00
-- url     : https://prove2.me/submissions/5ec0e808-7a6c-4188-8637-ff46ac600f4e

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Theorems.hex_32.hex_52.Thm_GlobalTheory_AutomorphicL2Pointwise_integrable_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AutomorphicL2Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {f : G → ℂ}
variable [SigmaFinite μ]
namespace GlobalTheory.AutomorphicL2Pointwise
theorem _root_.solution (hf : Integrable f μ) (F : L2 Γ μ) :
    ∀ᵐ q ∂quotMeasure Γ μ, Integrable (fun y => f y * F (rmul Γ y q)) μ :=
  ae_of_forall_measure_lt_top_ae_restrict _ fun _ _ hs => (integrable_prod hf F hs.ne).prod_right_ae
end GlobalTheory.AutomorphicL2Pointwise
