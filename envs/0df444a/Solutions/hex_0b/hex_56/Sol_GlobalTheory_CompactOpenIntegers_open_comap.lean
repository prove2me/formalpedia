-- Prove2me | solution 1 for GlobalTheory.CompactOpenIntegers.open_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:25:31.711112+00:00
-- url     : https://prove2.me/submissions/027757e4-45eb-487c-9ca9-0f4d588a1c3d

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.CompactOpenIntegers
theorem _root_.solution {π : G →* G} (hπ : Continuous π) {H J : Subgroup G} (hH : ∀ g, π g ∈ H)
    (hJ : IsOpen (J.subgroupOf H : Set H)) : IsOpen (J.comap π : Set G) :=
  hJ.preimage (f := fun g => (⟨π g, hH g⟩ : H)) (hπ.subtype_mk hH)
end GlobalTheory.CompactOpenIntegers
