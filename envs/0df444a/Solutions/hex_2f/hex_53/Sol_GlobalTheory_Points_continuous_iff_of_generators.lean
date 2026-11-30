-- Prove2me | solution 1 for GlobalTheory.Points.continuous_iff_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:00:58.163469+00:00
-- url     : https://prove2.me/submissions/c98c1348-8ce9-4aa9-a2c1-e8c25a833aac

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_71.hex_b0.Thm_GlobalTheory_Points_tendsto_iff_of_generators
import Theorems.hex_be.hex_05.Thm_GlobalTheory_Points_PtsOver_tendsto_iff_of_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.Points
theorem _root_.solution {B : Type*} [TopologicalSpace B] {e : B → (Sp C ⟶ X)} {ι : Sort*}
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : iSup U = ⊤) {s : ∀ i, Set Γ(X, U i)}
    (hs : ∀ i, Subring.closure (s i) = ⊤) :
    Continuous e ↔ ∀ i, IsOpen {b | ⊤ ≤ e b ⁻¹ᵁ U i} ∧
      ∀ f ∈ s i, ContinuousOn (fun b => valR (e b) (U i) f) {b | ⊤ ≤ e b ⁻¹ᵁ U i} := by
  refine ⟨fun H i => ⟨(continuous_iff.1 H _).1, fun f _ => (continuous_iff.1 H _).2 f⟩, fun H => ?_⟩
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨i, hi⟩ := exists_le_preimage_of_iSup_eq_top (e b) hcov
  have h := (H i).1.mem_nhds hi
  exact (tendsto_iff_of_generators (hU i) hi (hs i)).2 ⟨h, fun f hf => ((H i).2 f hf).continuousAt h⟩
end GlobalTheory.Points
