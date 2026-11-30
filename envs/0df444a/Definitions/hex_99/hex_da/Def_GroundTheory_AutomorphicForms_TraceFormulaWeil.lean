-- Prove2me | Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- name    : GroundTheory_AutomorphicForms_TraceFormulaWeil
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:00.663823+00:00
-- url     : https://prove2.me/theorems/99dac039-abc6-53c7-a43b-0e59dded7a64
-- title:
--   Trace Formula Weil
-- statement:
--   Definitions and structural lemmas for Trace Formula Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace RightCosetSpace
section Unimodular
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
end Unimodular
section Weil
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
def weilMeasure (μ : Measure G) (γ : Γ) (ν : Measure (Subgroup.centralizer {(γ : G)})) :
    Measure (RightCosetSpace (Subgroup.centralizer {(γ : G)})) :=
  (quotientMeasure (centralizerLattice Γ (γ : G)) ν univ)⁻¹ •
    Measure.map (mapOfLe (centralizerIn_le_centralizer Γ γ))
      (quotientMeasure (centralizerIn Γ γ) μ)
end Weil
end RightCosetSpace
end
end GroundTheory.Automorphic


