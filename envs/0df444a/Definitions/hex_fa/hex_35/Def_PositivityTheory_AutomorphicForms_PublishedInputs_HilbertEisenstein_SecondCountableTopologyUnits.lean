-- Prove2me | Definitions.hex_fa.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SecondCountableTopologyUnits
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SecondCountableTopologyUnits
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:33.663949+00:00
-- url     : https://prove2.me/theorems/fa350c22-7786-4a55-8eaa-2f0bd516cd30
-- title:
--   Second Countable Topology Units
-- statement:
--   Definitions and structural lemmas for Second Countable Topology Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SecondCountableTopologyUnits.lean

import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.MultiplicativeHaarInverse
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
instance secondCountableTopology_units : SecondCountableTopology Kˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
instance sigmaCompactSpace_units : SigmaCompactSpace Kˣ := inferInstance
instance regular_multHaar : (multHaar K).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
instance isInvInvariant_multHaar : (multHaar K).IsInvInvariant :=
  Measure.IsHaarMeasure.isInvInvariant_of_regular (multHaar K)
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.MultiplicativeHaarInverse


