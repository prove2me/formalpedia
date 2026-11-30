-- Prove2me | Definitions.hex_a4.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__AutomorphicFormsFiniteUnitaryIff_abc7d3351fe22086
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__AutomorphicFormsFiniteUnitaryIff_abc7d3351fe22086
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:44.143091+00:00
-- url     : https://prove2.me/theorems/a4098873-4d1f-585d-a5a6-fbb69d44afc2
-- title:
--   Automorphic Forms Finite Unitary Iff
-- statement:
--   Definitions and structural lemmas for Automorphic Forms Finite Unitary Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/AutomorphicFormsFiniteUnitaryIff.lean

import Mathlib
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL GlobalTheory.Count GlobalTheory.Dec
noncomputable section
namespace GlobalTheory.Published
def AutomorphicFormsFiniteUnitary : Prop := GlobalTheory.Dec.AutFinite
namespace AutFinU
end AutFinU
end GlobalTheory.Published
end


