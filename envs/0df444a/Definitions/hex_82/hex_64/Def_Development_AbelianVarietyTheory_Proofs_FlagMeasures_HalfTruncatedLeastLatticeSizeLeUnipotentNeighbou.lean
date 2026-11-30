-- Prove2me | Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:05.782495+00:00
-- url     : https://prove2.me/theorems/8264efee-2e0c-505f-97a1-2cd1d5b0a1f1
-- title:
--   Half Truncated Least Lattice Size Le Unipotent Neighbou
-- statement:
--   Definitions and structural lemmas for Half Truncated Least Lattice Size Le Unipotent Neighbou, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HalfTruncatedLeastLatticeSizeLeUnipotentNeighbou.lean

import Mathlib
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep Formalism.HN
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.OmegaLeast
end GlobalTheory.OmegaLeast


