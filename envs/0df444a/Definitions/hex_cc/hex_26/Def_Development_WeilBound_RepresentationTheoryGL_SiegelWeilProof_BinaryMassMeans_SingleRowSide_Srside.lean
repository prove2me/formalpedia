-- Prove2me | Definitions.hex_cc.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_SingleRowSide_Srside
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_SingleRowSide_Srside
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:26:05.213936+00:00
-- url     : https://prove2.me/theorems/cc26a34c-3023-5e2d-848c-c691fc8a0f7a
-- title:
--   Srside
-- statement:
--   Definitions and structural lemmas for Srside, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/BinaryMassMeans/SingleRowSide/Srside.lean

import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_41.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramIntegralStatement
import Definitions.hex_a7.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensityStatement
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramIntegralStatement
import Definitions.hex_5c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal
noncomputable section
namespace PositivityTheory.Rg.Mass.LiteralAutomorphy
open PositivityTheory.Rg.Mass
end PositivityTheory.Rg.Mass.LiteralAutomorphy


