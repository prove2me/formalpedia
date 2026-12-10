-- Prove2me | Definitions.hex_17.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EisMeasTop
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EisMeasTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:46:00.376321+00:00
-- url     : https://prove2.me/theorems/17f8ef05-b4cd-520b-be7e-03b55d874c30
-- title:
--   Eis Meas Top
-- statement:
--   Definitions and structural lemmas for Eis Meas Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/HermitianCellMeasures/EisMeasTop.lean

import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Definitions.hex_9a.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopX
import Definitions.hex_af.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulLeftFin
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapEqOne
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Definitions.hex_4c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermScaleMain
import Definitions.hex_f6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbEx
import Definitions.hex_7b.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Rg.Rsw.Em
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
end PositivityTheory.Rg.Rsw.Em


