-- Prove2me | Definitions.hex_12.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_CentralEigenvalues_CenteigHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_CentralEigenvalues_CenteigHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T17:23:08.823158+00:00
-- url     : https://prove2.me/theorems/12edf1f4-2582-5d8f-b5df-53a4578e5e65
-- title:
--   Centeig Holds
-- statement:
--   Definitions and structural lemmas for Centeig Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/CentralEigenvalues/CenteigHolds.lean

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_94.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralEigenExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC PositivityTheory.S2.Clozel
namespace PositivityTheory.Rg.BcB.E.E3
namespace centeig
open Polynomial Formalism.REAL GroundTheory.BlockD.FourierDecayAlt.GaugeExists
end centeig
end PositivityTheory.Rg.BcB.E.E3
end


