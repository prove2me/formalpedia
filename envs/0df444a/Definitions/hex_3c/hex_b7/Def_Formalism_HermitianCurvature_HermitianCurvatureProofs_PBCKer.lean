-- Prove2me | Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:08.117205+00:00
-- url     : https://prove2.me/theorems/3cb70c56-8ad3-51d2-aba5-a2a9e2053004
-- title:
--   PBCKer
-- statement:
--   Definitions and structural lemmas for PBCKer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCKer.lean

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
end
end Formalism.FourierDecayAlt.P.PBC


