-- Prove2me | Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
-- name    : CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:14:58.612333+00:00
-- url     : https://prove2.me/theorems/423f9430-f5d1-55ed-8ef3-597db06283e7
-- title:
--   NFDom C
-- statement:
--   Definitions and structural lemmas for NFDom C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFDomC.lean

import Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end CompanionTheory.NFCpt


