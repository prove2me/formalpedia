-- Prove2me | Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T18:56:21.302146+00:00
-- url     : https://prove2.me/theorems/aa505d98-db10-4d42-8957-f3a12baa43cc
-- title:
--   Irreducible Capelli Modules
-- statement:
--   Definitions and structural lemmas for Irreducible Capelli Modules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IrreducibleCapelliModules.lean

import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Definitions.hex_32.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BranchingSystems
import Definitions.hex_c9.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ClosureOperators
import Definitions.hex_16.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightMonotonicity
import Definitions.hex_34.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictBoxOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P


