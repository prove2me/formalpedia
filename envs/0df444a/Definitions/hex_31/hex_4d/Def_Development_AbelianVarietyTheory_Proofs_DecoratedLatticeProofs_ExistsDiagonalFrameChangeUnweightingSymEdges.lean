-- Prove2me | Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDiagonalFrameChangeUnweightingSymEdges
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDiagonalFrameChangeUnweightingSymEdges
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:16:04.862259+00:00
-- url     : https://prove2.me/theorems/314dc0cb-575e-5e29-abf0-9ab00bcb99b3
-- title:
--   Exists Diagonal Frame Change Unweighting Sym Edges
-- statement:
--   Definitions and structural lemmas for Exists Diagonal Frame Change Unweighting Sym Edges, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsDiagonalFrameChangeUnweightingSymEdges.lean

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameRescaleConjReductionsDiagonal
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDiagonalConjEdgeSumAddCharFiniteField
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DiagFrameWeights
end GlobalTheory.DiagFrameWeights


