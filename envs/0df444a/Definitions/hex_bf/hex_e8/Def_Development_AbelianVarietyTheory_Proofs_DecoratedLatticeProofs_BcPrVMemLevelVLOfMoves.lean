-- Prove2me | Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:27:50.914244+00:00
-- url     : https://prove2.me/theorems/bfe87135-b0bc-53a9-8bc9-b1c60137f2f9
-- title:
--   Bc Pr VMem Level VLOf Moves
-- statement:
--   Definitions and structural lemmas for Bc Pr VMem Level VLOf Moves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BcPrVMemLevelVLOfMoves.lean

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSuppVecLocEq
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FamTrace
end GlobalTheory.FamTrace
end


