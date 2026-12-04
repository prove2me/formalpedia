-- Prove2me | Definitions.hex_ea.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:23.954866+00:00
-- url     : https://prove2.me/theorems/ea372ce9-7855-59a5-8805-08c3b4505064
-- title:
--   Divisor Support Transfer Rank
-- statement:
--   Definitions and structural lemmas for Divisor Support Transfer Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorSupportTransferRank.lean

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.IndefR.Links GlobalTheory.SphPar
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DivMove
end GlobalTheory.DivMove


