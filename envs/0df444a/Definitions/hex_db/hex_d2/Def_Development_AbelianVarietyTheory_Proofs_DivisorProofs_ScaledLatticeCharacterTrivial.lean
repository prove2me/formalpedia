-- Prove2me | Definitions.hex_db.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeCharacterTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeCharacterTrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:07:33.419165+00:00
-- url     : https://prove2.me/theorems/dbd239ff-5f5b-518a-b42b-63e95edba3dd
-- title:
--   Scaled Lattice Character Trivial
-- statement:
--   Definitions and structural lemmas for Scaled Lattice Character Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeCharacterTrivial.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
namespace GlobalTheory.TraceDualChar
end GlobalTheory.TraceDualChar


