-- Prove2me | Definitions.hex_03.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedLevelEqParahoricWithTupleCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedLevelEqParahoricWithTupleCharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:14:45.509584+00:00
-- url     : https://prove2.me/theorems/03ecddb0-6c06-5781-ae27-95d5e98ab10a
-- title:
--   Ramified Level Eq Parahoric With Tuple Character
-- statement:
--   Definitions and structural lemmas for Ramified Level Eq Parahoric With Tuple Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedLevelEqParahoricWithTupleCharacter.lean

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponentStatement
import Definitions.hex_32.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionCompletionBlockTriLowerBlockDetStatement
import Definitions.hex_46.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifieStatement
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeAndTwistPlacesOverOtherThanSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MtPara
end GlobalTheory.MtPara


