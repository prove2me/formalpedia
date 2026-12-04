-- Prove2me | Definitions.hex_b0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOne
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:57.097756+00:00
-- url     : https://prove2.me/theorems/b003bd98-6502-56c0-82ab-667b801f7103
-- title:
--   Hermitian Lattice Level Local Dual Quotient Length One
-- statement:
--   Definitions and structural lemmas for Hermitian Lattice Level Local Dual Quotient Length One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticeLevelLocalDualQuotientLengthOne.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_74.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceDualQuotientComponentsIffStatement
import Definitions.hex_17.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimeSqLeLocalHermitianDualIndexStatement
import Definitions.hex_6d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHermitianDualQuotientCyclicSplitPlaceStatement
import Definitions.hex_84.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalRelIndexDvdHermitianDualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
end GlobalTheory.St.G


