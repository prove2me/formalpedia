-- Prove2me | Definitions.hex_c5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyIrreducibleElementaryWeightModification
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyIrreducibleElementaryWeightModification
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:57:23.980888+00:00
-- url     : https://prove2.me/theorems/c51f6280-1277-5219-9793-f4c34b27fa63
-- title:
--   Monodromy Irreducible Elementary Weight Modification
-- statement:
--   Definitions and structural lemmas for Monodromy Irreducible Elementary Weight Modification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyIrreducibleElementaryWeightModification.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_bb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegreeStatement
import Definitions.hex_69.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueIndepOfNotReducibleOverUnramifiedStatement
import Definitions.hex_07.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon
end GlobalTheory.PMon
end


