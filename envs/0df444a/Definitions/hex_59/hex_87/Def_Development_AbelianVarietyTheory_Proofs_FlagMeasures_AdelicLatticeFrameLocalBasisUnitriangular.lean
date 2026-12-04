-- Prove2me | Definitions.hex_59.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameLocalBasisUnitriangular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameLocalBasisUnitriangular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:39:59.656024+00:00
-- url     : https://prove2.me/theorems/5987c614-6224-57ec-8e6f-33aac34e7162
-- title:
--   Adelic Lattice Frame Local Basis Unitriangular
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Frame Local Basis Unitriangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameLocalBasisUnitriangular.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrimeStatement
import Definitions.hex_58.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructureStatement
import Definitions.hex_af.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIntegersIffSplitAtTypePrimeStatement
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameComponentLocalFrameStatement
import Definitions.hex_34.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameIdempotentFactorCasesStatement
import Definitions.hex_46.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformiserProductTypePrimesStatement
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrameStatement
import Definitions.hex_33.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameSecondFactorReversedDualBasisStatement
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


