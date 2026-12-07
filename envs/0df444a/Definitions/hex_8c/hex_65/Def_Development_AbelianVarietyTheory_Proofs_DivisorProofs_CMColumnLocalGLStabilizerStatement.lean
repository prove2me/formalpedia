-- Prove2me | Definitions.hex_8c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CMColumnLocalGLStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CMColumnLocalGLStabilizerStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:35:14.561034+00:00
-- url     : https://prove2.me/theorems/8c6519b3-2224-5d62-9bca-e04d895f7f25
-- title:
--   CMColumn Local GLStabilizer Statement
-- statement:
--   Definitions and structural lemmas for CMColumn Local GLStabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CMColumnLocalGLStabilizerStatement.lean

import Mathlib
import Definitions.hex_5d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CMColumnLocalGLStabilizer
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix


