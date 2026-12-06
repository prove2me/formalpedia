-- Prove2me | Definitions.hex_0d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsLocalGLExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsLocalGLExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:27.544581+00:00
-- url     : https://prove2.me/theorems/0dc8943d-0585-50a7-9e4c-8ca3888ab011
-- title:
--   Isotropic Columns Local GLExtension
-- statement:
--   Definitions and structural lemmas for Isotropic Columns Local GLExtension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicColumnsLocalGLExtension.lean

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
namespace GlobalTheory.SplitUnipFrame
end GlobalTheory.SplitUnipFrame


