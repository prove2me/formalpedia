-- Prove2me | Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:16:44.968293+00:00
-- url     : https://prove2.me/theorems/4b6746b3-24f7-5708-9637-31b2b65a6828
-- title:
--   Mem Id SOf Res SEq Zero
-- statement:
--   Definitions and structural lemmas for Mem Id SOf Res SEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSOfResSEqZero.lean

import Mathlib
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
namespace GlobalTheory.SplitResidue
open Formalism.L2.DIV HeightOneSpectrum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.SplitResidue


