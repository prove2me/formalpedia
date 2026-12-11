-- Prove2me | Definitions.hex_70.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T22:14:02.051998+00:00
-- url     : https://prove2.me/theorems/704c3f86-c26e-58e6-8a4f-1c032c02186e
-- title:
--   Exists Step Level Conj Base Lattice Unitary
-- statement:
--   Definitions and structural lemmas for Exists Step Level Conj Base Lattice Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStepLevelConjBaseLatticeUnitary.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.ChEx
end GlobalTheory.Mem.Col2.ChEx


