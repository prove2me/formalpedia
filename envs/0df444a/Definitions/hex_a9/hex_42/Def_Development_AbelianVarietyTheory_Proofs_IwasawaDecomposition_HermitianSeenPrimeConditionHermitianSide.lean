-- Prove2me | Definitions.hex_a9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSeenPrimeConditionHermitianSide
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSeenPrimeConditionHermitianSide
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:44:56.844051+00:00
-- url     : https://prove2.me/theorems/a9429200-c7da-5794-ae42-4c94e4913967
-- title:
--   Hermitian Seen Prime Condition Hermitian Side
-- statement:
--   Definitions and structural lemmas for Hermitian Seen Prime Condition Hermitian Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianSeenPrimeConditionHermitianSide.lean

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.HAt
variable {D : D7} {u : D.what₂.Word}
end GlobalTheory.Mem.Col2.HAt
end


