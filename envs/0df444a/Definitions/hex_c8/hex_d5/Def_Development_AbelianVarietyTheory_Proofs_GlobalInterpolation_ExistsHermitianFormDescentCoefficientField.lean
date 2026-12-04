-- Prove2me | Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianFormDescentCoefficientField
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianFormDescentCoefficientField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:58.996197+00:00
-- url     : https://prove2.me/theorems/c8d5165b-bd51-52d2-b286-739234e4330f
-- title:
--   Exists Hermitian Form Descent Coefficient Field
-- statement:
--   Definitions and structural lemmas for Exists Hermitian Form Descent Coefficient Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsHermitianFormDescentCoefficientField.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
noncomputable section
namespace GlobalTheory.Glob.FormDescent
end GlobalTheory.Glob.FormDescent


