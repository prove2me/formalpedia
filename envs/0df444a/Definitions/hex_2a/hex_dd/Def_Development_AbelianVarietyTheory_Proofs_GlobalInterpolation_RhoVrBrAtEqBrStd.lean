-- Prove2me | Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RhoVrBrAtEqBrStd
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RhoVrBrAtEqBrStd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:47.706862+00:00
-- url     : https://prove2.me/theorems/2add6e17-0268-5c5e-acfe-c4d69d7bdf08
-- title:
--   Rho Vr Br At Eq Br Std
-- statement:
--   Definitions and structural lemmas for Rho Vr Br At Eq Br Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RhoVrBrAtEqBrStd.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BranchBlock
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
end GlobalTheory.BranchBlock


