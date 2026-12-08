-- Prove2me | Definitions.hex_42.hex_79.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivD
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivD
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T03:16:57.565285+00:00
-- url     : https://prove2.me/theorems/4279bd6a-98f0-52dc-bd53-a8208923d9b0
-- title:
--   Xi Equiv D
-- statement:
--   Definitions and structural lemmas for Xi Equiv D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivD.lean

import Mathlib
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section Dat
variable (d : ColDat) (S : Set ℕ) (m0 : Fin d.R.m → Formalism.L2.Host.HChar d.X.E)
end Dat
end Formalism.L2.Ker


