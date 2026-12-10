-- Prove2me | Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
-- name    : Formalism_LocalToGlobal_Columns_TiedXpW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:45:39.029273+00:00
-- url     : https://prove2.me/theorems/7d41fbdd-d2f9-5c07-9ab4-6446ef6a6496
-- title:
--   Tied Xp W
-- statement:
--   Definitions and structural lemmas for Tied Xp W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpW.lean

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
end Rec
end Formalism.L2.Col


