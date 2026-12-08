-- Prove2me | Definitions.hex_51.hex_52.Def_Formalism_LocalToGlobal_Columns_TiedGlExt
-- name    : Formalism_LocalToGlobal_Columns_TiedGlExt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T05:44:49.798998+00:00
-- url     : https://prove2.me/theorems/51524638-1c6c-5813-80f9-2133a722b6be
-- title:
--   Tied Gl Ext
-- statement:
--   Definitions and structural lemmas for Tied Gl Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlExt.lean

import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.UG Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (S : GSplit (Pr := d.Pr) d.sp.cm) (hCh : d.Ch.Ok)
  (hl : d.lev = colLevS d.Ch) (hlP : d.levP = (rowTyG d.Ch (rPsharp d.Ch)).inv)
end Formalism.L2.Col


