-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.sqrtH_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:16:31.910259+00:00
-- url     : https://prove2.me/submissions/c40c5b39-1afb-4ee6-998c-554688801742

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_4a.hex_5e.Thm_Formalism_L2_Col_HeckeExHost_hwE_ne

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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution : sqrtH H ι LL hE ≠ 0 := by
  unfold sqrtH
  split_ifs
  · exact hwE_ne H ι LL hE
  · exact neg_ne_zero.mpr (hwE_ne H ι LL hE)
end Formalism.L2.Col.HeckeExHost
