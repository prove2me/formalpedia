-- Prove2me | solution 1 for Formalism.L2.Col.exampleFields_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:03:11.834598+00:00
-- url     : https://prove2.me/submissions/55f7da05-28d5-469c-a3f4-63b4c758e951

import Mathlib
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Theorems.hex_77.hex_f0.Thm_Formalism_L2_Col_hostFields_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : (nd2X LL hLL).f = Examples₂.R0.f := hostFields_f Examples₂.H0 ndIota LL _
end Formalism.L2.Col
