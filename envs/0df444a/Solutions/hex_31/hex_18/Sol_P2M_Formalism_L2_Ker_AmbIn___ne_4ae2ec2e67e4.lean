-- Prove2me | solution 1 for P2M_Formalism_L2_Ker_AmbIn___ne_4ae2ec2e67e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:11.821973+00:00
-- url     : https://prove2.me/submissions/2755e092-0ba9-4703-bae0-0380a57be6b2

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Definitions.hex_31.hex_b9.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_SelfDual
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Theorems.hex_af.hex_1f.Thm_Formalism_L2_Ker_Cd_twelfth_root_disc_ne_zero
import Theorems.hex_2a.hex_4b.Thm_Formalism_L2_Ker_AmbIn_ambient_isTwelfthRootDisc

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.Jets
variable (d : ColDat)
variable {d} (I : AmbIn d)
namespace Formalism.L2.Ker
namespace AmbIn
theorem _root_.solution : I.K.δ ≠ 0 := Cd.twelfth_root_disc_ne_zero (carD d) d.host.ccK d.host.ccK_ne_bot I.ambient_isTwelfthRootDisc
end AmbIn
end Formalism.L2.Ker
