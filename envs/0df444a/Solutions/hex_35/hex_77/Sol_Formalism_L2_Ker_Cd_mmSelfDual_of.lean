-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.mmSelfDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:07:08.985297+00:00
-- url     : https://prove2.me/submissions/daed190b-b7c2-42d4-9cc5-af1f6c063945

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_aa.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerPerPair
import Definitions.hex_d6.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KernelLatticeT0Exists
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerFourSq
import Definitions.hex_39.hex_87.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerExtC
import Definitions.hex_e1.hex_63.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSelfDual
import Definitions.hex_b5.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSplit
import Definitions.hex_57.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetOrd
import Definitions.hex_41.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetFin
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerTens
import Definitions.hex_fc.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerLocIso
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_ac.hex_f6.Thm_kernel_self_dual_of_different


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open NumberField Formalism.BasicNotions Classical IntermediateField
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {D : Car}
namespace Formalism.L2.Ker.Cd
theorem _root_.solution (hj : ConjOnK D) (hb : ConjIdeal D) : MMSelfDual D :=
  kernel_self_dual_of_different D.host.K D.host.E D.host.conj D.host.𝔟 (D.host.conj • D.host.𝔟) hj hb D.host.𝔟_spec.1
end Formalism.L2.Ker.Cd
