-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SqG.delta_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:21:03.289352+00:00
-- url     : https://prove2.me/submissions/3e4e8e4f-44dd-4bf6-8c97-341e10031793

import Definitions.hex_95.hex_1d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLTop
import Definitions.hex_2b.hex_b7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseLinkOfNonzeroDelta
import Definitions.hex_7d.hex_4a.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ProvisionExtensionLink
import Definitions.hex_fb.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairGen
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Theorems.hex_79.hex_02.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_delta_nonzero_link


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SqG
open Formalism.L2.PairingIndexBounds.Eq.SqG
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SqG
theorem _root_.solution {D : Formalism.L2.Ker.Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
    (hcc : Formalism.L2.Ker.Cd.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.L2.Ker.Cd.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : δ ≠ 0 := Formalism.L2.Ker.Cd.IntegralLatticeDensity.delta_nonzero_link D cc hcc δ hδ
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SqG
