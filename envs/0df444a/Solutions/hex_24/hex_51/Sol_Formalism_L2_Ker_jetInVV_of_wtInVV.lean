-- Prove2me | solution 1 for Formalism.L2.Ker.jetInVV_of_wtInVV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:06:10.28832+00:00
-- url     : https://prove2.me/submissions/43523107-eb13-4f5e-8f25-db1bb40769a5

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Theorems.hex_5d.hex_15.Thm_Formalism_L2_Ker_vv_in_weight
import Theorems.hex_c6.hex_3d.Thm_Formalism_L2_Ker_jet_in_vv_reduction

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
namespace Formalism.L2.Ker
theorem _root_.solution (h2 : WtInVV) (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] (a b : ℕ) (hab : a ≤ b)
    (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (n : ι → ℕ)
    (hw : ∀ τ r, (lam' τ).natW r = extNu b (fun τ r => (lam τ).natW r + n τ) τ r) : JetInVV K lam lam' n :=
  jet_in_vv_reduction vv_in_weight h2 K ι a b hab lam lam' n hw
end Formalism.L2.Ker
