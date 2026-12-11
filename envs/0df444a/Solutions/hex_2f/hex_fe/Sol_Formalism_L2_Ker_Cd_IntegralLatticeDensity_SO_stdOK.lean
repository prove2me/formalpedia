-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.stdOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:58:55.537744+00:00
-- url     : https://prove2.me/submissions/04cb6751-826c-4765-a370-47da9846b3da

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Theorems.hex_22.hex_cc.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_half
import Theorems.hex_19.hex_c1.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_betaStd
import Theorems.hex_a5.hex_e0.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_selfDual
import Theorems.hex_57.hex_1c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_betaSemi
import Theorems.hex_ea.hex_26.Thm_P2M_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_idx__d0e42f1d5467
import Theorems.hex_c9.hex_67.Thm_P2M_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_idx__8e0dff7567b0
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_bf.hex_4e.Thm_P2M_Formalism_L2_Ker_Cd_Base_stdOK_of__5e102a1ca618


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : B.StdOK :=
  B.stdOK_of' (half B) (betaStd B) (betaSemi B hcc hδ) (selfDual B hcc hδ) (idx₁ B) (idx₂ B)
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
