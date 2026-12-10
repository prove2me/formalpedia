-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:41.228108+00:00
-- url     : https://prove2.me/submissions/30970572-52d0-4157-b214-1d587dc6b14a

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Theorems.hex_d9.hex_20.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_hst
import Theorems.hex_3c.hex_9c.Thm_P2M_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_h__54b47be293ea
import Theorems.hex_7d.hex_47.Thm_P2M_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_h___0ba7c2b340b0
import Theorems.hex_73.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_half_notMem
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_56.hex_01.Thm_Formalism_L2_Ker_Cd_Base_omega_mem
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds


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
theorem _root_.solution : B.ω₀ / 2 ∉ B.L.lattice := SC.half_notMem (hst B) B.omega_mem (hθ B) (hθ' B)
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
