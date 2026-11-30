-- Prove2me | solution 1 for GlobalTheory.Mem.An.ExplUsed.zeta_const_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:46:14.156965+00:00
-- url     : https://prove2.me/submissions/6fee8888-2ef0-4e9b-9c38-78edfa44f912

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_ef.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrderStatement
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetryStatement
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormula
import Theorems.hex_a5.hex_97.Thm_GlobalTheory_Mem_An_ExplUsed_log_two_pi_bounds
import Theorems.hex_d6.hex_07.Thm_GlobalTheory_Mem_An_ExplUsed_half_le_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ExplUsed
namespace GlobalTheory.Mem.An.ExplUsed
theorem _root_.solution {u : ℝ} (hu : 2 ≤ u) :
    |Real.log (2 * Real.pi) + Real.log (1 - 1 / u ^ 2) / 2| ≤ 16 * Real.log u := by
  have h1 := log_two_pi_bounds
  have h2 := half_le_log hu
  have h3 : 1 / u ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h4 : 0 < 1 / u ^ 2 := by positivity
  have h5 : Real.log (1 - 1 / u ^ 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h6 : Real.log (1 / 2) ≤ Real.log (1 - 1 / u ^ 2) := Real.log_le_log (by norm_num) (by linarith)
  have h7 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  have h8 := Real.log_two_lt_d9
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]
end GlobalTheory.Mem.An.ExplUsed
