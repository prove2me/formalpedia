-- Prove2me | solution 1 for Formalism.L2.Ker.mem_of_mem_twisted_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:32:10.079904+00:00
-- url     : https://prove2.me/submissions/ad0bd503-57c1-465a-9399-ffbedc40d3f3

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_30.hex_e0.Thm_Formalism_L2_Ker_rf_B_iff
import Theorems.hex_75.hex_10.Thm_Formalism_L2_Ker_rf_A_iff
import Theorems.hex_ee.hex_69.Thm_Formalism_L2_Ker_rf_of_inv
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_2f.hex_5a.Thm_Formalism_L2_Ker_mem_of_forall_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (SS : Finset (HeightOneSpectrum (𝓞 E))) (M : Submodule (𝓞 E) W) {c D : ℕ} (hc : 0 < c) (hD : 0 < D) {x : W}
    (hA : x ∈ twist₂ M D (fun Q => -expS SS Q)) (hB : x ∈ twist₂ M c (expS SS)) : x ∈ M := by
  rw [rf_A_iff] at hA
  rw [rf_B_iff] at hB
  apply mem_of_forall_locP
  intro Q
  rcases expS_cases SS Q with h | h | h
  · exact rf_of_inv _ hc ((hB Q).1 h)
  · exact (hB Q).2.1 h
  · exact rf_of_inv _ hD ((hA Q).2.2 h)
end Formalism.L2.Ker
