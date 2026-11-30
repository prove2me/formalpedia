-- Prove2me | solution 1 for QEC.Coding.BDL26PairedDecoderGibbs.channel_gibbs_density
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-11-11T15:22:01.564618+00:00
-- url     : https://prove2.me/submissions/8ae015dc-4ff1-4872-ac70-441d61209723

import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator
import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
import Definitions.hex_e0.hex_d5.Def_QEC_Semantics_Dynamics_Davies_FrequencyLocality
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderGibbs
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26PairedDecoderChannel
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_23
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_24
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_416

theorem solution (beta : ℝ) :
    (channel S n).mapDensity (gibbs S (n+2) beta) = groundDensity S n := by
  apply DensityOperator.ext_toOperator
  exact (channel_gibbs S n beta).trans (groundDensity_toOperator S n).symm
