-- Prove2me | solution 2 for QEC.Coding.BDL26PairedDecoderGibbs.source_even_gibbs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T03:05:54.461391+00:00
-- url     : https://prove2.me/submissions/f45301c4-db47-4a16-be66-0ebfe85a86ae

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
import Definitions.hex_e0.hex_d5.Def_QEC_Semantics_Dynamics_Davies_FrequencyLocality
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Theorems.hex_f7.hex_fe.Thm_QEC_Coding_BDL26PairedDecoderGibbs_readout_gibbs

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
namespace QEC.Coding.BDL26PairedDecoderGibbs
theorem _root_.solution (k : Nat) (hk : 1 ≤ k) (beta : ℝ) :
    ∃ n : Nat, n+2 = 2*k ∧
      channel S n (gibbs S (n+2) beta).toOperator = (2 : ℂ)⁻¹ • groundProjector S n ∧
      readout S n (gibbs S (n+2) beta).toOperator = ThermalEncoding.PauliLikePair.maximallyMixedQubit.toOperator :=
  ⟨2*(k-1), BDL26TransposedStoppedDecoder.source_even_level k hk,
    channel_gibbs S _ beta, readout_gibbs S _ beta⟩
end QEC.Coding.BDL26PairedDecoderGibbs
