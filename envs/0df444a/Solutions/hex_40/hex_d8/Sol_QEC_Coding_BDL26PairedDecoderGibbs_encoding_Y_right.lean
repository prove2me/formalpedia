-- Prove2me | solution 1 for QEC.Coding.BDL26PairedDecoderGibbs.encoding_Y_right
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-11-11T11:22:28.519104+00:00
-- url     : https://prove2.me/submissions/cf8527a3-43a1-4aeb-81ce-f7478f2a59e8

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
import Definitions.hex_e0.hex_d5.Def_QEC_Semantics_Dynamics_Davies_FrequencyLocality
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Theorems.hex_4f.hex_2a.Thm_QEC_Coding_BDL26PairedDecoderGibbs_encoding_gibbs_mul
import Theorems.hex_79.hex_90.Thm_QEC_Semantics_ThermalEncoding_PauliLikePair_conj_tensorPauliX
import Theorems.hex_f2.hex_30.Thm_QEC_Semantics_ThermalEncoding_PauliLikePair_conj_tensorPauliZ
import Theorems.hex_c3.hex_91.Thm_QEC_Coding_BDL26PairedDecoderChannel_pairEmbedding_mul
import Theorems.hex_f8.hex_1d.Thm_QEC_Coding_BDL26PairedDecoderChannel_qubitY_eq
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

private theorem embedding_X :
    pairEmbedding (dressedPauliPair S n) Qubit.pauliX = dressedX S n := by
  have h := ThermalEncoding.PauliLikePair.conj_tensorPauliX (P := dressedPauliPair S n)
  -- h : conjOperator tensorPauliX = (dressedPauliPair S n).x
  have h1 : pairEmbedding (dressedPauliPair S n) Qubit.pauliX =
      (dressedPauliPair S n).factorization.conjOperator
        (ThermalEncoding.PauliLikePair.tensorPauliX (dressedPauliPair S n)) := rfl
  have h2 : (dressedPauliPair S n).x = dressedX S n := rfl
  exact h1.trans (h.trans h2)

private theorem embedding_Z :
    pairEmbedding (dressedPauliPair S n) Qubit.pauliZ = dressedZ S n := by
  have h := ThermalEncoding.PauliLikePair.conj_tensorPauliZ (P := dressedPauliPair S n)
  have h1 : pairEmbedding (dressedPauliPair S n) Qubit.pauliZ =
      (dressedPauliPair S n).factorization.conjOperator
        (ThermalEncoding.PauliLikePair.tensorPauliZ (dressedPauliPair S n)) := rfl
  have h2 : (dressedPauliPair S n).z = dressedZ S n := rfl
  exact h1.trans (h.trans h2)

private theorem embedding_Y :
    pairEmbedding (dressedPauliPair S n) Qubit.pauliY = dressedY S n := by
  rw [qubitY_eq, map_smul, pairEmbedding_mul, embedding_X, embedding_Z]
  rfl

theorem solution (beta : ℝ) :
    encoding S n beta Qubit.pauliY = (2 : ℂ) •
      ((gibbs S (n+2) beta).toOperator * dressedY S n) := by
  rw [encoding_gibbs_mul, embedding_Y]
