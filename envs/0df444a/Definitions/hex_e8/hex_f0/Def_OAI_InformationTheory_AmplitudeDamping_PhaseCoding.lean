-- Prove2me | Definitions.hex_e8.hex_f0.Def_OAI_InformationTheory_AmplitudeDamping_PhaseCoding
-- name    : OAI_InformationTheory_AmplitudeDamping_PhaseCoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T21:58:14.850256+00:00
-- url     : https://prove2.me/theorems/e8f0809d-b18a-4724-b60b-10515f384d4c
-- title:
--   Phase-flip unitaries and the eigenvalue weights of the averaged phase output
-- statement:
--   Let $\gamma,\nu,p\in\mathbb{R}$; in applications $\gamma,\nu\in[0,1]$ are the damping and environment parameters of the generalized amplitude-damping channel and $p\in[0,1]$ is the excitation probability of the input signals. The file defines:
--
--   1. **Sign unitary.** For a bit $s\in\{0,1\}$, the diagonal $2\times2$ unitary
--   $$Z^{s}=\begin{pmatrix}1&0\\0&(-1)^{s}\end{pmatrix},$$
--   that is, the identity for $s=0$ and the Pauli phase flip $Z=\operatorname{diag}(1,-1)$ for $s=1$.
--
--   2. **Mean phase weights.** The two-point weight vector
--   $$\mu_{\gamma,\nu,p}(0)=1-\eta,\qquad\mu_{\gamma,\nu,p}(1)=\eta,\qquad\eta=(1-\gamma)p+\gamma\nu .$$
--
--   The phase signals are the pure qubit states with amplitudes $(\sqrt{1-p},\pm\sqrt p)$ in the basis $|0\rangle,|1\rangle$. They are exchanged by $Z$, so the corresponding channel outputs are conjugate to each other by $Z^{s}$ and share a single spectrum. Averaging the two signals with equal weights and applying the single-qubit channel yields the diagonal state $\operatorname{diag}(1-\eta,\eta)$, whose eigenvalue distribution is $\mu_{\gamma,\nu,p}$; its entropy is the binary entropy $h(\eta)=-\eta\log\eta-(1-\eta)\log(1-\eta)$, the first term of the single-letter objective of the capacity formula. These objects let the phase-coding scheme be analysed with typical subspaces of product states.
--
--   **Formalization Note** `signUnitary s : Matrix.unitaryGroup (Fin 2) ℂ` is `diagonal (fun b ↦ if b = 0 ∨ s = 0 then 1 else -1)`, with unitarity checked by cases. `meanPhaseWeights γ ν p : Fin 2 → ℝ` carries no hypotheses on its parameters.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/AmplitudeDamping/PhaseCoding.lean

-- Generated from openai/math@1581d4c lean/OAI/InformationTheory/AmplitudeDamping/PhaseCoding.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the AmplitudeDamping mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_7d.hex_9d.Def_AmplitudeDamping
import Definitions.hex_fe.hex_47.Def_OAI_InformationTheory_AmplitudeDamping_Channel
import Definitions.hex_44.hex_ac.Def_OAI_InformationTheory_AmplitudeDamping_MatrixDifferentiation
import Definitions.hex_79.hex_e5.Def_OAI_InformationTheory_AmplitudeDamping_LogDetConvexity
import Definitions.hex_b1.hex_e6.Def_OAI_InformationTheory_AmplitudeDamping_LogDetEntropy
import Definitions.hex_f4.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_Pinching
import Definitions.hex_93.hex_23.Def_OAI_InformationTheory_AmplitudeDamping_GramMatrices
import Definitions.hex_11.hex_29.Def_OAI_InformationTheory_AmplitudeDamping_ScalarDeficit
import Definitions.hex_aa.hex_e3.Def_OAI_InformationTheory_AmplitudeDamping_ThermalEntropy
import Definitions.hex_a3.hex_f3.Def_OAI_InformationTheory_AmplitudeDamping_OutputConvexity
import Definitions.hex_20.hex_74.Def_OAI_InformationTheory_AmplitudeDamping_TensorEntropy
import Definitions.hex_17.hex_cb.Def_OAI_InformationTheory_AmplitudeDamping_PureRecursion
import Definitions.hex_42.hex_17.Def_OAI_InformationTheory_AmplitudeDamping_StateEntropy
import Definitions.hex_0b.hex_ca.Def_OAI_InformationTheory_AmplitudeDamping_EntropyContinuity
import Definitions.hex_ec.hex_61.Def_OAI_InformationTheory_AmplitudeDamping_BlockFactors
import Definitions.hex_45.hex_7e.Def_OAI_InformationTheory_AmplitudeDamping_Naimark
import Definitions.hex_89.hex_c4.Def_OAI_InformationTheory_AmplitudeDamping_HolevoInformation
import Definitions.hex_28.hex_41.Def_OAI_InformationTheory_AmplitudeDamping_OutputEntropy
import Definitions.hex_fe.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_EnsembleBounds
import Definitions.hex_08.hex_7d.Def_OAI_InformationTheory_AmplitudeDamping_PhaseStates
import Definitions.hex_2b.hex_53.Def_OAI_InformationTheory_AmplitudeDamping_PhaseProducts
import Definitions.hex_9b.hex_19.Def_OAI_InformationTheory_AmplitudeDamping_CapacityConverse
import Definitions.hex_41.hex_4b.Def_OAI_InformationTheory_AmplitudeDamping_SequentialMatrices
import Definitions.hex_6d.hex_53.Def_OAI_InformationTheory_AmplitudeDamping_TypicalSets
import Definitions.hex_81.hex_81.Def_OAI_InformationTheory_AmplitudeDamping_TypicalProjectors
import Definitions.hex_72.hex_e6.Def_OAI_InformationTheory_AmplitudeDamping_SequentialDecoder

namespace OAI

noncomputable section

universe u_1

section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace GAD

def signUnitary (s : Fin 2) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal (fun b ↦ if b=0 ∨ s=0 then 1 else -1), by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> fin_cases s <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]⟩

def meanPhaseWeights (γ ν p : ℝ) (b : Fin 2) : ℝ :=
  if b=0 then 1-((1-γ)*p+γ*ν) else (1-γ)*p+γ*ν

end GAD

end

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace GAD

end GAD

end

end OAI


