-- Prove2me | Definitions.hex_fe.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_EnsembleBounds
-- name    : OAI_InformationTheory_AmplitudeDamping_EnsembleBounds
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T21:18:41.279641+00:00
-- url     : https://prove2.me/theorems/fe3073fb-e8c1-4d10-a824-af91448d0632
-- title:
--   One-bit marginals of a function on bit strings
-- statement:
--   Let $n\ge0$ and let $q:\{0,1\}^n\to\mathbb{R}$ be a real function on bit strings $i=(i_0,\dots,i_{n-1})$. For a site $j\in\{0,\dots,n-1\}$ the file defines
--   $$\pi_j(q)=\sum_{i\in\{0,1\}^n:\ i_j=1}q(i).$$
--   When $q$ is a probability distribution, $\pi_j(q)$ is the probability that the $j$-th bit equals $1$, i.e. the parameter of the $j$-th one-bit marginal of $q$; no positivity or normalization is assumed in the definition.
--
--   The marginals express subadditivity of entropy: for a probability distribution $q$ on $\{0,1\}^n$, $\sum_i\eta(q(i))\le\sum_jh(\pi_j(q))$, where $\eta(x)=-x\log x$ and $h$ is the binary entropy. Applied to diagonals of density matrices this gives $S(P)\le\sum_jh(\pi_j(P))$ for $n$-qubit density matrices, with $\pi_j(P)$ the $|1\rangle$-population of qubit $j$, and hence the output-entropy upper bound $S(\mathcal N_n(P))\le\sum_jh\bigl((1-\gamma)\pi_j(P)+\gamma\nu\bigr)$ for the generalized amplitude-damping channel with $\gamma,\nu\in[0,1]$. Together with the matching lower bound this bounds the Holevo quantity of every $n$-qubit ensemble by $n$ times the maximum of the single-qubit objective $h((1-\gamma)p+\gamma\nu)-g(v(\gamma,\nu,p))$ over $p\in[0,1]$, where $g(u)=h\bigl(\tfrac{1+\sqrt{1-4u}}{2}\bigr)$ and $v(\gamma,\nu,p)=\gamma\nu(1-\nu)+\gamma(1-\gamma)(p-\nu)^2$.
--
--   **Formalization Note** The name is `distPopulation q j` for `q : Basis n → ℝ`, where `Basis n = Fin n → Fin 2`. The Holevo bound mentioned is measured in nats.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/AmplitudeDamping/EnsembleBounds.lean

-- Generated from openai/math@1581d4c lean/OAI/InformationTheory/AmplitudeDamping/EnsembleBounds.lean by skeleton subtraction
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

namespace OAI

noncomputable section

section
open scoped BigOperators
namespace GAD

def distPopulation {n : ℕ} (q : Basis n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, if i j=1 then q i else 0

end GAD

end

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace GAD

end GAD

end

end OAI


