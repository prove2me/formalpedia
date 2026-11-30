-- Prove2me | Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
-- name    : QuantumOnePCA369_PauliPCA_Alg4Run
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:41:31.719262+00:00
-- url     : https://prove2.me/theorems/e281e8dc-c414-560b-98a6-6a6aef5ccb8e
-- title:
--   Run quantities of Algorithm 4
-- statement:
--   Named intermediate quantities of one run of Algorithm 4 (subspace pruning), for a run with internal randomness $r$ and measurement outcomes $y$.
--
--   1. $\mathrm{St}_j$: the state after stage $j$. It consists of a width $w_j$ and, for each prefix $s\in\{0,1\}^{n-j}$, the $2^j\times w_j$ matrix $U_s$.
--   2. $\tilde U_s=|0\rangle\langle0|\otimes U_{s0}+|1\rangle\langle1|\otimes U_{s1}$: the merged matrix formed at stage $j+1$, that is, at layer $\ell=n-(j+1)$ (lines 6 and 13).
--   3. $\hat\rho_s$: the Algorithm-3 estimate computed at that stage (lines 10 and 14), with mass threshold $p/2^\ell$.
--   4. $\xi_s=\hat\rho_s-\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s$: the estimation error.
--   5. The normalized squared error of the stage:
--   $$\tau_j=\sum_{s:\ \operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)\ge p/2^\ell}\frac{\|\xi_s\|_\infty^2}{\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)} .$$
--   6. Algorithm 4 with explicit parameters $k$, $M$, $p$ and layer confidence $\delta_L$, packaged as a non-adaptive Pauli protocol.
--
--   These are the quantities on which the proof of Lemma 4.3 conditions, layer by layer: $\tau_j$ is the quantity bounded by Lemma 3.7.
--
--   **Formalization Note** Every object is defined as the corresponding intermediate value of the published `alg4Stages` / `alg4Final` computation, so the definitions agree with them by unfolding.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 4 (p. 15) and proof of Lemma 4.3 (pp. 15–17)

import Mathlib
import Definitions.hex_91.hex_3b.Def_MITMSynthesis_Timed
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
namespace QuantumOnePCA369.PauliPCA
open MITMSynthesis
noncomputable def alg4St (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (j : ℕ) : Σ w : ℕ, Bits (n - j) → Matrix (Bits j) (Fin w) ℂ :=
  (alg4Stages ch n k M p δL rnd out j).val
noncomputable def alg4Ut (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (j : ℕ) (s : Bits (n - (j + 1))) :
    Matrix (Bits (j + 1)) (Fin (2 * (alg4St ch n k M p δL rnd out j).1)) ℂ :=
  mergeU ((alg4St ch n k M p δL rnd out j).2 (childBits (n - j) s 0))
    ((alg4St ch n k M p δL rnd out j).2 (childBits (n - j) s 1))
noncomputable def alg4Est (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (j : ℕ) (hj : j < n) (s : Bits (n - (j + 1))) :
    Matrix (Fin (2 * (alg4St ch n k M p δL rnd out j).1))
      (Fin (2 * (alg4St ch n k M p δL rnd out j).1)) ℂ :=
  (alg3Decode ch n (n - (j + 1)) (j + 1) (2 * (alg4St ch n k M p δL rnd out j).1) k M
    (p / 2 ^ (n - (j + 1))) δL (alg4Rounds n k M p j) (alg4Ut ch n k M p δL rnd out j)
    (rnd ⟨j, hj⟩) (fun r x jj => out ⟨⟨j, hj⟩, (r, x, jj)⟩)).val s
noncomputable def alg4Err (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (j : ℕ) (hj : j < n)
    (s : Bits (n - (j + 1))) :
    Matrix (Fin (2 * (alg4St ch n k M p δL rnd out j).1))
      (Fin (2 * (alg4St ch n k M p δL rnd out j).1)) ℂ :=
  alg4Est ch n k M p δL rnd out j hj s -
    (alg4Ut ch n k M p δL rnd out j s).conjTranspose * prefixBlock (n - (j + 1)) (j + 1) ρ s *
      alg4Ut ch n k M p δL rnd out j s
noncomputable def alg4Tau (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (j : ℕ) (hj : j < n) : ℝ :=
  ∑ s ∈ Finset.univ.filter
      (fun s : Bits (n - (j + 1)) => p / 2 ^ (n - (j + 1)) ≤ prefixMass (n - (j + 1)) (j + 1) ρ s),
    opNorm (alg4Err ch n k M p δL rnd out ρ j hj s) ^ 2 / prefixMass (n - (j + 1)) (j + 1) ρ s
noncomputable def alg4Proto (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) :
    PauliProtocol n (VecDesc n) where
  Rand := Alg4Rand n k M p
  randDecEq := Classical.decEq _
  Copy := Alg4Copy n k M p
  setting := fun rnd c =>
    alg3Setting n (n - (c.1.val + 1)) (c.1.val + 1) c.2.2.1
      ((rnd c.1 c.2.1).1.1.mulVec c.2.2.1 + (rnd c.1 c.2.1).2)
  decode := fun rnd out => alg4Final ch n k M p δL rnd out
end QuantumOnePCA369.PauliPCA


