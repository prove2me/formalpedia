-- Prove2me | Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8
-- name    : MeloNoisyFermion_A8
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:54.979528+00:00
-- url     : https://prove2.me/theorems/823a926e-9f93-5bcb-9e93-097223689f85
-- title:
--   The depolarized ancilla $\varrho_{a_8}(p)$ (21)–(22), the pairings $\pi_1,\pi_2,\pi_3$, the type-$i$ states $\varrho_i(\lambda)$ (24), $\varphi_i(x)$ and the set $S$ (27)
-- statement:
--   Section 4 is the case $m=4$; $c_1,\dots,c_8$ are the Jordan–Wigner Majorana operators (`mj (j-1)` is $c_j$).
--
--   * $S_1=-c_1c_2c_5c_6$, $S_2=-c_2c_3c_6c_7$, $S_3=-c_1c_2c_3c_4$, $Q=c_1c_2\cdots c_8$, and $|a_8\rangle\langle a_8|=\frac1{16}(I+S_1)(I+S_2)(I+S_3)(I+Q)$ (Eq. (22)).
--   * $\varrho_{a_8}(p)=(1-p)|a_8\rangle\langle a_8|+p\,I/16$ (Eq. (21)).
--   * The pairings $\pi_1=\{(1,2),(3,4),(5,6),(7,8)\}$, $\pi_2=\{(1,3),(2,4),(5,7),(6,8)\}$, $\pi_3=\{(1,4),(2,3),(5,8),(6,7)\}$ are the supports of $M_1,M_2,M_3$ (p. 14).
--   * $\varrho_{M_i(\lambda)}=2^{-4}\prod_{k=1}^4(I+i\lambda_kc_{a_k}c_{b_k})$ over the pairs $(a_k,b_k)$ of $\pi_i$, the Gaussian state with correlation matrix $M_i(\lambda)$; $\varrho_i(\lambda)=\frac12(\varrho_{M_i(\lambda)}+\varrho_{M_i(-\lambda)})$ (Eq. (24)).
--   * $|x\rangle_i\langle x|_i=\prod_k\frac12(I+(-1)^{x_k}ic_{a_k}c_{b_k})$ for $x\in\{0,1\}^4$ (bit $0\leftrightarrow$ eigenvalue $+1$ of $ic_{a_k}c_{b_k}$, p. 13); $\varphi_i(x)=\frac12(|x\rangle_i\langle x|_i+|\neg x\rangle_i\langle\neg x|_i)$, $\neg x$ the bitwise negation.
--   * $S=\operatorname{conv}\{\varphi_i(x):i=1,2,3,\ x\in\{0,1\}^4\}$ (Eq. (27)).
--
--   **Formalization Note.** $|a_8\rangle\langle a_8|$ is the operator of Eq. (22), not a chosen vector (it is a rank-one projector in this representation). The second $4\times4$ blocks of $M_2,M_3$ are printed with $\lambda_i,\lambda_{i+1}$ for $i=1,2$, which would leave only three parameters; they are read as $\lambda_{2i-1},\lambda_{2i}$ (four independent parameters, consistent with $M_2=(P_{12}\oplus P_{12})M_1(P_{12}\oplus P_{12})^T$ on p. 14), so $\varrho_{M_i(\lambda)}$ pairs $\lambda_k$ with the $k$-th pair of $\pi_i$. Eq. (27) sums $x$ over three-bit representatives; since $\varphi_i(x)=\varphi_i(\neg x)$, indexing by all $x\in\{0,1\}^4$ gives the same set.
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Sec. 4, Eqs. (21)–(27), pp. 12–15

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-!
# The depolarized `|a8⟩` state and the type-`i` states `ρ_i(λ)`, `φ_i(x)` and the set `S`

de Melo, Ćwikliński, Terhal, arXiv:1208.5334v3, Sec. 4 (pp. 12–15, Eqs. (21)–(27)).

Section 4 is the case `m = 4` (eight Majorana operators). The paper's `c_j` (`j = 1, …, 8`) is
`mj (j − 1)`, the Jordan–Wigner matrix `FermiCap.Gaussian.majorana 4 (j − 1)`.
-/

/-- The paper's Majorana operator `c_{j+1}` on `m = 4` modes (`j : Fin 8` is 0-based). -/
noncomputable def mj (j : Fin 8) : Op 4 :=
  majorana 4 (Fin.cast (by norm_num) j)

/-- `S1 = −c1 c2 c5 c6` (p. 12). -/
noncomputable def stabS1 : Op 4 := -(mj 0 * mj 1 * mj 4 * mj 5)

/-- `S2 = −c2 c3 c6 c7` (p. 12). -/
noncomputable def stabS2 : Op 4 := -(mj 1 * mj 2 * mj 5 * mj 6)

/-- `S3 = −c1 c2 c3 c4` (p. 12). -/
noncomputable def stabS3 : Op 4 := -(mj 0 * mj 1 * mj 2 * mj 3)

/-- `Q = c1 c2 c3 c4 c5 c6 c7 c8` (p. 12). -/
noncomputable def stabQ : Op 4 := mj 0 * mj 1 * mj 2 * mj 3 * mj 4 * mj 5 * mj 6 * mj 7

/-- `|a8⟩⟨a8| = (1/16)(I + S1)(I + S2)(I + S3)(I + Q)`, Eq. (22), p. 12. -/
noncomputable def a8proj : Op 4 :=
  (1 / 16 : ℂ) • ((1 + stabS1) * (1 + stabS2) * (1 + stabS3) * (1 + stabQ))

/-- The depolarized ancilla `ρ_a8(p) = (1 − p)|a8⟩⟨a8| + p I/16`, Eq. (21), p. 12. -/
noncomputable def rhoA8 (p : ℝ) : Op 4 :=
  ((1 - p : ℝ) : ℂ) • a8proj + ((p : ℝ) : ℂ) • ((1 / 16 : ℂ) • (1 : Op 4))

/-- The three pairings of the eight Majorana operators (0-based), pp. 14–15:
`π1 = (1,2),(3,4),(5,6),(7,8)` (`M1`), `π2 = (1,3),(2,4),(5,7),(6,8)` (`M2`),
`π3 = (1,4),(2,3),(5,8),(6,7)` (`M3`); `pairing i k` is the `k`-th pair of `π_{i+1}`. -/
def pairing : Fin 3 → Fin 4 → Fin 8 × Fin 8 :=
  ![![(0, 1), (2, 3), (4, 5), (6, 7)],
    ![(0, 2), (1, 3), (4, 6), (5, 7)],
    ![(0, 3), (1, 2), (4, 7), (5, 6)]]

/-- `ρ_{M_i(λ)}` (p. 14): the Gaussian state `2^{−4} ∏_k (I + i λ_k c_{a_k} c_{b_k})` over the pairs
`(a_k, b_k)` of the pairing `π_i`; its correlation matrix is `M_i(λ)`. -/
noncomputable def pairState (i : Fin 3) (lam : Fin 4 → ℝ) : Op 4 :=
  (1 / 16 : ℂ) • (List.ofFn fun k : Fin 4 =>
    (1 + (Complex.I * (lam k : ℂ)) • (mj (pairing i k).1 * mj (pairing i k).2))).prod

/-- The type-`i` states `ρ_i(λ) = (ρ_{M_i(λ)} + ρ_{M_i(−λ)})/2`, Eq. (24), p. 14. -/
noncomputable def rhoType (i : Fin 3) (lam : Fin 4 → ℝ) : Op 4 :=
  (1 / 2 : ℂ) • (pairState i lam + pairState i (-lam))

/-- `|x⟩_i⟨x|_i = ∏_k (I + (−1)^{x_k} i c_{a_k} c_{b_k})/2` over the pairs of `π_i`: the joint
eigenprojector with eigenvalue `(−1)^{x_k}` of `i c_{a_k} c_{b_k}` (bit `0 ↔ +1`, `1 ↔ −1`, p. 13). -/
noncomputable def xProj (i : Fin 3) (x : Fin 4 → Fin 2) : Op 4 :=
  pairState i fun k => if x k = 0 then 1 else -1

/-- The bitwise negation `¬x`. -/
def bnot (x : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  fun k => if x k = 0 then 1 else 0

/-- `φ_i(x) = (|x⟩_i⟨x|_i + |¬x⟩_i⟨¬x|_i)/2` (Lemma 3, p. 14, and p. 15). -/
noncomputable def phiType (i : Fin 3) (x : Fin 4 → Fin 2) : Op 4 :=
  (1 / 2 : ℂ) • (xProj i x + xProj i (bnot x))

/-- The set `S = conv{φ_i(x) : i = 1, 2, 3, x ∈ {0,1}^4}`, Eq. (27), p. 15. -/
def setS : Set (Op 4) :=
  convexHull ℝ (Set.range fun ix : Fin 3 × (Fin 4 → Fin 2) => phiType ix.1 ix.2)

end MeloNoisyFermion


