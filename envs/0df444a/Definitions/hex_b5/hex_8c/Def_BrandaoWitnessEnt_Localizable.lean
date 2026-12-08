-- Prove2me | Definitions.hex_b5.hex_8c.Def_BrandaoWitnessEnt_Localizable
-- name    : BrandaoWitnessEnt_Localizable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:58.13985+00:00
-- url     : https://prove2.me/theorems/b58cd395-48b8-5c0f-a51e-a7b39206d17d
-- title:
--   The localizable entanglement $E^{ij}_{n:m}$ and $E^{ij,PPT}_{n:m}$ (Eq. (24)) and the partial trace $\mathrm{Tr}_{/ij}$
-- statement:
--   For a $k$-party operator $\rho$ and two parties $i\ne j$, $\operatorname{Tr}_{/ij}$ traces out every party except $i$ and $j$. After a separable instrument (product Kraus operators $A_{lj}=\bigotimes_qA^q_{lj}$ with $\sum A^\dagger A\preceq I$, any output dimensions $d'$) ends with outcome $l$ (probability $p_l$, conditional state $\rho'_l$), the parties $i,j$ hold $\rho^{ij}_l=\operatorname{Tr}_{/ij}\rho'_l$. The **localizable entanglement** (Eq. (24)) is
--   $$E^{ij}_{n:m}(\rho)=\sup\sum_lp_l\,E_{n:m}(\rho^{ij}_l),$$
--   the supremum over separable instruments, with $E_{n:m}$ the bipartite quantity of the split $i:j$ on $\mathbb C^{d'_i}\otimes\mathbb C^{d'_j}$. $E^{ij,PPT}_{n:m}$ is the same with $E^{PPT}_{n:m}$.
--
--   **Formalization Note** The paper's maximum is over LOCC protocols. Separable instruments contain them, so this supremum is at least the paper's (declared in Proposition 3). For a density operator the set of values is nonempty (the identity instrument) and bounded above by $n$, because $E_{n:m}\le n$ on states and $\sum_lp_l\le1$. So `sSup` is the supremum and takes no junk value.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, p. 5, Eq. (24) and the proof of Proposition 3, Eq. (26)

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# The localizable entanglement `E^{ij}_{n:m}`

Brandão, arXiv:quant-ph/0503152v10, p. 5, Eq. (24) and the proof of Proposition 3 (Eq. (26)).

After a protocol on the `k` parties ends with outcome `l` (probability `p_l`, conditional state
`ρ'_l`), the parties `i` and `j` hold the reduced state `ρ^{ij}_l = Tr_{/ij} ρ'_l`. The
localizable entanglement is the best average `Σ_l p_l E(ρ^{ij}_l)` over protocols (Eq. (24)),
here with `E = E_{n:m}` (or `E^{PPT}_{n:m}`) of the bipartite split `i : j`. The protocols are
separable instruments (product Kraus operators, any output dimensions `d'`), which contain every
LOCC protocol.
-/

/-- The partial trace `Tr_{/ij}` over every party except `i` and `j`:
`⟨α,β|Tr_{/ij} X|α',β'⟩ = Σ_{x : x_i = α, x_j = β} ⟨x|X|x[i ↦ α', j ↦ β']⟩`. -/
def ptrIJ {k : ℕ} {d : Fin k → ℕ} (i j : Fin k) (X : Op d) :
    Matrix (Fin (d i) × Fin (d j)) (Fin (d i) × Fin (d j)) ℂ :=
  fun p q => ∑ x ∈ Finset.univ.filter (fun x : Config d => x i = p.1 ∧ x j = p.2),
    X x (Function.update (Function.update x i q.1) j q.2)

/-- Eq. (24) with `E = E_{n:m}`: the localizable entanglement between parties `i` and `j`,
the supremum over separable instruments of `Σ_l p_l E_{n:m}(Tr_{/ij} ρ'_l)`. -/
noncomputable def localizableEnt {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (n m : ℝ) (ρ : Op d) :
    ℝ :=
  sSup {x : ℝ | ∃ (d' : Fin k → ℕ) (N K : ℕ)
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ),
    IsSepInstrument A ∧
      x = ∑ l, outcomeProb A ρ l * bipEnm n m (ptrIJ i j (condState A ρ l))}

/-- Eq. (24) with `E = E^{PPT}_{n:m}` of the split `i : j`. -/
noncomputable def localizableEntPPT {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) (n m : ℝ)
    (ρ : Op d) : ℝ :=
  sSup {x : ℝ | ∃ (d' : Fin k → ℕ) (N K : ℕ)
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ),
    IsSepInstrument A ∧
      x = ∑ l, outcomeProb A ρ l * bipEPPTnm n m (ptrIJ i j (condState A ρ l))}

end BrandaoWitnessEnt


