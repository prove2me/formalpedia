-- Prove2me | Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
-- name    : DaviesMFHeis_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:35.634481+00:00
-- url     : https://prove2.me/theorems/836587b4-8b49-53be-ae07-b32aa1e3f595
-- title:
--   Spin operators, $\Pi_s$, $\mathcal L_{\rm loc}$, the group mixers, commutants, sectors $\mathcal A^{(\ell)}$, $\mathcal A^{(\ell,q)}$, the coarse-grained chain $L_{s,s'}$ and $\pi$
-- statement:
--   On $n$ qubits, $\mathcal H=(\mathbb C^2)^{\otimes n}$, this module defines:
--
--   1. the single-site operator $a_i$ and the **spin-$\tfrac12$ operators** $S^\alpha_i=\sigma^\alpha_i/2$; with the published $S^\alpha_{\rm tot}=\sum_iS^\alpha_i$, the Casimir $S^2_{\rm tot}=\sum_\alpha(S^\alpha_{\rm tot})^2$ and $S^\pm_{\rm tot}=S^X_{\rm tot}\pm iS^Y_{\rm tot}$;
--   2. the printed Hamiltonian $H_{(1.1)}=-\frac1n\sum_{i<j}S_i\cdot S_j$ (kept for Proposition 2.3); every other statement uses the published $H=-\frac1nS^2_{\rm tot}$ (energies $E_s=-s(s+1)/n$);
--   3. the spins $\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$ and $\Pi_s$, the spectral projection of $S^2_{\rm tot}$ for $s(s+1)$;
--   4. $\mathcal L_{\rm loc}$, the Davies generator of $H$ with the $3n$ jumps $S^\alpha_i$ and the Metropolis weight at inverse temperature $\beta$ (Eq. (1.2));
--   5. the group mixers $\mathcal L_{su(2)}(X)=-\frac12\sum_\alpha[S^\alpha_{\rm tot},[S^\alpha_{\rm tot},X]]$ (Eq. (3.31)) and $\mathcal L_{S_n}(X)=\sum_{(u,v)\in E}(\mathrm{SWAP}_{uv}X\mathrm{SWAP}_{uv}-X)$ for a graph on the sites (Eq. (3.19)), and the random-walk spectral-gap condition $1-\lambda_2(A_G/d)\ge\lambda$ for a $d$-regular graph;
--   6. $\mathrm{comm}(S_n)$, $\mathrm{comm}(SU(2))$ (commutants of all permutation operators, resp. all $U^{\otimes n}$), the KMS orthogonal complement $\mathcal A^{\perp_\rho}=\mathrm{span}\{X:\langle X,Y\rangle_\rho=0\ \forall Y\in\mathcal A\}$, the Pauli twirl $\mathcal T(X)=\sum_{i,\alpha}S^\alpha_iXS^\alpha_i$ (Eq. (B.14));
--   7. $\mathcal A^{(\ell)}$, the spin-$\ell$ isotypic component of $\mathrm{comm}(S_n)$, as the $\ell(\ell+1)$-eigenspace of the Casimir $-2\mathcal L_{su(2)}$ in $\mathrm{comm}(S_n)$, and $\mathcal A^{(\ell,q)}$, its $q$-eigenspace of $\mathrm{ad}_{S^Z_{\rm tot}}$;
--   8. the infimum of the Rayleigh quotient $\langle O,-\mathcal L(O)\rangle_\rho/\|O\|_\rho^2$ over the nonzero elements of a subspace;
--   9. the coarse-grained generator $L_{s,s'}=\mathrm{Tr}[\Pi_{s'}\mathcal L_{\rm loc}(\Pi_s)]/\mathrm{Tr}[\Pi_{s'}]$ (Eq. (3.23)), the stationary distribution $\pi(s)=\mathrm{Tr}[\Pi_s\rho]$ (Eq. (D.8)) and interval masses $\pi([a,b])$ in spin and in $x_s=2s/n$ coordinates.
--
--   **Formalization Note** The model (`Op`, `pauliAt`, `Stot`, `Hn`, `permU`, `swapOp`, `tensorPow`, `Delta`) and the KMS quantities (`rhoPow`, `kmsInner`, `kmsNormSq`, `dirichlet`, `gibbsVar`, `partition`) are the published `MFHeisGibbs` definitions for $H=-\frac1nS^2_{\rm tot}$. The Hamiltonian is the normalization-repaired one: (1.1) as printed gives $H_{(1.1)}=\frac12(H+\frac34)$, and every computation of the paper (Remark 2.4, p. 14, (D.8)) uses the energies of $H=-\frac1nS^2_{\rm tot}$. A spin that is not in $\mathcal S$ has $\Pi_s=0$. Subspaces are `Submodule`s.
-- source:
--   arXiv:2607.21798v1, Eq. (1.1)–(1.2) pp. 2–3; Section 2 pp. 5–8; Eq. (3.9), (3.14), (3.19), (3.23), (3.31) pp. 10–15; Definition 3.15 p. 16; Eq. (A.8)–(A.13) pp. 28–29; Eq. (B.14) p. 31; Eq. (D.8) p. 38

import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies
import Definitions.hex_1c.hex_09.Def_MFHeisGibbs_Model
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

open Matrix MFHeisGibbs

/-!
# The mean-field Heisenberg model, `L_loc`, the group mixers and the symmetry sectors

Basso, Bergamaschi, Lin, Ragone, Stubbs, arXiv:2607.21798v1: Eq. (1.1)–(1.2) p. 2–3; Section 2
pp. 5–8; Eq. (3.9), (3.14), (3.19), (3.23), (3.31) pp. 10–15; Definition 3.15 p. 16;
Eq. (A.8)–(A.9), (A.13) p. 28–29; Eq. (B.14) p. 31; Eq. (D.8) p. 38.

**Formalization Note.** The `n`-qubit space is `(Fin n → Bool) → ℂ` and `B(H)` is
`MFHeisGibbs.Op n` (published). The spin-1/2 operator on site `i` is `S^α_i = σ^α_i / 2`
(`α ∈ Fin 3`, `0 = X`, `1 = Y`, `2 = Z`), so `MFHeisGibbs.Stot n α = ∑_i S^α_i`. The Hamiltonian of
every statement is `MFHeisGibbs.Hn n = −(1/n) S²_tot`, whose energies are `−s(s+1)/n` (Remark 2.4,
Eq. (3.23), (D.8)); the printed Eq. (1.1) is kept as `H11` and satisfies `Hn = 2·H11 − 3/4`
(Proposition 2.3). The Gibbs state, KMS inner product, KMS norm, Dirichlet form and variance are the
published `MFHeisGibbs.rhoPow / kmsInner / kmsNormSq / dirichlet / gibbsVar` for `Hn`. Spins are real
numbers `s ∈ S = {n/2 − k : k ∈ ℕ, 2k ≤ n}`; `Π_s` is the spectral projection of `S²_tot` for
`s(s+1)` (it is `0` for an `s` that is not a spin). Subspaces of observables are `Submodule`s.
-/

namespace DaviesMFHeis

variable {n : ℕ}

/-- The single-site operator `a_i = 1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1` (`a` on qubit `i`). -/
def siteOp (i : Fin n) (a : Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y => if ∀ j, j ≠ i → x j = y j then a (x i) (y i) else 0

/-- The spin-1/2 operator `S^α_i = σ^α_i / 2` on qubit `i`, p. 2 and Eq. (A.7). -/
noncomputable def spinAt (i : Fin n) (α : Fin 3) : Op n := siteOp i ((1 / 2 : ℂ) • pauli α)

/-- The squared total spin `S²_tot = ∑_α (S^α_tot)²`, Eq. (A.13). -/
noncomputable def S2tot (n : ℕ) : Op n := ∑ α : Fin 3, Stot n α * Stot n α

theorem S2tot_isHermitian (n : ℕ) : (S2tot n).IsHermitian := by
  unfold S2tot Matrix.IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_mul, (Stot_isHermitian n _).eq]

/-- The printed Hamiltonian of Eq. (1.1), `H = −(1/n) ∑_{i<j} S_i · S_j`. -/
noncomputable def H11 (n : ℕ) : Op n :=
  (-(n : ℂ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
    if i < j then ∑ α : Fin 3, spinAt i α * spinAt j α else 0

/-- The raising and lowering operators `S^±_tot = S^X_tot ± i S^Y_tot`. -/
noncomputable def Splus (n : ℕ) : Op n := Stot n 0 + Complex.I • Stot n 1

noncomputable def Sminus (n : ℕ) : Op n := Stot n 0 - Complex.I • Stot n 1

/-- The set of spins `S = {n/2 − k : k ∈ ℕ, 2k ≤ n}` (Theorem 2.2): `{0, …, n/2}` for even `n`,
`{1/2, …, n/2}` for odd `n`. -/
noncomputable def spins (n : ℕ) : Finset ℝ :=
  (Finset.range (n / 2 + 1)).image fun k : ℕ => (n : ℝ) / 2 - k

/-- The spin-`s` projection `Π_s`: the spectral projection of `S²_tot` for `s(s+1)`, equivalently
the energy-`(−s(s+1)/n)` projection of `Hn` (Remark 2.4). -/
noncomputable def Pi (n : ℕ) (s : ℝ) : Op n := specProj (S2tot_isHermitian n) (s * (s + 1))

/-- The energy `E_s = −s(s+1)/n` of the spin-`s` sector. -/
noncomputable def energy (n : ℕ) (s : ℝ) : ℝ := -(s * (s + 1)) / n

/-- `L_loc`: the Davies generator of `Hn`, with Metropolis weight at inverse temperature `β` and the
`3n` single-site jumps `S^α_i`, Eq. (1.2) and Definition 2.5. -/
noncomputable def Lloc (β : ℝ) (n : ℕ) : Module.End ℂ (Op n) :=
  daviesGen (Hn_isHermitian n) (metropolis β) (fun p : Fin n × Fin 3 => spinAt p.1 p.2)

/-- The SU(2) group mixer `L_{su(2)}(X) = −½ ∑_α [S^α_tot, [S^α_tot, X]]`, Eq. (3.31). -/
noncomputable def Lsu2 (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ α : Fin 3, (-(1 / 2) : ℂ) • (adL (Stot n α) ∘ₗ adL (Stot n α))

/-- The S_n group mixer of a graph `G` on the sites, `L_{S_n}(X) = ∑_{(u,v) ∈ E} (SWAP_uv X SWAP_uv
− X)`, Eq. (3.19). -/
noncomputable def LSn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Module.End ℂ (Op n) :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.Adj u v then
      LinearMap.mulLeft ℂ (swapOp u v) ∘ₗ LinearMap.mulRight ℂ (swapOp u v) - LinearMap.id
    else 0

/-- The simple random walk on the `d`-regular graph `G` has spectral gap at least `λ`:
`1 − λ₂(A/d) ≥ λ`, in Rayleigh form `∑_{uv ∈ E} (f_u − f_v)² ≥ λ d ∑_u f_u²` for `∑_u f_u = 0`. -/
def RWGapGE (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ) : Prop :=
  ∀ f : Fin n → ℝ, ∑ i, f i = 0 →
    lam * d * ∑ i, f i ^ 2 ≤
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then (f u - f v) ^ 2 else 0

/-- `comm(S_n)`: the observables commuting with every permutation operator, Eq. (2.6), (A.8). -/
noncomputable def commSn (n : ℕ) : Submodule ℂ (Op n) :=
  ⨅ σ : Equiv.Perm (Fin n), LinearMap.ker (adL (permU σ))

/-- `comm(SU(2))`: the observables commuting with every `U^{⊗n}`, `U ∈ SU(2)`. -/
noncomputable def commSU2 (n : ℕ) : Submodule ℂ (Op n) :=
  ⨅ U : Matrix.specialUnitaryGroup Bool ℂ,
    LinearMap.ker (adL (tensorPow n (U : Matrix Bool Bool ℂ)))

/-- The KMS orthogonal complement `A^{⊥ρ} = span{X : ⟨X, Y⟩_ρ = 0 ∀ Y ∈ A}`, p. 6, for the Gibbs
state of `Hn` at inverse temperature `β`. -/
noncomputable def kmsPerp (β : ℝ) (V : Submodule ℂ (Op n)) : Submodule ℂ (Op n) :=
  Submodule.span ℂ {X | ∀ Y ∈ V, kmsInner β X Y = 0}

/-- The Pauli twirl `T(X) = ∑_i ∑_α S^α_i X S^α_i`, Eq. (B.14). -/
noncomputable def pauliTwirl (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ i : Fin n, ∑ α : Fin 3,
    LinearMap.mulLeft ℂ (spinAt i α) ∘ₗ LinearMap.mulRight ℂ (spinAt i α)

/-- `A^(ℓ)`: the spin-`ℓ` isotypic component of `comm(S_n)`, i.e. the `ℓ(ℓ+1)`-eigenspace of the
Casimir `−2 L_{su(2)}` inside `comm(S_n)`, Eq. (3.14), (A.18)–(A.21). -/
noncomputable def Asec (n ℓ : ℕ) : Submodule ℂ (Op n) :=
  commSn n ⊓ LinearMap.ker ((-2 : ℂ) • Lsu2 n - ((ℓ * (ℓ + 1) : ℕ) : ℂ) • LinearMap.id)

/-- `A^(ℓ,q)`: the `q`-eigenspace of `ad_{S^Z_tot}` inside `A^(ℓ)`, Definition 3.15, Eq. (3.38). -/
noncomputable def Asec2 (n ℓ : ℕ) (q : ℤ) : Submodule ℂ (Op n) :=
  Asec n ℓ ⊓ LinearMap.ker (adL (Stot n 2) - (q : ℂ) • LinearMap.id)

/-- The infimum of the Rayleigh quotient `⟨O, −L(O)⟩_ρ / ‖O‖²_ρ` over the nonzero `O ∈ V`
(`⊤` when `V = 0`), as in Eq. (3.34), (F.15). -/
noncomputable def rayleighInf (β : ℝ) (L : Module.End ℂ (Op n)) (V : Submodule ℂ (Op n)) :
    EReal :=
  sInf ((fun X : Op n => ((dirichlet β L X / kmsNormSq β X : ℝ) : EReal)) '' {X | X ∈ V ∧ X ≠ 0})

/-- The coarse-grained Pauli master equation generator `L_{s,s'} = Tr[Π_{s'} L_loc(Π_s)] / Tr[Π_{s'}]`,
Eq. (3.23) (transposed convention of footnote 8: `L_loc(Π_s) = ∑_{s'} L_{s,s'} Π_{s'}`). -/
noncomputable def Lcg (β : ℝ) (n : ℕ) (s s' : ℝ) : ℂ :=
  trace (Pi n s' * Lloc β n (Pi n s)) / trace (Pi n s')

/-- The `|S| × |S|` matrix `(L_{s,s'})_{s,s' ∈ S}`. -/
noncomputable def LcgMat (β : ℝ) (n : ℕ) : Matrix (spins n) (spins n) ℂ :=
  fun s s' => Lcg β n s s'

/-- The stationary distribution on spins `π(s) = Tr[Π_s ρ]`, Eq. (D.8). -/
noncomputable def piS (β : ℝ) (n : ℕ) (s : ℝ) : ℝ := (trace (Pi n s * rhoPow β 1 n)).re

open Classical in
/-- The mass `π([a, b]) = ∑_{s ∈ S, a ≤ s ≤ b} π(s)` of an interval of spins. -/
noncomputable def piSpin (β : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ s ∈ (spins n).filter (fun s => a ≤ s ∧ s ≤ b), piS β n s

open Classical in
/-- The mass of the spins whose normalized coordinate `x_s = 2s/n` lies in `[a, b]`, Section D.2. -/
noncomputable def piX (β : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ s ∈ (spins n).filter (fun s => a ≤ 2 * s / n ∧ 2 * s / n ≤ b), piS β n s

end DaviesMFHeis


