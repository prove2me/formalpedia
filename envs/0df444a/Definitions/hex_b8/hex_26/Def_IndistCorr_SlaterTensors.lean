-- Prove2me | Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors
-- name    : IndistCorr_SlaterTensors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:27.023491+00:00
-- url     : https://prove2.me/theorems/b826f01e-ce53-514e-abcd-cb3712059d16
-- title:
--   Fermionic and bosonic coefficient tensors, Slater rank, Slater rank one (53), (61), Definition 4.1, projections $R_{|a\rangle}$
-- statement:
--   Pure states of indistinguishable particles (Sections 3.1.2-3.1.3 and 4, pp. 8-10, 19-25).
--
--   - Two-particle states are coefficient matrices: $w$ antisymmetric with $\operatorname{tr}(\bar w w)=-\tfrac12$, i.e. $\sum|w_{ij}|^2=\tfrac12$ (3); $v$ symmetric with $\| |v\rangle\|^2=2\sum|v_{ij}|^2=1$ (p. 15).
--   - The **fermionic Slater rank** is the number $r$ of $2\times2$ blocks in the canonical form (6) of $w$; since $w\mapsto UwU^T$ preserves rank and (6) has rank $2r$, it equals $\operatorname{rank}(w)/2$. The **bosonic Slater rank** is the number of nonzero entries of the diagonal form (9), i.e. $\operatorname{rank}(v)$.
--   - $N$-particle states are coefficient tensors $w_{i_1\dots i_N}$, totally antisymmetric (fermions, $\sum|w|^2=1/N!$, (48), (60)) or totally symmetric (bosons, normalization $N!\sum|v|^2=1$). A single-particle unitary acts on every index, $w'_{l_1\dots l_N}=\sum U_{l_1i_1}\cdots U_{l_Ni_N}w_{i_1\dots i_N}$ (50).
--   - **Slater rank one**: for $N$ fermions ((53), (61)), in some single-particle basis the tensor is a nonzero multiple of that of $f^\dagger_1\cdots f^\dagger_N|0\rangle$ (namely $\varepsilon_{i_1\dots i_N}/N!$ on the first $N$ labels); for $N$ bosons (Definition 4.1, (69)), a nonzero multiple of that of $b^\dagger_1\cdots b^\dagger_1|0\rangle$.
--   - $R_{|a\rangle}$ ((52), (54), (62), (70)): $(R_{|a\rangle}w)_{i_1\dots i_{N-1}}=N\sum_{i_N}w_{i_1\dots i_N}a_{i_N}$ (no conjugation of $a$); `contract3` is its three-fermion form (54) as a matrix.
--   - `pairProd`, `oddIdx`, `evenIdx`: the products $w_{i_1i_2}\cdots w_{i_{2N-1}i_{2N}}$ and the index strings $i_1i_3\dots$, $i_2i_4\dots$ of (18), (46), (68).
--
--   **Formalization Note** The nonzero multiple in the Slater-rank-one definitions lets them apply to the unnormalized states $R_{|a\rangle}|w\rangle$; for a normalized state it is a phase, which the unitary can absorb ((61) and (69) as printed carry the factors $1$ and $1/\sqrt N$).
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Sections 3.1.2-3.1.3 and 4, pp. 8-10, 19-25

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic

/-!
# Pure states of fermions and bosons: coefficient tensors, Slater rank, the projections `R_|a⟩`

K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, arXiv:quant-ph/0203060v1, Sections 3.1.2-3.1.3
(pp. 8-10, Eqs. (2)-(9)) and Section 4 (pp. 19-25, Eqs. (44)-(72), Definition 4.1).

* Two-particle states are coefficient matrices: `|w⟩ = Σᵢⱼ wᵢⱼ f†ᵢ f†ⱼ|0⟩` with `w` antisymmetric,
  `|v⟩ = Σᵢⱼ vᵢⱼ b†ᵢ b†ⱼ|0⟩` with `v` symmetric. Normalized states: `tr(w̄ w) = −1/2`, i.e.
  `Σ|wᵢⱼ|² = 1/2` (3), and `Σ|vᵢⱼ|² = 1/2` (`2|A|² + 4|B|² + 2|C|² = 1`, p. 15).
* The fermionic Slater rank is the number `r` of `2×2` blocks of the canonical form (6) of `w`;
  since `w ↦ U w Uᵀ` preserves the matrix rank and (6) has rank `2r`, it is `rank(w)/2`
  (`fermSlaterRank`). The bosonic Slater rank is the number of nonzero entries of the diagonal
  form (9), i.e. `rank(v)` (`bosSlaterRank`).
* `N`-particle states are coefficient tensors `w : (Fin N → Fin d) → ℂ`, totally antisymmetric
  (fermions, normalization `Σ|w|² = 1/N!`, (48), (60)) or totally symmetric (bosons).
  A single-particle unitary acts by `w'_{l₁…l_N} = Σ_{i} U_{l₁i₁}⋯U_{l_N i_N} w_{i₁…i_N}` ((50)).
* `N`-fermion Slater rank one ((53), (61)): in some single-particle basis the state is
  `f†₁ ⋯ f†_N|0⟩`, i.e. its tensor is a nonzero multiple of `slaterDetTensor` (the coefficient
  tensor `ε_{i₁…i_N}/N!` of `f†₁⋯f†_N|0⟩`); `N`-boson Slater rank one (Definition 4.1, (69)):
  in some basis the state is a nonzero multiple of `b†₁ ⋯ b†₁|0⟩`. The multiple is part of the
  definition because the criteria apply it to the unnormalized states `R_|a⟩|w⟩`.
* `R_|a⟩` ((52), (54), (62), (70), (71)): `(R_|a⟩ w)_{i₁…i_{N−1}} = N Σ_{i_N} w_{i₁…i_N} a_{i_N}`
  (no complex conjugation of `a`).
-/

noncomputable section

namespace IndistCorr

open Matrix

/-! ### Two-particle coefficient matrices -/

/-- A normalized two-fermion state `|w⟩ = Σᵢⱼ wᵢⱼ f†ᵢ f†ⱼ|0⟩`: `w` antisymmetric with
`tr(w̄ w) = −1/2`, i.e. `Σᵢⱼ |wᵢⱼ|² = 1/2` (3). -/
def IsFermState2 {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  wᵀ = -w ∧ ∑ i, ∑ j, ‖w i j‖ ^ 2 = 1 / 2

/-- A normalized two-boson state `|v⟩ = Σᵢⱼ vᵢⱼ b†ᵢ b†ⱼ|0⟩`: `v` symmetric with
`‖|v⟩‖² = 2 Σᵢⱼ |vᵢⱼ|² = 1`. -/
def IsBosState2 {n : ℕ} (v : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  vᵀ = v ∧ ∑ i, ∑ j, ‖v i j‖ ^ 2 = 1 / 2

/-- Fermionic Slater rank of `|w⟩`: the number of blocks of the canonical form (6), `rank(w)/2`. -/
def fermSlaterRank {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) : ℕ := w.rank / 2

/-- Bosonic Slater rank of `|v⟩`: the number of nonzero entries of the diagonal form (9),
`rank(v)`. -/
def bosSlaterRank {n : ℕ} (v : Matrix (Fin n) (Fin n) ℂ) : ℕ := v.rank

/-- The entries `w_{i₁ i₂}, w_{i₃ i₄}, …` of an index string `i₁ … i_{2N}`: `∏ₜ w_{i_{2t} i_{2t+1}}`
(0-based positions). -/
def pairProd {n N : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (i : Fin (2 * N) → Fin n) : ℂ :=
  ∏ t : Fin N, w (i ⟨2 * t.1, by omega⟩) (i ⟨2 * t.1 + 1, by omega⟩)

/-- The first indices `i₁, i₃, …, i_{2N−1}` of the pairs of an index string. -/
def oddIdx {n N : ℕ} (i : Fin (2 * N) → Fin n) : Fin N → Fin n := fun t => i ⟨2 * t.1, by omega⟩

/-- The second indices `i₂, i₄, …, i_{2N}` of the pairs of an index string. -/
def evenIdx {n N : ℕ} (i : Fin (2 * N) → Fin n) : Fin N → Fin n :=
  fun t => i ⟨2 * t.1 + 1, by omega⟩

/-! ### `N`-particle coefficient tensors -/

/-- A totally antisymmetric coefficient tensor. -/
def IsAntisymTensor {N d : ℕ} (w : (Fin N → Fin d) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin d),
    w (f ∘ σ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * w f

/-- A totally symmetric coefficient tensor. -/
def IsSymTensor {N d : ℕ} (v : (Fin N → Fin d) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin d), v (f ∘ σ) = v f

/-- A normalized pure `N`-fermion state: antisymmetric with `Σ|w|² = 1/N!` ((48), (60)). -/
def IsFermStateN {N d : ℕ} (w : (Fin N → Fin d) → ℂ) : Prop :=
  IsAntisymTensor w ∧ ∑ f, ‖w f‖ ^ 2 = 1 / (N.factorial : ℝ)

/-- A normalized pure `N`-boson state: symmetric with `‖|v⟩‖² = N! Σ|v|² = 1` (the normalization
induced by `b†_{i₁}⋯b†_{i_N}|0⟩`, the bosonic counterpart of (60)). -/
def IsBosStateN {N d : ℕ} (v : (Fin N → Fin d) → ℂ) : Prop :=
  IsSymTensor v ∧ ∑ f, ‖v f‖ ^ 2 = 1 / (N.factorial : ℝ)

/-- A single-particle transformation acting on every index ((50)):
`w'_{l₁…l_N} = Σ_{i₁…i_N} U_{l₁i₁}⋯U_{l_N i_N} w_{i₁…i_N}`. -/
def transformTensor {N d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (w : (Fin N → Fin d) → ℂ) :
    (Fin N → Fin d) → ℂ :=
  fun f => ∑ g : Fin N → Fin d, (∏ k, U (f k) (g k)) * w g

/-- The coefficient tensor of the elementary Slater determinant `f†₁ ⋯ f†_N|0⟩`:
`ε_{i₁…i_N}/N!` on indices `< N` (the first `N` single-particle states), `0` otherwise. -/
def slaterDetTensor (N d : ℕ) : (Fin N → Fin d) → ℂ := fun f =>
  if h : ∀ k, (f k).1 < N then (levi (fun k => (⟨(f k).1, h k⟩ : Fin N)) : ℂ) / N.factorial
  else 0

/-- `N`-fermion Slater rank one ((53), (61)): in some single-particle basis the state is a nonzero
multiple of `f†₁ ⋯ f†_N|0⟩`. -/
def IsFermSlaterRankOne {N d : ℕ} (w : (Fin N → Fin d) → ℂ) : Prop :=
  ∃ U ∈ unitaryGroup (Fin d) ℂ, ∃ c : ℂ, c ≠ 0 ∧ transformTensor U w = c • slaterDetTensor N d

/-- The coefficient tensor of `b†₁ ⋯ b†₁|0⟩` (all particles in the first single-particle state). -/
def bosProductTensor (N d : ℕ) : (Fin N → Fin d) → ℂ := fun f =>
  if ∀ k, (f k).1 = 0 then 1 else 0

/-- `N`-boson Slater rank one (Definition 4.1, (69)): in some single-particle basis the state is a
nonzero multiple of `b†₁ ⋯ b†₁|0⟩`. -/
def IsBosSlaterRankOne {N d : ℕ} (v : (Fin N → Fin d) → ℂ) : Prop :=
  ∃ U ∈ unitaryGroup (Fin d) ℂ, ∃ c : ℂ, c ≠ 0 ∧ transformTensor U v = c • bosProductTensor N d

/-- The projection `R_|a⟩` from `N + 1` to `N` particles ((62), (70)):
`(R_|a⟩ w)_{i₁…i_N} = (N+1) Σ_{i_{N+1}} w_{i₁…i_{N+1}} a_{i_{N+1}}`. -/
def contractLast {n d : ℕ} (a : Fin d → ℂ) (w : (Fin (n + 1) → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  fun f => ((n + 1 : ℕ) : ℂ) * ∑ i : Fin d, w (Fin.snoc (α := fun _ => Fin d) f i) * a i

/-- The three-fermion projection (52), (54): the two-fermion coefficient matrix
`(R_|a⟩ w)ᵢⱼ = 3 Σₖ wᵢⱼₖ aₖ`. -/
def contract3 {d : ℕ} (a : Fin d → ℂ) (w : (Fin 3 → Fin d) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => 3 * ∑ k : Fin d, w ![i, j, k] * a k

end IndistCorr


