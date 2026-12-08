-- Prove2me | Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
-- name    : FermiLeeYang_Models
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:39.117486+00:00
-- url     : https://prove2.me/theorems/03490fd4-d248-540e-b6c2-39ca9a8849df
-- title:
--   Hubbard-type models (6), (9), (10)-(14), fields, particle-hole and pseudospin transformations, implementing unitaries, the matrix $J$ and the modes (23)
-- statement:
--   Sites form a finite type $S$; spinful modes are $S\times\{\uparrow,\downarrow\}$ ($\uparrow=0$, $\downarrow=1$), spinless modes are $S$, both placed in Jordan–Wigner order by an equivalence $e$. A bipartition $S=A\cup B$ is a Boolean label `inA`. Defined: Eq. (10) `hubbardBipartite`, the staggered Zeeman field (11) `stagZeeman` (without the factor $h$), Eq. (12) `hubbardSpinless` and $\sum_i\eta_in_i$ `stagField`, the attractive model with general hopping (9) plus the interaction of (6) `hubbardAttractive` (Eq. (6) is $t_{i\sigma,j\sigma'}=\delta_{\sigma\sigma'}t_{ij,\sigma}$), the pairing field $\sum_i(a^\dagger_{i\uparrow}a^\dagger_{i\downarrow}+a_{i\downarrow}a_{i\uparrow})$, Eq. (14) `hubbardZeeman` and $\sum_i(n_{i\uparrow}-n_{i\downarrow})$, the matrix $A$ obtained from (14) (blocks $t+h_ZI$ and $-t^T+h_ZI$), $J=I\otimes i\sigma^y$, the pseudospin modes (7) $b_{i1}=(a_{i\uparrow}+a^\dagger_{i\downarrow})/\sqrt2$, $b_{i2}=(a^\dagger_{i\uparrow}-a_{i\downarrow})/\sqrt2$, the particle-hole modes ($a_x\mapsto a_x^\dagger$ on a set of modes), and the modes (23) for $N=2N'$. `Implements e 𝒰 b`: $\mathcal U$ is unitary and $\mathcal Ua_x\mathcal U^\dagger=b_x$ for every mode $x$.
--
--   **Formalization Note** A canonical transformation is modelled by a unitary implementing it on the ladder operators, as the paper's 'Bogoliubov transformation $U$' (p. 3); it is never modelled as a relabelling of matrix entries.
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Eqs. (6)-(14), and Eqs. (22)-(23), pp. 3-5, 8

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_92.hex_3c.Def_ImpuritySim_Fermion

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}

/-- The unitary `𝒰` implements the canonical transformation `a_x ↦ b_x`: `𝒰` is unitary and
`𝒰 a_x 𝒰† = b_x` for every mode label `x`. Then every polynomial in the `b_x, b_x†` is `𝒰` times the
same polynomial in the `a_x, a_x†` times `𝒰†` (arXiv:2609.23942v2, Section 1.2, p. 3: "the fermionic
Lee-Yang theorem naturally applies to U†HU for any Bogoliubov transformation U"). -/
def Implements {ι : Type*} (e : ι ≃ Fin N) (𝒰 : Op N) (b : ι → Op N) : Prop :=
  IsUnitaryOp 𝒰 ∧ ∀ x, 𝒰 * annAt e x * 𝒰ᴴ = b x

/-- The unsigned particle-hole transformation on the modes `x` with `flip x = true`:
`a_x ↦ a_x†` on those modes, the other modes untouched (arXiv:2609.23942v2, Section 1.2, p. 4). -/
def particleHole {ι : Type*} (e : ι ≃ Fin N) (flip : ι → Bool) (x : ι) : Op N :=
  if flip x then creAt e x else annAt e x

/-- The on-site Hubbard factor `(n_{i↑} − ½)(n_{i↓} − ½)` (spin `0` = `↑`, `1` = `↓`). -/
def hubbardOnsite (e : S × Fin 2 ≃ Fin N) (i : S) : Op N :=
  (numAt e (i, 0) - (1 / 2 : ℂ) • 1) * (numAt e (i, 1) - (1 / 2 : ℂ) • 1)

/-- The spinful repulsive Hubbard model on a bipartite vertex set `A ∪ B` (`inA i = true` iff
`i ∈ A`), Eq. (10):
`H = Σ_σ Σ_{i∈A, j∈B} (t_ij a†_{iσ}a_{jσ} + t*_ij a†_{jσ}a_{iσ}) + Σ_i |U_i| (n_{i↑} − ½)(n_{i↓} − ½)`
(arXiv:2609.23942v2, Eq. (10), p. 4). -/
def hubbardBipartite (e : S × Fin 2 ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → ℝ) :
    Op N :=
  (∑ σ : Fin 2, ∑ i, ∑ j,
      if inA i = true ∧ inA j = false then
        t i j • (creAt e (i, σ) * annAt e (j, σ)) + star (t i j) • (creAt e (j, σ) * annAt e (i, σ))
      else 0) +
    ∑ i, ((|U i| : ℝ) : ℂ) • hubbardOnsite e i

/-- The staggered Zeeman field of Eq. (11), without the factor `h`:
`Σ_{i∈A} (n_{i↑} − n_{i↓}) − Σ_{i∈B} (n_{i↑} − n_{i↓})` (arXiv:2609.23942v2, Eq. (11), p. 4). -/
def stagZeeman (e : S × Fin 2 ≃ Fin N) (inA : S → Bool) : Op N :=
  ∑ i, (if inA i then (1 : ℂ) else -1) • (numAt e (i, 0) - numAt e (i, 1))

/-- The modes flipped by the particle-hole transformation of Section 1.2 for Eq. (10): `(i, ↓)` for
`i ∈ A` and `(i, ↑)` for `i ∈ B` (arXiv:2609.23942v2, p. 4). -/
def bipartiteFlip (inA : S → Bool) (x : S × Fin 2) : Bool :=
  if inA x.1 then decide (x.2 = 1) else decide (x.2 = 0)

/-- The total number operator `Σ_{i,σ} n_{iσ}` of spinful modes. -/
def spinfulNum (e : S × Fin 2 ≃ Fin N) : Op N := ∑ i, ∑ σ : Fin 2, numAt e (i, σ)

/-- The spinless repulsive bipartite Hubbard model, Eq. (12):
`H = Σ_{i∈A, j∈B} (t_ij a_i†a_j + t*_ij a_j†a_i) + Σ_{i∈A, j∈B} |U_ij| (n_i − ½)(n_j − ½)`
(arXiv:2609.23942v2, Eq. (12), p. 4). -/
def hubbardSpinless (e : S ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → S → ℝ) : Op N :=
  ∑ i, ∑ j,
    if inA i = true ∧ inA j = false then
      t i j • (creAt e i * annAt e j) + star (t i j) • (creAt e j * annAt e i) +
        ((|U i j| : ℝ) : ℂ) • ((numAt e i - (1 / 2 : ℂ) • 1) * (numAt e j - (1 / 2 : ℂ) • 1))
    else 0

/-- The staggered field `Σ_i η_i n_i` with `η_i = 1` on `A` and `η_i = −1` on `B`
(arXiv:2609.23942v2, p. 4). -/
def stagField (e : S ≃ Fin N) (inA : S → Bool) : Op N :=
  ∑ i, (if inA i then (1 : ℂ) else -1) • numAt e i

/-- The spin-orbit hopping of Eq. (9), `Σ_{i,j} Σ_{σ,σ'} t_{iσ,jσ'} a†_{iσ} a_{jσ'}`, plus the
attractive on-site interaction of Eq. (6), `−Σ_i |U_i| (n_{i↑} − ½)(n_{i↓} − ½)`. Eq. (6) is the
case `t_{iσ,jσ'} = δ_{σσ'} t_{ij,σ}` (arXiv:2609.23942v2, Eqs. (6), (9), pp. 3–4). -/
def hubbardAttractive (e : S × Fin 2 ≃ Fin N) (t : Matrix (S × Fin 2) (S × Fin 2) ℂ)
    (U : S → ℝ) : Op N :=
  (∑ x, ∑ y, t x y • (creAt e x * annAt e y)) - ∑ i, ((|U i| : ℝ) : ℂ) • hubbardOnsite e i

/-- The matrix `J = I ⊗ iσ^y` on `ℂ^S ⊗ ℂ²` (`iσ^y = [[0, 1], [−1, 0]]`)
(arXiv:2609.23942v2, p. 4 and Eq. (22), p. 8). -/
def timeRevJ (S : Type*) [Fintype S] [DecidableEq S] : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  kroneckerMap (· * ·) (1 : Matrix S S ℂ) !![0, 1; -1, 0]

/-- The pairing field `Σ_i (a†_{i↑} a†_{i↓} + a_{i↓} a_{i↑})` (arXiv:2609.23942v2, Eq. (8), p. 4). -/
def pairField (e : S × Fin 2 ≃ Fin N) : Op N :=
  ∑ i, (creAt e (i, 0) * creAt e (i, 1) + annAt e (i, 1) * annAt e (i, 0))

/-- The pseudospin rotation (7): `b_{i1} = (a_{i↑} + a†_{i↓})/√2`, `b_{i2} = (a†_{i↑} − a_{i↓})/√2`;
`b_{i1}` is labelled `(i, 0)`, `b_{i2}` is labelled `(i, 1)` (arXiv:2609.23942v2, Eq. (7), p. 4). -/
def pseudospin (e : S × Fin 2 ≃ Fin N) (x : S × Fin 2) : Op N :=
  if x.2 = 0 then ((Real.sqrt 2)⁻¹ : ℂ) • (annAt e (x.1, 0) + creAt e (x.1, 1))
  else ((Real.sqrt 2)⁻¹ : ℂ) • (creAt e (x.1, 0) - annAt e (x.1, 1))

/-- The repulsive Hubbard model with a Zeeman field on an arbitrary finite graph, Eq. (14):
`H = Σ_{i,j,σ} t_ij a†_{iσ}a_{jσ} + Σ_i |U_i| (n_{i↑} − ½)(n_{i↓} − ½) + h_Z Σ_i (n_{i↑} − n_{i↓})`
(arXiv:2609.23942v2, Eq. (14), p. 5). -/
def hubbardZeeman (e : S × Fin 2 ≃ Fin N) (t : Matrix S S ℂ) (U : S → ℝ) (hZ : ℝ) : Op N :=
  (∑ σ : Fin 2, ∑ i, ∑ j, t i j • (creAt e (i, σ) * annAt e (j, σ))) +
    (∑ i, ((|U i| : ℝ) : ℂ) • hubbardOnsite e i) +
    (hZ : ℂ) • ∑ i, (numAt e (i, 0) - numAt e (i, 1))

/-- The uniform Zeeman field `Σ_i (n_{i↑} − n_{i↓})` (arXiv:2609.23942v2, p. 5). -/
def zeemanField (e : S × Fin 2 ≃ Fin N) : Op N := ∑ i, (numAt e (i, 0) - numAt e (i, 1))

/-- The hopping matrix `A` of Eq. (2b) obtained from Eq. (14) after the particle-hole transformation
on all `↓` modes: block diagonal in the spin, with block `t + h_Z I` on the `↑` modes and
`−tᵀ + h_Z I` on the `↓` modes, written in the Jordan–Wigner labels `e`
(arXiv:2609.23942v2, p. 5). -/
def zeemanA (e : S × Fin 2 ≃ Fin N) (t : Matrix S S ℂ) (hZ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun p q =>
    if (e.symm p).2 = (e.symm q).2 then
      (if (e.symm p).2 = 0 then t (e.symm p).1 (e.symm q).1 else -t (e.symm q).1 (e.symm p).1) +
        (if p = q then (hZ : ℂ) else 0)
    else 0

/-- The modes `b` of Eq. (23) for `N = 2N'` modes, pair `j` (0-based) being the paper's modes
`2j−1, 2j` (1-based) and labelled `(j, 0), (j, 1)`: `b_{(j,0)} = (a_{(j,0)} − a†_{(j,1)})/√2`,
`b_{(j,1)} = (a†_{(j,0)} + a_{(j,1)})/√2`; mode `(j, α)` is Jordan–Wigner mode `2j + α`
(arXiv:2609.23942v2, Eq. (23), p. 8). -/
def kramersModes (N' : ℕ) (x : Fin N' × Fin 2) : Op (N' * 2) :=
  if x.2 = 0 then
    ((Real.sqrt 2)⁻¹ : ℂ) • (annAt finProdFinEquiv (x.1, 0) - creAt finProdFinEquiv (x.1, 1))
  else ((Real.sqrt 2)⁻¹ : ℂ) • (creAt finProdFinEquiv (x.1, 0) + annAt finProdFinEquiv (x.1, 1))

end FermiLeeYang


