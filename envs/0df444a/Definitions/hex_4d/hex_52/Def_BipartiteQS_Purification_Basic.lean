-- Prove2me | Definitions.hex_4d.hex_52.Def_BipartiteQS_Purification_Basic
-- name    : BipartiteQS_Purification_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:43.378319+00:00
-- url     : https://prove2.me/theorems/4d529d82-9a37-5be3-b2ec-c347622b09cf
-- title:
--   Flip $F$, $P_{\rm sym}$, $P_{\rm anti}$, (anti)symmetric support, $\rho\otimes\rho'$ across $AA'|BB'$, the flagged state and $\omega$ of Corollary 3.19, Non Lock
-- statement:
--   Let $\mathcal H_{AB}=\mathbb C^d\otimes\mathbb C^d$, with basis indexed by pairs $(i,j)$, $0\le i,j<d$.
--
--   - The **flip operator** $F$ is $F|i\rangle|j\rangle=|j\rangle|i\rangle$. The projectors onto the symmetric and antisymmetric subspaces are $P_{\rm sym}=\tfrac12(1+F)$ and $P_{\rm anti}=\tfrac12(1-F)$, so that $\mathbb C^d\otimes\mathbb C^d=\mathcal H_{\rm sym}\oplus\mathcal H_{\rm anti}$.
--   - An operator $\rho$ has **support entirely within the symmetric (antisymmetric) subspace** if $P_{\rm sym}\rho=\rho$ ($P_{\rm anti}\rho=\rho$).
--   - For operators $\rho$ on $A\otimes B$ and $\rho'$ on $A'\otimes B'$, $\rho\otimes\rho'$ is regarded as a bipartite operator across the cut $AA'|BB'$.
--   - The **flagged state** $\rho_{A'AB}=p\,|0\rangle\langle0|_{A'}\otimes\sigma_{AB}+(1-p)\,|1\rangle\langle1|_{A'}\otimes\alpha_{AB}$ is a bipartite operator across the cut $A'A|B$, where Alice holds the qubit $A'$ and $A$.
--   - $\omega_{A'AB}=\frac{d+1}{2d}|0\rangle\langle0|_{A'}\otimes\frac{2}{d(d+1)}P_{\rm sym}+\frac{d-1}{2d}|1\rangle\langle1|_{A'}\otimes\frac{2}{d(d-1)}P_{\rm anti}$, and $\omega_{AB}=\operatorname{Tr}_{A'}\omega_{A'AB}$.
--   - For a state $\rho_{A'AB}$ with Alice holding $A'$ and $A$: $\rho_{AB}=\operatorname{Tr}_{A'}\rho_{A'AB}$ and $\rho_{A'}=\operatorname{Tr}_{AB}\rho_{A'AB}$.
--   - A correlation measure $E$ with values in $[0,\infty]$ satisfies **Non Lock** if there is $c\ge0$ such that $E(\rho_{AA'B})\le E(\rho_{AB})+c\log_2\operatorname{Rank}\rho_{A'}$ for every state $\rho_{AA'B}$ on every finite system.
--
--   **Formalization Note** For a positive semidefinite $\rho$, $P\rho=\rho$ is equivalent to the range of $\rho$ lying in the range of the projector $P$. The flag register is indexed by $\mathrm{Fin}\,2$ and placed before $A$ on Alice's side. The factors $\frac{2}{d(d\pm1)}$ are real numbers, so at $d=1$ the antisymmetric term has coefficient $0$; the theorems use $\omega$ only for $d\ge2$.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §3.3.1, pp. 117–119 (Proposition 3.18 and Corollary 3.19); Table 3.2 (Non Lock), p. 103

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
# Symmetric and antisymmetric states, tensor products, the flagged states of Corollary 3.19, and Non Lock

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §3.3.1 (pp. 117–119, PDF 144–146) and Table 3.2 (p. 103, PDF 130).

All Hilbert spaces are finite-dimensional (p. x); `H_AB = ℂ^d ⊗ ℂ^d` is indexed by
`Fin d × Fin d` (Mathlib's Kronecker convention). Logarithms are base 2 (p. xviii).
States are the published `WildeQIT.IsDensityOperator`; the entropy `S`, the marginals
`margA`/`margB`, the tensor power `tensorPow` (Alice's copies on Alice's side), the entanglement of
purification `Ep` and the LOq cost `ELOq` are the published definitions of `EntPurification`.
-/

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace BipartiteQS.Purification

/-- The flip (swap) operator `F` on `ℂ^d ⊗ ℂ^d`, `F |i⟩|j⟩ = |j⟩|i⟩` (p. 117). -/
def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The projector `P_sym = (1 + F)/2` onto the symmetric subspace `H_sym` of `ℂ^d ⊗ ℂ^d`
(the `+1` eigenspace of `F`, p. 117). -/
noncomputable def Psym (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOp d)

/-- The projector `P_anti = (1 − F)/2` onto the antisymmetric subspace `H_anti` of `ℂ^d ⊗ ℂ^d`
(the `−1` eigenspace of `F`, p. 117). -/
noncomputable def Panti (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp d)

/-- `ρ` has support entirely within the symmetric subspace: `P_sym ρ = ρ` (for a positive
semidefinite `ρ` this says that the range of `ρ` lies in `H_sym`). -/
def SupportedOnSym {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  Psym d * ρ = ρ

/-- `ρ` has support entirely within the antisymmetric subspace: `P_anti ρ = ρ`. -/
def SupportedOnAnti {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  Panti d * ρ = ρ

/-- The tensor product `ρ_{AB} ⊗ ρ'_{A'B'}` as a bipartite operator across the cut `AA' | BB'`:
indexed by `(A × A') × (B × B')`, entries `ρ_{(a,b),(x,y)} ρ'_{(a',b'),(x',y')}`. -/
def tensorBip {A B A' B' : Type} (ρ : Matrix (A × B) (A × B) ℂ)
    (ρ' : Matrix (A' × B') (A' × B') ℂ) :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  Matrix.of fun u v => ρ (u.1.1, u.2.1) (v.1.1, v.2.1) * ρ' (u.1.2, u.2.2) (v.1.2, v.2.2)

/-- The flagged state of Corollary 3.19 (p. 118),
`ρ_{A'AB} = p |0⟩⟨0|_{A'} ⊗ σ_{AB} + (1 − p) |1⟩⟨1|_{A'} ⊗ α_{AB}`, as a bipartite operator across
the cut `A'A | B`: Alice holds the flag qubit `A' = Fin 2` and `A`, Bob holds `B`. -/
noncomputable def flagged {A B : Type} (p : ℝ) (σ α : Matrix (A × B) (A × B) ℂ) :
    Matrix ((Fin 2 × A) × B) ((Fin 2 × A) × B) ℂ :=
  Matrix.of fun u v =>
    if u.1.1 = v.1.1 then
      (if u.1.1 = 0 then (p : ℂ) * σ (u.1.2, u.2) (v.1.2, v.2)
        else ((1 - p : ℝ) : ℂ) * α (u.1.2, u.2) (v.1.2, v.2))
    else 0

/-- `Tr_{A'} ρ_{A'AB}`: trace out Alice's register `A'` from an operator on `(A' × A) × B`. -/
def traceOutA' {A' A B : Type} [Fintype A'] (ρ : Matrix ((A' × A) × B) ((A' × A) × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun u v => ∑ x, ρ ((x, u.1), u.2) ((x, v.1), v.2)

/-- `ρ_{A'} = Tr_{AB} ρ_{A'AB}`: the reduced state of Alice's register `A'`. -/
def reduceA' {A' A B : Type} [Fintype A] [Fintype B]
    (ρ : Matrix ((A' × A) × B) ((A' × A) × B) ℂ) : Matrix A' A' ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, ρ ((x, a), b) ((y, a), b)

/-- The state `ω_{A'AB}` of Corollary 3.19 (p. 119):
`ω = (d+1)/(2d) |0⟩⟨0|_{A'} ⊗ (2/(d(d+1))) P_sym + (d−1)/(2d) |1⟩⟨1|_{A'} ⊗ (2/(d(d−1))) P_anti`,
cut `A'A | B`. -/
noncomputable def omega (d : ℕ) : Matrix ((Fin 2 × Fin d) × Fin d) ((Fin 2 × Fin d) × Fin d) ℂ :=
  flagged (((d : ℝ) + 1) / (2 * d))
    (((2 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ) : ℂ) • Psym d)
    (((2 / ((d : ℝ) * ((d : ℝ) - 1)) : ℝ) : ℂ) • Panti d)

/-- `ω_{AB} = Tr_{A'} ω_{A'AB}` (p. 119), cut `A | B`. -/
noncomputable def omegaAB (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  traceOutA' (omega d)

/-- **Non Lock** (Table 3.2, p. 103) for a correlation measure `E` with values in `[0, ∞]`:
there is `c ≥ 0` such that for every state `ρ_{AA'B}` (Alice holding `A'` and `A`),
`E(ρ_{AA'B}) ≤ E(ρ_{AB}) + c log₂ Rank ρ_{A'}`. -/
def NonLock (E : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    Matrix (A × B) (A × B) ℂ → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (A' A B : Type) [Fintype A'] [DecidableEq A'] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : Matrix ((A' × A) × B) ((A' × A) × B) ℂ),
    WildeQIT.IsDensityOperator ρ →
      E ρ ≤ E (traceOutA' ρ) + ENNReal.ofReal (c * Real.logb 2 (reduceA' ρ).rank)

end BipartiteQS.Purification


