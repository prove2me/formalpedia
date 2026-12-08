-- Prove2me | Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle
-- name    : QRandSelfRed_Oracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:06.822756+00:00
-- url     : https://prove2.me/theorems/9ae4280a-2614-50bb-832b-5b565d107240
-- title:
--   The oracles U_M and U_𝒪, linear-problem algorithms, the Appendix B unitary oracle and p_z, coherent entry-access algorithms, and the bound predicates of Theorem 4.1 and Corollary 4.2
-- statement:
--   Field elements are stored in $k$ qubits through an injective encoding and indices $i\in[n]$ in $l$ qubits (`FieldLayout`, chosen by the algorithm, which receives the field as a public parameter). `UMmat L M` is $U_M:|i,j,\beta\rangle\mapsto|i,j,\beta+M_{ij}\rangle$ and `UOmat L 𝒪` is $U_{\mathcal O}:|z,y\rangle\mapsto|z,y+\mathcal O(z)\rangle$ (p. 15), both acting as the identity on strings that encode nothing. A `LinAlg` is a randomized algorithm for $x\mapsto Mx$: a layout, an output register of $n$ field registers and, for each input $x$, a randomized circuit started from $|0\cdots0\rangle$; `successProb` is $\Pr[\mathcal R^{\mathcal O,M}(x)=Mx]$.
--
--   Appendix B (pp. 35-36): a unitary oracle $V$ on $\mathbb F^n\otimes\mathbb F^n\otimes(\mathbb C^2)^{\otimes w}$ is queried through `UOBmat`; `CleanForm V` says $V|z,0,0\rangle=|z\rangle\sum_y\alpha_{z,y}|y\rangle|\gamma_{z,y}\rangle$; `pCorrect M V z` $=p_z=\|(I\otimes|Mz\rangle\langle Mz|\otimes I)V|z,0,0\rangle\|^2$ and `avgCorrect` $=\mathbb E_z[p_z]$ (Eq. (3)). `QAlgM` is a quantum algorithm with coherent entry access to $M$ only (Corollary B.2), run on its input $z$; `Circ.gates` $=$ elementary gates $+$ $U_M$ queries.
--
--   `Thm41Bounds C n q b κ T ε nO nM time` states the three bounds of Theorem 4.1 (both time forms) with $F=(q/\varepsilon)^{C\log_2(1/\varepsilon)}$ and $\widetilde O$ hiding $(\log_2(2+n+q+1/\varepsilon))^C$. `Cor42Bounds c C …` states the four clauses of Corollary 4.2, with $\Theta$ read as "within the factor $c$".
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Section 3.4, Theorem 4.1, Corollary 4.2, Appendix B, p. 15

import Definitions.hex_bb.hex_7a.Def_QRandSelfRed_Circuit

/-!
# The input oracles `U_M`, `U_𝒪`, reductions for linear problems, and their bounds

arXiv:2609.39823v1, Section 3.4, p. 15:
`U_M : |i, j, β⟩ ↦ |i, j, β + M_{ij}⟩` (`i, j ∈ [n]`, `β ∈ 𝔽`) and
`U_𝒪 : |z, y⟩ ↦ |z, y + 𝒪(z)⟩` (`z, y ∈ 𝔽^n`); Appendix B, pp. 35-36, for a unitary
average-case oracle `U_𝒪|z⟩|0⟩|0⟩ = |z⟩ Σ_y α_{z,y}|y⟩|γ_{z,y}⟩`, `p_z = |α_{z,Mz}|²`,
Eq. (3): `E_z[p_z] ≥ ε`; Theorem 4.1 and Corollary 4.2, p. 21; Corollary B.2, p. 40.

Register layout. A field element is stored in `k` qubits through an injective encoding
`fenc : 𝔽 → (Fin k → Bool)`, an index `i ∈ [n]` in `l` qubits through an injective
`ienc`. The layout is chosen by the algorithm (it receives the field as a public parameter, as
"a standard representation of `𝔽`"); the oracles act on code words as displayed above and as
the identity on strings that encode nothing (`embedCode`).
-/

namespace QRandSelfRed

open Matrix

/-- A register layout for field elements and indices in `[n]`. -/
structure FieldLayout (𝔽 : Type) (n : ℕ) where
  /-- Qubits per field element. -/
  k : ℕ
  /-- Encoding of a field element. -/
  fenc : 𝔽 → Fin k → Bool
  fenc_inj : Function.Injective fenc
  /-- Qubits per index. -/
  l : ℕ
  /-- Encoding of an index `i ∈ [n]`. -/
  ienc : Fin n → Fin l → Bool
  ienc_inj : Function.Injective ienc

variable {𝔽 : Type} {n : ℕ}

/-- Wire labels of a `U_M` query: row index, column index, one field register. -/
abbrev MWires (L : FieldLayout 𝔽 n) : Type := (Fin L.l ⊕ Fin L.l) ⊕ Fin L.k

/-- Wire labels of a `U_𝒪` query (Section 4): input vector `z`, output vector `y`. -/
abbrev OWires (L : FieldLayout 𝔽 n) : Type := (Fin n × Fin L.k) ⊕ (Fin n × Fin L.k)

/-- Bits of a vector `z ∈ 𝔽^n`: field register `i` holds `fenc (z i)`. -/
def encVec (L : FieldLayout 𝔽 n) (z : Fin n → 𝔽) : Fin n × Fin L.k → Bool :=
  fun p => L.fenc (z p.1) p.2

/-- Bits of a `U_M` basis state `|i, j, β⟩`. -/
def encM (L : FieldLayout 𝔽 n) : (Fin n × Fin n) × 𝔽 → MWires L → Bool :=
  fun p => Sum.elim (Sum.elim (L.ienc p.1.1) (L.ienc p.1.2)) (L.fenc p.2)

/-- Bits of a `U_𝒪` basis state `|z, y⟩`. -/
def encO (L : FieldLayout 𝔽 n) : (Fin n → 𝔽) × (Fin n → 𝔽) → OWires L → Bool :=
  fun p => Sum.elim (encVec L p.1) (encVec L p.2)

/-- The matrix-entry oracle `U_M : |i, j, β⟩ ↦ |i, j, β + M_{ij}⟩` (p. 15). -/
noncomputable def UMmat [Add 𝔽] (L : FieldLayout 𝔽 n) (M : Matrix (Fin n) (Fin n) 𝔽) :
    Matrix (MWires L → Bool) (MWires L → Bool) ℂ :=
  embedCode (encM L) (permMat (fun p : (Fin n × Fin n) × 𝔽 => (p.1, p.2 + M p.1.1 p.1.2)))

/-- The oracle `U_𝒪 : |z, y⟩ ↦ |z, y + 𝒪(z)⟩` of a deterministic oracle `𝒪` (p. 15). -/
noncomputable def UOmat [Add 𝔽] (L : FieldLayout 𝔽 n) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) :
    Matrix (OWires L → Bool) (OWires L → Bool) ℂ :=
  embedCode (encO L) (permMat (fun p : (Fin n → 𝔽) × (Fin n → 𝔽) => (p.1, p.2 + O p.1)))

/-- The event "the output register `out` holds the encoding of `y`". -/
def outputIs {W k : ℕ} (out : Fin n × Fin k ↪ Fin W) (fenc : 𝔽 → Fin k → Bool)
    (y : Fin n → 𝔽) : (Fin W → Bool) → Prop :=
  fun s => ∀ p : Fin n × Fin k, s (out p) = fenc (y p.1) p.2

/-- A randomized quantum oracle algorithm for the linear problem `x ↦ Mx` with oracles `U_M`
and `U_𝒪` (Theorem 4.1): a layout, a width, an output register of `n` field registers, and
for every input `x` (public input, compiled into the circuits) a randomized circuit started
on the all-zero state. -/
structure LinAlg (𝔽 : Type) (n : ℕ) where
  L : FieldLayout 𝔽 n
  W : ℕ
  out : Fin n × Fin L.k ↪ Fin W
  alg : (Fin n → 𝔽) → RandCirc W (MWires L) (OWires L)

/-- `Pr[ℛ^{𝒪,M}(x) = Mx]`, over the seed and the final measurement. -/
noncomputable def LinAlg.successProb [Field 𝔽] (A : LinAlg 𝔽 n)
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (x : Fin n → 𝔽) : ℝ :=
  (A.alg x).prob (UMmat A.L M) (UOmat A.L O) (zeroStr A.W) (outputIs A.out A.L.fenc (M *ᵥ x))

/-! ### Appendix B: unitary average-case oracles -/

/-- Wire labels of a query to a unitary oracle with `w` workspace qubits (Appendix B):
input vector, output vector, workspace. -/
abbrev OWiresB (L : FieldLayout 𝔽 n) (w : ℕ) : Type := OWires L ⊕ Fin w

/-- Basis states of the Appendix B oracle: `((z, y), γ)` with `z, y ∈ 𝔽^n` and a workspace
string `γ`. -/
abbrev OBasis (𝔽 : Type) (n w : ℕ) : Type := ((Fin n → 𝔽) × (Fin n → 𝔽)) × (Fin w → Bool)

/-- Bits of a basis state `|z, y, γ⟩`. -/
def encOB (L : FieldLayout 𝔽 n) (w : ℕ) : OBasis 𝔽 n w → OWiresB L w → Bool :=
  fun p => Sum.elim (encO L p.1) p.2

/-- The query gate of a unitary oracle `V` on `𝔽^n ⊗ 𝔽^n ⊗ (ℂ²)^{⊗w}`. -/
noncomputable def UOBmat (L : FieldLayout 𝔽 n) (w : ℕ) (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ) :
    Matrix (OWiresB L w → Bool) (OWiresB L w → Bool) ℂ :=
  embedCode (encOB L w) V

/-- The clean input `|z, 0, 0⟩`. -/
def cleanIn [Zero 𝔽] {w : ℕ} (z : Fin n → 𝔽) : OBasis 𝔽 n w := ((z, 0), fun _ => false)

/-- Appendix B's form of the clean action, `U_𝒪|z⟩|0⟩|0⟩ = |z⟩ Σ_y α_{z,y}|y⟩|γ_{z,y}⟩`:
the input register is unchanged on clean inputs. -/
def CleanForm [Zero 𝔽] {w : ℕ} (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ) : Prop :=
  ∀ (z z' y : Fin n → 𝔽) (γ : Fin w → Bool), z' ≠ z → V ((z', y), γ) (cleanIn z) = 0

/-- `p_z = ‖(I ⊗ |Mz⟩⟨Mz| ⊗ I) U_𝒪 |z, 0, 0⟩‖²` (Appendix B, p. 35-36): the probability that
measuring the output register after one clean use gives `Mz`. -/
noncomputable def pCorrect [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {w : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ)
    (z : Fin n → 𝔽) : ℝ :=
  ∑ z' : Fin n → 𝔽, ∑ γ : Fin w → Bool, ‖V ((z', M *ᵥ z), γ) (cleanIn z)‖ ^ 2

/-- `E_{z ∼ 𝔽^n}[p_z]`, the left side of Eq. (3), p. 36. -/
noncomputable def avgCorrect [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {w : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ) : ℝ :=
  (∑ z : Fin n → 𝔽, pCorrect M V z) / (Fintype.card (Fin n → 𝔽) : ℝ)

/-- A randomized quantum algorithm for `x ↦ Mx` with oracles `U_M` and a unitary oracle with
`w` workspace qubits, which it may also apply inversely (Theorem B.1). -/
structure LinAlgB (𝔽 : Type) (n w : ℕ) where
  L : FieldLayout 𝔽 n
  W : ℕ
  out : Fin n × Fin L.k ↪ Fin W
  alg : (Fin n → 𝔽) → RandCirc W (MWires L) (OWiresB L w)

/-- `Pr[ℛ^{U_𝒪,M}(x) = Mx]` for a unitary oracle `V`; it includes the oracle's internal
randomness and measurements, which are part of the unitary. -/
noncomputable def LinAlgB.successProb [Field 𝔽] {w : ℕ} (A : LinAlgB 𝔽 n w)
    (M : Matrix (Fin n) (Fin n) 𝔽) (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ)
    (x : Fin n → 𝔽) : ℝ :=
  (A.alg x).prob (UMmat A.L M) (UOBmat A.L w V) (zeroStr A.W) (outputIs A.out A.L.fenc (M *ᵥ x))

/-! ### Corollary B.2: quantum algorithms with coherent entry access -/

/-- A quantum algorithm with coherent entry access to `M` only (Corollary B.2): one circuit
(measurements deferred) on `W` qubits, run on its input `z` written in the input register,
its answer read from the output register. It must not use the second oracle slot. -/
structure QAlgM (𝔽 : Type) (n : ℕ) where
  L : FieldLayout 𝔽 n
  W : ℕ
  inp : Fin n × Fin L.k ↪ Fin W
  out : Fin n × Fin L.k ↪ Fin W
  circ : Circ W (MWires L) (OWires L)

/-- `Pr[𝒜(z) = Mz]` (the second slot is never used; it is interpreted as the identity). -/
noncomputable def QAlgM.prob [Field 𝔽] (A : QAlgM 𝔽 n) (M : Matrix (Fin n) (Fin n) 𝔽)
    (z : Fin n → 𝔽) : ℝ :=
  outProb (Circ.run (UMmat A.L M) 1 A.circ (loadStr A.inp (encVec A.L z)))
    (outputIs A.out A.L.fenc (M *ᵥ z))

/-- Gate complexity of a circuit with coherent entry access: elementary gates plus `U_M`
queries, each query one gate. -/
def Circ.gates {W : ℕ} {ι₀ ι₁ : Type} (C : Circ W ι₀ ι₁) : ℕ := C.nElem + C.nM

/-- `Pr[ℬ(x) = Mx]` for an algorithm `ℬ` that uses only `U_M` (second slot the identity). -/
noncomputable def LinAlg.successProbM [Field 𝔽] (A : LinAlg 𝔽 n)
    (M : Matrix (Fin n) (Fin n) 𝔽) (x : Fin n → 𝔽) : ℝ :=
  (A.alg x).prob (UMmat A.L M) 1 (zeroStr A.W) (outputIs A.out A.L.fenc (M *ᵥ x))

/-! ### The resource bounds of Theorem 4.1 and Corollary 4.2 (p. 21) -/

/-- The three resource bounds of Theorem 4.1 (p. 21), both forms of the time bound, with the
universal constant `C` (multiplicative constant, exponent constant of `(q/ε)^{O(log 1/ε)}`,
polylog exponent); `Õ` hides `polylog(n, q, 1/ε)`:
* `U_𝒪`-queries `≤ C · (q/ε)^{C log(1/ε)} √(n/b) · polylog`;
* `U_M`-queries `≤ C · ((q/ε)^{C log(1/ε)} n^{3/2}/√b + n√(bκ)) · polylog`;
* time `≤ C · ((q/ε)^{C log(1/ε)} T √(n/b) + Ψ(n,b,κ) √(n/b)) · polylog`;
* time `≤ C · ((q/ε)^{C log(1/ε)} T √(n/b) + (n/κ)^{3/2} √(n/b) + n√(bκ)) · polylog`. -/
def Thm41Bounds (C : ℝ) (n q b κ T : ℕ) (ε : ℝ) (nO nM time : ℕ) : Prop :=
  (nO : ℝ) ≤ C * (qeFactor C q ε * Real.sqrt ((n : ℝ) / b)) *
      polylog C ((n : ℝ) + q + 1 / ε) ∧
  (nM : ℝ) ≤ C * (qeFactor C q ε * (n : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt b +
      (n : ℝ) * Real.sqrt ((b : ℝ) * κ)) * polylog C ((n : ℝ) + q + 1 / ε) ∧
  (time : ℝ) ≤ C * (qeFactor C q ε * T * Real.sqrt ((n : ℝ) / b) +
      Psi n b κ * Real.sqrt ((n : ℝ) / b)) * polylog C ((n : ℝ) + q + 1 / ε) ∧
  (time : ℝ) ≤ C * (qeFactor C q ε * T * Real.sqrt ((n : ℝ) / b) +
      ((n : ℝ) / κ) ^ ((3 : ℝ) / 2) * Real.sqrt ((n : ℝ) / b) +
      (n : ℝ) * Real.sqrt ((b : ℝ) * κ)) * polylog C ((n : ℝ) + q + 1 / ε)

/-- Regime (i) of Corollary 4.2: `n ≤ T ≤ n^{3/2}`, `b = Θ(T^{4/3}/n)`, `κ = Θ(n/T^{2/3})`,
with `Θ` read as "within the factor `c`". -/
def Cor42RegimeI (c : ℝ) (n b κ T : ℕ) : Prop :=
  (n : ℝ) ≤ T ∧ (T : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) ∧
  (T : ℝ) ^ ((4 : ℝ) / 3) / (c * n) ≤ b ∧ (b : ℝ) ≤ c * (T : ℝ) ^ ((4 : ℝ) / 3) / n ∧
  (n : ℝ) / (c * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤ κ ∧ (κ : ℝ) ≤ c * n / (T : ℝ) ^ ((2 : ℝ) / 3)

/-- Regime (iii) of Corollary 4.2: `T > n^{3/2}`, `b = n`, `κ = 1`. -/
def Cor42RegimeIII (n b κ T : ℕ) : Prop :=
  (n : ℝ) ^ ((3 : ℝ) / 2) < T ∧ b = n ∧ κ = 1

/-- The four clauses of Corollary 4.2 (p. 21) for an algorithm run with parameters `b, κ`
and oracle cost `T`, with universal constant `C` (depending only on the `Θ`-factor `c`):
(i) in regime (i): `U_𝒪 ≤ Õ(F n/T^{2/3})`, `U_M ≤ Õ(F n²/T^{2/3} + nT^{1/3})`,
time `≤ Õ(F nT^{1/3})`; (ii) in regime (i) or (iii), i.e. throughout `T ≥ n` with the
corollary's choices of `b, κ`: `U_M ≤ Õ(F nT^{1/3})`; (iii) in regime (iii): `U_𝒪 ≤ Õ(F)`,
`U_M ≤ Õ(F n + n^{3/2})`, time `≤ Õ(F T)`; (iv) for `n ≤ T ≤ cn` and `b, κ` within the factor
`c` of `n^{1/3}`: time and `U_M ≤ Õ(F n^{4/3})`. Here `F = (q/ε)^{C log(1/ε)}`. -/
def Cor42Bounds (c C : ℝ) (n q b κ T : ℕ) (ε : ℝ) (nO nM time : ℕ) : Prop :=
  let F := qeFactor C q ε
  let P := polylog C ((n : ℝ) + q + 1 / ε)
  (Cor42RegimeI c n b κ T →
      (nO : ℝ) ≤ C * (F * n / (T : ℝ) ^ ((2 : ℝ) / 3)) * P ∧
      (nM : ℝ) ≤ C * (F * (n : ℝ) ^ 2 / (T : ℝ) ^ ((2 : ℝ) / 3) +
        n * (T : ℝ) ^ ((1 : ℝ) / 3)) * P ∧
      (time : ℝ) ≤ C * (F * n * (T : ℝ) ^ ((1 : ℝ) / 3)) * P) ∧
  (Cor42RegimeI c n b κ T ∨ Cor42RegimeIII n b κ T →
      (nM : ℝ) ≤ C * (F * n * (T : ℝ) ^ ((1 : ℝ) / 3)) * P) ∧
  (Cor42RegimeIII n b κ T →
      (nO : ℝ) ≤ C * F * P ∧
      (nM : ℝ) ≤ C * (F * n + (n : ℝ) ^ ((3 : ℝ) / 2)) * P ∧
      (time : ℝ) ≤ C * (F * T) * P) ∧
  ((n : ℝ) ≤ T ∧ (T : ℝ) ≤ c * n ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) / c ≤ b ∧ (b : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) / c ≤ κ ∧ (κ : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 3) →
      (time : ℝ) ≤ C * (F * (n : ℝ) ^ ((4 : ℝ) / 3)) * P ∧
      (nM : ℝ) ≤ C * (F * (n : ℝ) ^ ((4 : ℝ) / 3)) * P)

end QRandSelfRed


