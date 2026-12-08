-- Prove2me | Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure
-- name    : DistMonogamy_Erasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:48.396704+00:00
-- url     : https://prove2.me/theorems/f185d947-7e9c-549a-9cba-a00bd25c87bc
-- title:
--   The quantum erasure channel $\mathcal N_\lambda$, the state $\rho^\lambda$ of Eq. (1), the projector $\Pi_C$, the qubit amplitude-damping channel and the noisy channels of Corollary 12
-- statement:
--   - The **quantum erasure channel** with input $\mathbb C^d$ and **transmission probability** $\lambda$ is $\mathcal N_\lambda:\mathbb C^d\to\mathbb C^d\oplus\mathbb C|e\rangle$, $\rho\mapsto\lambda\rho\oplus(1-\lambda)\operatorname{Tr}(\rho)\,|e\rangle\langle e|$: it transmits its input with probability $\lambda$ and otherwise replaces it by an orthogonal erasure flag $|e\rangle$ (its erasure probability is $1-\lambda$).
--   - The state of Eq. (1): with $R\cong\mathbb C^d$, $B\cong C\oplus F$, $C\cong R$ and $F=\operatorname{span}\{|e\rangle\}$,
--   $$\rho^\lambda_{RB}=\lambda\,\phi_{RC}+(1-\lambda)\frac{I_R}{d}\otimes|e\rangle\langle e|_F,\qquad \phi_{RC}=\tfrac1d\textstyle\sum_{i,j}|ii\rangle\langle jj|.$$
--   - $\Pi_C$ is the projector of $D\cong C\oplus F$ onto the $d$-dimensional subspace $C$.
--   - The **qubit amplitude-damping channel** with damping parameter $\eta$ is $\rho\mapsto K_0\rho K_0^\dagger+K_1\rho K_1^\dagger$ with $K_0=|0\rangle\langle0|+\sqrt{1-\eta}\,|1\rangle\langle1|$ and $K_1=\sqrt\eta\,|0\rangle\langle1|$.
--   - The **noisy channels of Corollary 12** are the erasure channels (any input dimension $\dim$, noise parameter = erasure probability $e$, i.e. $\mathcal N_{1-e}$) and the qubit amplitude-damping channels (noise parameter = damping $\eta$).
--
--   **Formalization Note** The output $\mathbb C^d\oplus\mathbb C|e\rangle$ is the index type `Fin d ⊕ Unit` (`Sum.inl` = the subspace $C$, `Sum.inr` = the flag); $\mathcal N_\lambda(\rho)$ is the block matrix `fromBlocks (λ•ρ) 0 0 ((1−λ) Tr ρ)`. `rhoLam d λ` is Eq. (1) written out entrywise on $R\otimes B$ = `Fin d × (Fin d ⊕ Unit)`; it equals the Choi state of $\mathcal N_\lambda$ (as the paper states), but it is defined by the formula because Lemmas 7, 8 and Proposition 9 use $\rho^\lambda$. The Kraus form of the AD channel is the standard one of Nielsen–Chuang [23] (the paper does not print it). `NoisySpec` is a label (erasure of input dimension `dim` and erasure probability `e`, or AD with damping `η`) with its input/output systems, its noise parameter and its channel; the probabilities are not constrained by the definition (the theorems constrain them).
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, p. 1 (erasure channel), Eq. (1), p. 2; Proposition 9 and Eq. (4), pp. 3–4 (Π_C); Discussions, p. 5 and Corollary 12, p. 6 (AD channel)

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

/-!
The quantum erasure channel, its Choi state `ρ^λ` (Eq. (1)) and the qubit amplitude-damping
channel (Ahmed–Smith, arXiv:2607.08591v2, p. 1–2 and p. 5–6).

The erasure channel `N_λ` with input `ℂ^d` has output `ℂ^d ⊕ ℂ|e⟩` (index type `Fin d ⊕ Unit`;
the summand `Fin d` is the subspace `C ≅ ℂ^d`, the summand `Unit` the erasure flag `F`). It is
parametrized by its **transmission probability** `λ` (erasure probability `1 − λ`).
-/

namespace DistMonogamy

/-- The quantum erasure channel `N_λ : ℂ^d → ℂ^d ⊕ ℂ|e⟩`,
`ρ ↦ λ ρ ⊕ (1 − λ) (Tr ρ) |e⟩⟨e|`, with transmission probability `lam` (p. 1). -/
noncomputable def erasureChannel (d : ℕ) (lam : ℝ) : MatrixMap (Fin d) (Fin d ⊕ Unit) ℂ where
  toFun ρ := Matrix.fromBlocks ((lam : ℂ) • ρ) 0 0 (Matrix.of fun _ _ => ((1 - lam : ℝ) : ℂ) * ρ.trace)
  map_add' ρ σ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.trace_add, mul_add]
  map_smul' c ρ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.trace_smul] <;> ring

/-- The state `ρ^λ_{RB} = λ ϕ_{RC} + (1 − λ) I_R/d ⊗ |e⟩⟨e|_F` of Eq. (1), on `R ⊗ B` with
`R ≅ ℂ^d`, `B ≅ C ⊕ F`, `C ≅ R` and `F = span{|e⟩}` (index type `Fin d × (Fin d ⊕ Unit)`;
`ϕ_{RC} = (1/d) ∑_{i,j} |ii⟩⟨jj|`). -/
noncomputable def rhoLam (d : ℕ) (lam : ℝ) :
    Matrix (Fin d × (Fin d ⊕ Unit)) (Fin d × (Fin d ⊕ Unit)) ℂ :=
  fun x y =>
    match x.2, y.2 with
    | Sum.inl c, Sum.inl c' =>
        if x.1 = c ∧ y.1 = c' then (lam : ℂ) / (d : ℂ) else 0
    | Sum.inr _, Sum.inr _ =>
        if x.1 = y.1 then ((1 - lam : ℝ) : ℂ) / (d : ℂ) else 0
    | _, _ => 0

/-- The projector `Π_C` of `D ≅ C ⊕ F` onto the `d`-dimensional non-erasure subspace `C`. -/
def projC (d : ℕ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => 0))

/-- Kraus operators of the qubit amplitude-damping channel with damping parameter `η`:
`K₀ = |0⟩⟨0| + √(1−η) |1⟩⟨1|`, `K₁ = √η |0⟩⟨1|` (standard form, Nielsen–Chuang [23]). -/
noncomputable def ampDampKraus (η : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - η) : ℂ)], !![0, (Real.sqrt η : ℂ); 0, 0]]

/-- The qubit amplitude-damping channel `ρ ↦ K₀ ρ K₀† + K₁ ρ K₁†` with damping parameter `η`
(its noise parameter, p. 5–6). -/
noncomputable def ampDampChannel (η : ℝ) : MatrixMap (Fin 2) (Fin 2) ℂ :=
  MatrixMap.of_kraus (ampDampKraus η) (ampDampKraus η)

/-- The noisy channels of Corollary 12 (Appendix B, p. 6): an erasure channel with input
`ℂ^dim` and **erasure probability** `e`, or a qubit amplitude-damping channel with damping `η`. -/
inductive NoisySpec where
  /-- The erasure channel with input dimension `dim` and erasure probability `e`. -/
  | erasure (dim : ℕ) (e : ℝ)
  /-- The qubit amplitude-damping channel with damping parameter `η`. -/
  | ampDamp (η : ℝ)

namespace NoisySpec

/-- Input system (index type). -/
def In : NoisySpec → Type
  | erasure dim _ => Fin dim
  | ampDamp _ => Fin 2

/-- Output system (index type). -/
def Out : NoisySpec → Type
  | erasure dim _ => Fin dim ⊕ Unit
  | ampDamp _ => Fin 2

instance instFintypeIn (r : NoisySpec) : Fintype r.In :=
  match r with
  | erasure dim _ => (inferInstance : Fintype (Fin dim))
  | ampDamp _ => (inferInstance : Fintype (Fin 2))

instance instDecEqIn (r : NoisySpec) : DecidableEq r.In :=
  match r with
  | erasure dim _ => (inferInstance : DecidableEq (Fin dim))
  | ampDamp _ => (inferInstance : DecidableEq (Fin 2))

instance instFintypeOut (r : NoisySpec) : Fintype r.Out :=
  match r with
  | erasure dim _ => (inferInstance : Fintype (Fin dim ⊕ Unit))
  | ampDamp _ => (inferInstance : Fintype (Fin 2))

instance instDecEqOut (r : NoisySpec) : DecidableEq r.Out :=
  match r with
  | erasure dim _ => (inferInstance : DecidableEq (Fin dim ⊕ Unit))
  | ampDamp _ => (inferInstance : DecidableEq (Fin 2))

/-- The noise parameter: the erasure probability, resp. the damping parameter. -/
def noise : NoisySpec → ℝ
  | erasure _ e => e
  | ampDamp η => η

/-- `r` is an erasure channel (with some input dimension and erasure probability). -/
def IsErasure : NoisySpec → Prop
  | erasure _ _ => True
  | ampDamp _ => False

/-- The input dimension (`2` for the qubit amplitude-damping channel). -/
def dim : NoisySpec → ℕ
  | erasure d _ => d
  | ampDamp _ => 2

/-- The channel: erasure probability `e` is transmission probability `1 − e`. -/
noncomputable def channel : (r : NoisySpec) → MatrixMap r.In r.Out ℂ
  | erasure dim e => erasureChannel dim (1 - e)
  | ampDamp η => ampDampChannel η

end NoisySpec

end DistMonogamy


