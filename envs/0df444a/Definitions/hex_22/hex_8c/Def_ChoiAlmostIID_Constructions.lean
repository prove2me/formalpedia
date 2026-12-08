-- Prove2me | Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions
-- name    : ChoiAlmostIID_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:52.362645+00:00
-- url     : https://prove2.me/theorems/228cb530-1d9f-5a9c-bb90-44e0760865e6
-- title:
--   The defect mixture (60), the coherent-defect example (64), the product tests and the space $\mathcal W$ of Proposition 4, the block channel (145), the outer-code composite of Proposition 5
-- statement:
--   * (60): $\mathcal N=\frac1{n!}\sum_{\pi}\mathcal U^\pi\circ(\Phi^{\otimes(n-r)}\otimes\mathcal D^{(r)})\circ\mathcal U^{\pi,\dagger}$, $\Phi^{\otimes(n-r)}$ on the first $n-r$ sites.
--   * (64): $V|\psi\rangle=|\psi\rangle|0\rangle$, $W|\psi\rangle=|\psi\rangle|1\rangle$ on $\mathbb C^2$, $K=\frac1{\sqrt2}(W\otimes V-V\otimes W)$.
--   * (81)-(82): $R_S=\bigotimes_j(1_j-T_j\text{ if }j\in S,\ T_j\text{ else})$; $\mathcal W=\operatorname{span}\{|\theta\rangle_{F^c}\otimes|\omega_F\rangle:|F|\le r\}$.
--   * (145): $\mathcal M^{(m)}(\rho)=\mathcal D^{\otimes m}[\mathrm{Tr}_{B^s}\mathcal N^{(n)}(\mathcal E^{\otimes m}(\rho)\otimes\varphi^{\otimes s})]$ with $n=mk+s$: block $i$ on positions $ik,\dots,ik+k-1$, the $s$ padding positions last.
--   * Proposition 5: $Q^m=((\mathbb C^2)^{\otimes\ell})^{\otimes m}$ identified with $\ell m$ qubits labelled (block, qubit), and the composite $\mathcal R\circ\mathcal M^{(m)}\circ\mathrm{Ad}_U$.
-- source:
--   arXiv:2610.00442v1, Example (b), (c), p. 14; Proposition 4, Eqs. (81)-(82), p. 18; Lemma 3, Eq. (145), p. 26; Proposition 5, p. 26

import Mathlib
import Definitions.hex_03.hex_72.Def_ChoiAlmostIID_Systems

open Matrix
open scoped ComplexOrder

namespace ChoiAlmostIID

/-!
# Constructions used in the statements: the defect mixture (60), the coherent-defect example (64),
the product tests and defect subspace of Proposition 4, the block channel (145) and the
outer-code composite of Proposition 5

Ye, Bergh, Datta, arXiv:2610.00442v1, Example (b), (c) (p. 14), Proposition 4 (pp. 17-18),
Lemma 3 (p. 26), Proposition 5 (p. 26).
-/

variable {a b q : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype q] [DecidableEq q]

/-- A map `F : ℒ(A^p ⊗ A^q) → ℒ(B^p ⊗ B^q)` acting on the first `p` and the last `q` of the
`n = p + q` sites (through `splitAt`). -/
def liftSplit {n p r : ℕ} (h : n = p + r) (F : SupOp ((Fin p → a) × (Fin r → a))
    ((Fin p → b) × (Fin r → b))) : SupOp (Fin n → a) (Fin n → b) :=
  fun X => (F (X.submatrix (splitAt h a).symm (splitAt h a).symm)).submatrix (splitAt h b)
    (splitAt h b)

/-- Example (b), Eq. (60), p. 14: the convex mixture with `r` defects,
`𝒩 = (1/n!) Σ_{π ∈ S_n} 𝒰^π_{B^n} ∘ (Φ^{⊗(n−r)} ⊗ 𝒟^{(r)}) ∘ 𝒰^{π,†}_{A^n}`, with
`𝒰^π(·) = U^π(·)U^{π†}`, `𝒰^{π,†}(·) = U^{π†}(·)U^π`; `Φ^{⊗(n−r)}` acts on the first `n − r` sites
and `𝒟^{(r)}` on the last `r` sites. -/
noncomputable def defectMixture (Φ : SupOp a b) {n r : ℕ} (hr : r ≤ n)
    (D : SupOp (Fin r → a) (Fin r → b)) : SupOp (Fin n → a) (Fin n → b) :=
  fun X => ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
    permConj π (liftSplit (Nat.sub_add_cancel hr).symm (tensorMap (tensorPowMap Φ (n - r)) D)
      ((permMat π)ᴴ * X * permMat π))

/-- Example (c), p. 14: the isometry `V : A → A ⊗ E`, `V|ψ⟩ = |ψ⟩|0⟩`, with `A = E = ℂ²`. -/
def exV : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p j => if p.1 = j ∧ p.2 = 0 then 1 else 0

/-- Example (c), p. 14: the isometry `W : A → A ⊗ E`, `W|ψ⟩ = |ψ⟩|1⟩`. -/
def exW : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p j => if p.1 = j ∧ p.2 = 1 then 1 else 0

/-- Example (c), Eq. (64), p. 14: `K = (1/√2)(W ⊗ V − V ⊗ W) : A² → (A ⊗ E)²`, site `0` first. -/
noncomputable def exK : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun y x => ((Real.sqrt 2 : ℂ))⁻¹ *
    (exW (y 0) (x 0) * exV (y 1) (x 1) - exV (y 0) (x 0) * exW (y 1) (x 1))

/-- Proposition 4, Eq. (81), p. 18: the product POVM element
`R_S = ⊗_j R_{j,S}`, `R_{j,S} = 1_j − T_j` for `j ∈ S` and `T_j` for `j ∉ S`. -/
def productPOVM {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (T : Fin m → Matrix ι ι ℂ)
    (S : Finset (Fin m)) : Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  piTensor fun j => if j ∈ S then 1 - T j else T j

/-- Proposition 4, Eq. (82), p. 18: `𝒲 = span{|θ⟩_{F^c} ⊗ |ω_F⟩ : F ⊆ [m], |F| ≤ r,
|ω_F⟩ ∈ ℋ_F}`, tensor factors in their original order. -/
noncomputable def defectSpaceW {ι : Type} [Fintype ι] {m : ℕ} (θ : Fin m → ι → ℂ) (r : ℕ) :
    Submodule ℂ ((Fin m → ι) → ℂ) :=
  Submodule.span ℂ {v | ∃ F : Finset (Fin m), F.card ≤ r ∧ ∃ ω : (F → ι) → ℂ,
    v = fun x => (∏ j ∈ Fᶜ, θ j (x j)) * ω (fun j => x j)}

/-- Lemma 3, p. 26: the fixed grouping of `n = m k + s` sites into `m` consecutive blocks of `k`
sites followed by the `s` padding sites (positions `i k, …, i k + k − 1` form block `i`; the last
`s` positions are the padding):
`(Fin n → a) ≃ (Fin m → Fin k → a) × (Fin s → a)`. -/
def blockEquiv {n m k s : ℕ} (h : n = m * k + s) (a : Type) :
    (Fin n → a) ≃ (Fin m → Fin k → a) × (Fin s → a) :=
  (Equiv.arrowCongr ((finCongr h).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))))
      (Equiv.refl a)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))

/-- Lemma 3, Eq. (145), p. 26: the induced block channel
`ℳ^{(m)}(ρ) = 𝒟^{⊗m}[Tr_{B^s} 𝒩^{(n)}(ℰ^{⊗m}(ρ) ⊗ φ_A^{⊗s})]`, `φ_A = |φ⟩⟨φ|`, where `B^s` are
the final `s` output systems (discarded). -/
noncomputable def blockChannel {n m k s : ℕ} (h : n = m * k + s) (E : SupOp q (Fin k → a))
    (D : SupOp (Fin k → b) q) (N : SupOp (Fin n → a) (Fin n → b)) (φ : a → ℂ) :
    SupOp (Fin m → q) (Fin m → q) :=
  fun X =>
    tensorPowMap D m (WildeQIT.partialTraceRight
      ((N ((Matrix.kroneckerMap (· * ·) (tensorPowMap E m X) (tensorPow s (ketBra φ φ))).submatrix
          (blockEquiv h a) (blockEquiv h a))).submatrix (blockEquiv h b).symm
        (blockEquiv h b).symm))

/-- Proposition 5, p. 26: the identification of `Q^m = ((ℂ²)^{⊗ℓ})^{⊗m}` with `ℓ m` qubits
labelled `(i, j)` (block `i`, qubit `j` of the block). -/
def qubitsEquiv (m ℓ : ℕ) : (Fin m × Fin ℓ → Fin 2) ≃ (Fin m → Fin ℓ → Fin 2) :=
  Equiv.curry _ _ _

/-- Proposition 5, p. 26: the composite `ℛ ∘ ℳ^{(m)} ∘ Ad_U`, with the code `U : M → Q^m` and the
recovery `ℛ` written on the `ℓ m` qubits and `ℳ^{(m)}` on `Q^m`. -/
def outerComposite {M : Type} [Fintype M] [DecidableEq M] {m ℓ : ℕ}
    (R : SupOp (Fin m × Fin ℓ → Fin 2) M) (Mm : SupOp (Fin m → Fin ℓ → Fin 2) (Fin m → Fin ℓ → Fin 2))
    (U : Matrix (Fin m × Fin ℓ → Fin 2) M ℂ) : SupOp M M :=
  fun X => R ((Mm ((adMap U X).submatrix (qubitsEquiv m ℓ).symm (qubitsEquiv m ℓ).symm)).submatrix
    (qubitsEquiv m ℓ) (qubitsEquiv m ℓ))

end ChoiAlmostIID


