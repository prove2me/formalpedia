-- Prove2me | Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
-- name    : RenyiNonaddAllP_Antisym
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:07.509502+00:00
-- url     : https://prove2.me/theorems/60ff2ff1-b59c-5024-9515-f52b67e1f420
-- title:
--   Antisymmetrizer $\Pi^{\mathrm{asym}}_{k,r}$ (56), postprocessing channel $\mathcal E_{k,r}$ (12), Slater vectors (59), $\Theta_n=\mathcal E_{k,r}\circ\Phi_n$ (49)
-- statement:
--   Section I-A3 (12), p. 4 and Section V (49), (55)-(59), pp. 10-11. $(\mathbb C^k)^{\otimes r}$ has basis $|j_1\cdots j_r\rangle$, $j:\{1..r\}\to[k]$.
--
--   - $P_\pi|j_1\cdots j_r\rangle=|j_{\pi^{-1}(1)}\cdots j_{\pi^{-1}(r)}\rangle$ and $\Pi^{\mathrm{asym}}_{k,r}=\frac1{r!}\sum_{\pi\in S_r}\operatorname{sgn}(\pi)P_\pi$.
--   - $\mathcal E_{k,r}(X)=\frac{k}{\binom kr}\Pi^{\mathrm{asym}}_{k,r}(X\otimes I_k^{\otimes(r-1)})\Pi^{\mathrm{asym}}_{k,r}$, an operator on $(\mathbb C^k)^{\otimes r}$ supported on the antisymmetric subspace.
--   - The Slater vector $|v^{\mathrm{asym}}_I\rangle=\frac1{\sqrt{r!}}\sum_\pi\operatorname{sgn}(\pi)v_{i_{\pi(1)}}\otimes\cdots\otimes v_{i_{\pi(r)}}$ for $I=\{i_1<\dots<i_r\}$.
--   - $\Theta=\mathcal E_{k,r}\circ\Phi_P$.
--
--   **Formalization Note** The paper's output space $B(\mathcal A^{\mathrm{asym}}_{k,r})$ is identified, as in Appendix B (p. 20), with the operators $Y=\Pi Y\Pi$ on $(\mathbb C^k)^{\otimes r}$; the added eigenvalues are $0$, invisible to $S_p$ for $p>0$.
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel

/-!
# Antisymmetric postprocessing `E_{k,r}`

arXiv:2607.15210v2, Section I-A3 (12), p. 4; Section V (49), (55)-(61), pp. 10-11.

`(ℂᵏ)^{⊗r}` is modelled as functions on `Fin r → Fin k` (the computational basis
`|j₁ ⋯ j_r⟩ ↔ j`, tensor factor `m` ↔ coordinate `m`).

* `P_π |j₁ ⋯ j_r⟩ = |j_{π⁻¹(1)} ⋯ j_{π⁻¹(r)}⟩` and `Π^asym_{k,r} = (1/r!) Σ_π sgn(π) P_π` (56);
* `X ⊗ I_k^{⊗(r−1)}` (the first leg);
* `E_{k,r}(X) = (k / C(k,r)) Π^asym_{k,r} (X ⊗ I_k^{⊗(r−1)}) Π^asym_{k,r}` (12), (57), as an operator on
  `(ℂᵏ)^{⊗r}` supported on `A^asym_{k,r}` (the paper identifies `B(A^asym)` with the operators
  `Y = Π Y Π`, Appendix B, p. 20);
* the Slater vector `|v^asym_I⟩` (59), and `Θ_n = E_{k,r} ∘ Φ_n` (49).
-/

noncomputable section

namespace RenyiNonaddAllP

open Matrix

/-- The permutation unitary `P_π` on `(ℂᵏ)^{⊗r}`: `P_π |j⟩ = |j ∘ π⁻¹⟩`, i.e.
`(P_π)_{i,j} = 1` iff `i = j ∘ π⁻¹` ((56) context, p. 10). -/
def permOp (k r : ℕ) (π : Equiv.Perm (Fin r)) : Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ :=
  fun i j => if i = j ∘ π.symm then 1 else 0

/-- The antisymmetrizer `Π^asym_{k,r} = (1/r!) Σ_{π ∈ S_r} sgn(π) P_π` ((56), p. 10). -/
def antisymProj (k r : ℕ) : Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ :=
  ((r.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℂ) • permOp k r π

/-- `X ⊗ I_k^{⊗(r−1)}`: `X` on the first tensor factor (coordinate `0`), identity on the others
(`0` when `r = 0`). -/
def firstLeg {k : ℕ} (r : ℕ) (X : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ :=
  fun i j => if h : 0 < r then
    X (i ⟨0, h⟩) (j ⟨0, h⟩) * (if ∀ m : Fin r, m.val ≠ 0 → i m = j m then 1 else 0) else 0

/-- The postprocessing channel `E_{k,r}(X) = (k / C(k,r)) Π^asym_{k,r} (X ⊗ I_k^{⊗(r−1)}) Π^asym_{k,r}`
((12), p. 4; (57), p. 10), valued in operators on `(ℂᵏ)^{⊗r}` supported on the antisymmetric
subspace `A^asym_{k,r}`. -/
def antisymChannel (k r : ℕ) (X : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ :=
  ((k : ℂ) / (k.choose r : ℂ)) • (antisymProj k r * firstLeg r X * antisymProj k r)

/-- The Slater vector `|v^asym_I⟩ = (1/√r!) Σ_{π ∈ S_r} sgn(π) v_{i_{π(1)}} ⊗ ⋯ ⊗ v_{i_{π(r)}}`
formed from the vectors `v_i`, `i ∈ I = {i₁ < ⋯ < i_r}` ((59), p. 11; Proposition V.2). -/
def slater {k r : ℕ} (v : Fin k → Fin k → ℂ) (I : Finset (Fin k)) (hI : I.card = r) :
    (Fin r → Fin k) → ℂ :=
  fun j => ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ *
    ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℂ) *
      ∏ m : Fin r, v (I.orderEmbOfFin hI (π m)) (j m)

/-- `Θ = E_{k,r} ∘ Φ_P` ((49), p. 10), for a projection `P` on `ℂⁿ ⊗ ℂᵏ`. -/
def Theta {n : ℕ} (k r : ℕ) (P : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ :=
  antisymChannel k r (projChannel P ρ)

end RenyiNonaddAllP


