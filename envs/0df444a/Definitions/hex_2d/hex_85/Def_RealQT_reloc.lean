-- Prove2me | Definitions.hex_2d.hex_85.Def_RealQT_reloc
-- name    : RealQT_reloc
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:21.640991+00:00
-- url     : https://prove2.me/theorems/2d85499a-df5f-5a4b-81eb-e14eb0929398
-- title:
--   The relocalisation map $\tau^{(n)}$ (sign-repaired)
-- statement:
--   Let $\tilde X$ be a real $n$-fold matrix ($2^nd\times2^nd$) and fix a site $j\in\{1,\dots,n\}$. The **relocalisation map** at site $j$ (Definition A.18, with the sign of the second term repaired) is
--
--   $$
--   \tau^{(n)}_{X_j}\{\tilde X\}=I^{\otimes n}\otimes_K\operatorname{tr}_{2\cdots2}\!\big[\tfrac12\bar I^{(n)}_d\tilde X\big]+\big(I^{\otimes(j-1)}\otimes_K J\otimes_K I^{\otimes(n-j)}\big)\otimes_K\operatorname{tr}_{2\cdots2}\!\big[-\tfrac12\bar J^{(n)}_d\tilde X\big],
--   $$
--
--   where $\operatorname{tr}_{2\cdots2}$ is the partial trace over the $n$ phase factors. On images it gives $\tau^{(n)}(\bar\Gamma^{(n)}\{B\})=I^{\otimes n}\otimes\operatorname{Re}B+J_{X_j}\otimes\operatorname{Im}B$: the delocalised phase pair $(\bar I^{(n)},\bar J^{(n)})$ is replaced by $(1,J)$ at the single site $j$. The party-wise version of $\tau^{(|F|)}\circ\bar\Gamma^{(|F|)}$ for a block of parties $F$ relocalised at $j\in F$ is also provided.
--
--   **Correction** The PDF prints $+\tfrac12\bar J^{(n)}_d$ in the second partial trace. Since $\operatorname{tr}(\bar J^{(n)})^2=-2$, that sign gives $\tau^{(n)}(\bar\Gamma^{(n)}\{B\})=I^{\otimes n}\otimes\operatorname{Re}B-J_{X_j}\otimes\operatorname{Im}B$, the image of $\bar B$, and eq. (60) of Lemma A.19 then fails; the proof of Lemma A.19 (eq. (61)) uses the $+$ form above, which the repaired sign produces.
--
--   **Formalization Note** Phase-left layout as for $\bar\Gamma^{(n)}$; sites are numbered from $0$.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. A, Definition A.18 (eq. (58)), p. 40 (PDF p. 40); sign repaired per the proof of Lemma A.19, eq. (61), p. 41

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma

open scoped Kronecker

namespace RealQT

/-!
# The relocalisation map `τ⁽ⁿ⁾` (Definition A.18, sign-repaired)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information A, Definition A.18 (eq. (58)), p. 40.

For `X̃ ∈ ℝ^{2ⁿd×2ⁿd}` with `n` folds and a site `X_j`,
`τ⁽ⁿ⁾_{X_j}{X̃} = I^{⊗n} ⊗ tr_{2…2}[½ Ī⁽ⁿ⁾_d X̃] + (I^{⊗(j−1)} ⊗ J ⊗ I^{⊗(n−j)}) ⊗ tr_{2…2}[−½ J̄⁽ⁿ⁾_d X̃]`,
where `tr_{2…2}` is the partial trace over the `n` 2×2 phase factors.

**Correction (sign).** The PDF prints `+½ J̄⁽ⁿ⁾_d` in the second partial trace. With that sign
`τ⁽ⁿ⁾(Γ̄⁽ⁿ⁾{B}) = I^{⊗n} ⊗ Re B − J_{X_j} ⊗ Im B` (because `tr (J̄⁽ⁿ⁾)² = −2`), which is the image of
the complex conjugate `B̄`, and eq. (60) of Lemma A.19 fails. The proof of Lemma A.19 (eq. (61))
uses `τ⁽ⁿ⁾(Γ̄⁽ⁿ⁾{B}) = I^{⊗n} ⊗ Re B + J_{X_j} ⊗ Im B`, which is what the repaired sign `−½ J̄⁽ⁿ⁾_d`
(equivalently `½ (J̄⁽ⁿ⁾)ᵀ`) gives.

**Formalization Note.**
* Phase-left layout as in `nGamma`; the site is `j : Fin n` (the source's `X_{j+1}`).
* `relocPW j B` is `(τ⁽|F|⁾ ∘ Γ̄⁽|F|⁾){B}` in the party-wise layout of a finite linearly ordered
  set of parties `F`, relocalised at the party `j ∈ F`.
-/

/-- Partial trace over the `n` phase factors, `tr_{2X₁…2Xₙ}`. -/
def ptrPhase {n : ℕ} {ι : Type*}
    (X : Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => ∑ s : Fin n → Fin 2, X (s, a) (s, b)

/-- `I^{⊗j} ⊗ J ⊗ I^{⊗(n−j−1)}`: `J` on the phase factor of fold `j`, identity on the others. -/
def Jat {n : ℕ} (j : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  Matrix.of fun x y => J2 (x j) (y j) * ∏ i ∈ Finset.univ.erase j, I2 (x i) (y i)

/-- The relocalisation map `τ⁽ⁿ⁾_{X_j}` (Definition A.18, eq. (58), with the repaired sign). -/
noncomputable def reloc (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (j : Fin n)
    (X : Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ) :
    Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ :=
  (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ) ⊗ₖ
      ptrPhase (((1 / 2 : ℝ) • (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ))) * X) +
    Jat j ⊗ₖ ptrPhase (((-(1 / 2) : ℝ) • (Jbar n ⊗ₖ (1 : Matrix ι ι ℝ))) * X)

/-- `(τ⁽|F|⁾_{j} ∘ Γ̄⁽|F|⁾){B}` in the party-wise layout of the parties `F`, relocalised at `j ∈ F`. -/
noncomputable def relocPW {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (j : F)
    (B : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  Matrix.reindex (pwEquiv F κ) (pwEquiv F κ)
    (reloc (Fintype.card F) ((orderEnum F).symm j) (nGamma (Fintype.card F) B))

end RealQT


