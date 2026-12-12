-- Prove2me | Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian
-- name    : VSPSqrt_Gaussian
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:35:24.798716+00:00
-- url     : https://prove2.me/theorems/227cb804-3f01-57f8-8611-56944ecb3c41
-- title:
--   Gaussian laws, Hermite tensors, the kernels $F_k$, $\mathcal B_k(d)$, surprises and $\mathrm{SG}(B)$
-- statement:
--   This file fixes the Gaussian objects of Section 2.
--
--   1. $\gamma_n$ is the standard Gaussian measure on $\mathbb R^n$. $\mathrm{GOE}(n)$ is the law of a symmetric $n\times n$ matrix $G$ whose entries $G_{ij}$ ($i<j$) are independent $N(0,1)$ and whose diagonal entries $G_{ii}$ are independent $N(0,2)$; this is standard Gaussian measure for the inner product $\operatorname{tr}(AB)/2$. The pair law is $\gamma_n\otimes\mathrm{GOE}(n)$.
--   2. The Hermite tensor of order $r$ at $y\in\mathbb R^n$ is $\mathrm{He}_r(y)_{i_1\dots i_r}=\mathbb E_{Z\sim\gamma_n}\prod_{t}(y_{i_t}+iZ_{i_t})$. The GOE Hermite tensor is $\mathrm{He}^{\rm GOE}_k(G)_{(a_1b_1)\dots(a_kb_k)}=\mathbb E_{G'\sim\mathrm{GOE}(n)}\prod_t(G+iG')_{a_tb_t}$.
--   3. $\mathcal J_k$ turns a tensor indexed by $k$ matrix positions into a tensor of order $2k$. It reads the $2k$ vector indices in consecutive pairs and symmetrizes over all permutations of the $2k$ indices.
--   4. The **Gaussian kernel** is
--   $$F_k(y,G)=\langle\mathrm{He}_{2k}(y),\mathcal J_k\mathrm{He}^{\rm GOE}_k(G)\rangle=\sum_{i\in[n]^{2k}}\mathrm{He}_{2k}(y)_i\,(\mathcal J_k\mathrm{He}^{\rm GOE}_k(G))_i .$$
--   5. For a complete partition $\mathsf T=(A_i\times B_i)$ of $\mathbb R^n\times\mathrm{Sym}$ into at most $2^d$ measurable rectangles,
--   $$\mathbb E\bigl|\mathbb E[F_k\mid\mathsf T]\bigr|=\sum_i\Bigl|\int_{A_i\times B_i}F_k\,d(\gamma_n\otimes\mathrm{GOE}(n))\Bigr|,\qquad \mathcal B_k(d)=\sup_{\mathsf T}\mathbb E\bigl|\mathbb E[F_k\mid\mathsf T]\bigr|\in[0,\infty].$$
--   6. The **surprises** of the cell $A\times B$ containing $(y,G)$ are $a=\log(1/\gamma_n(A))$ and $b=\log(1/\mathrm{GOE}(n)(B))$. The cell's surprise is $a+b$.
--   7. A law $P$ on $\mathbb R^n$ is $\mathrm{SG}(B)$ if $\|\langle v,Y\rangle\|_{L^q(P)}\le B\sqrt q$ for every unit vector $v$ and every real $q\ge1$. The condition is uncentered.
--
--   These objects carry Theorem 3.1, the estimate that drives the lower bound.
--
--   **Formalization Note.**
--   - The conditional expectation given a partition is written as its finite sum over cells. Null cells contribute $0$.
--   - $\mathcal B_k(d)$ is taken in $\mathbb R_{\ge0}\cup\{\infty\}$ to avoid a junk supremum.
--   - On a null cell the surprise involves $\log(1/0)$, which Lean evaluates as $0$. This happens only on a null set.
--   - Matrices range over all real $n\times n$ matrices. Since $\mathrm{GOE}(n)$ is carried by the symmetric ones, partitions of $\mathbb R^n\times\mathbb R^{n\times n}$ and of $\mathbb R^n\times\mathrm{Sym}(\mathbb R^n)$ give the same values of $\mathbb E|\mathbb E[F_k\mid\mathsf T]|$.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.2, p. 5 (γ_W, GOE(n), He_r, He^GOE, J_m, SG(B)); Section 2.3, p. 6 (surprises); Section 2.4, eq. (2.5), p. 6 (F_k and B_k(d))

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP

/-!
# Gaussian kernels, complete rectangle partitions and surprises

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 2.2 (Gaussian and tensor conventions, `SG(B)`),
Section 2.3 (surprises) and Section 2.4 (the kernels `F_k` and `𝓑_k(d)`, eq. (2.6)).
-/

namespace VSPSqrt

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The Borel (product) structure on matrices, entry by entry. -/
instance instMeasurableSpaceMat (n : ℕ) : MeasurableSpace (Mat n) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))

/-- The standard Gaussian measure `γ_n` on `ℝ^n`. -/
noncomputable def gaussVec (n : ℕ) : Measure (Vec n) := stdGaussian (Vec n)

/-- Symmetrize an array of independent standard normals into a GOE matrix: diagonal entry
`√2 g_{ii}`, off-diagonal entries `g_{ij}` (`i < j`) copied below the diagonal. -/
noncomputable def symOfRaw (n : ℕ) (g : Fin n → Fin n → ℝ) : Mat n :=
  fun i j => if i = j then Real.sqrt 2 * g i i else if i < j then g i j else g j i

/-- `GOE(n)`: the standard Gaussian measure on symmetric matrices with inner product
`tr(AB)/2`. Its entries on and above the diagonal are independent, off-diagonal entries have
variance one and diagonal entries variance two. -/
noncomputable def goe (n : ℕ) : Measure (Mat n) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1).map (symOfRaw n)

/-- The product law `γ_n ⊗ GOE(n)` of the pair `(Y, G)`. -/
noncomputable def gaussPair (n : ℕ) : Measure (Vec n × Mat n) := (gaussVec n).prod (goe n)

/-- The Hermite tensor `He_r(y) = 𝔼_Z (y + iZ)^{⊗ r}` of order `r` at `y ∈ ℝ^n`, with
`Z ∼ γ_n`, in coordinates: its entry at the multi-index `idx` is
`𝔼 ∏_j (y_{idx j} + i Z_{idx j})`. -/
noncomputable def hermiteTensor (n r : ℕ) (y : Vec n) (idx : Fin r → Fin n) : ℂ :=
  ∫ z, ∏ j, ((y (idx j) : ℂ) + I * (z (idx j) : ℂ)) ∂(gaussVec n)

/-- The GOE Hermite tensor `He_k^{GOE}(G) = 𝔼_{G'} (G + iG')^{⊗ k}` with `G' ∼ GOE(n)`, in
matrix-entry coordinates: slot `j` carries the entry index `idx j = (a, b)`. -/
noncomputable def goeHermiteTensor (n k : ℕ) (G : Mat n) (idx : Fin k → Fin n × Fin n) : ℂ :=
  ∫ G', ∏ j, ((G (idx j).1 (idx j).2 : ℂ) + I * (G' (idx j).1 (idx j).2 : ℂ)) ∂(goe n)

/-- Read a multi-index of order `2k` as `k` consecutive pairs `(i_{2j}, i_{2j+1})`. -/
def pairIdx {n k : ℕ} (i : Fin (2 * k) → Fin n) (j : Fin k) : Fin n × Fin n :=
  (i ⟨2 * j.1, by omega⟩, i ⟨2 * j.1 + 1, by omega⟩)

/-- The map `𝓙_k`: replace each matrix slot by its two coordinate indices and symmetrize
the resulting `2k` vector indices. -/
noncomputable def Jsym (n k : ℕ) (T : (Fin k → Fin n × Fin n) → ℂ) (i : Fin (2 * k) → Fin n) :
    ℂ :=
  (((2 * k).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), T (pairIdx (i ∘ σ))

/-- The Gaussian kernel `F_k(y, G) = ⟨He_{2k}(y), 𝓙_k He_k^{GOE}(G)⟩` (eq. (2.6)); the pairing
of complex tensors is bilinear. -/
noncomputable def Fk (k n : ℕ) (y : Vec n) (G : Mat n) : ℂ :=
  ∑ i : Fin (2 * k) → Fin n, hermiteTensor n (2 * k) y i * Jsym n k (goeHermiteTensor n k G) i

/-- `∫_{A_i × B_i} F_k d(γ_n ⊗ GOE(n))`, the unnormalized conditional mean of `F_k` on the
`i`-th rectangle of a complete partition. -/
noncomputable def cellIntegral {d : ℕ} (k n : ℕ) (T : RectPartition (Vec n) (Mat n) d)
    (i : Fin T.m) : ℂ :=
  ∫ p in T.A i ×ˢ T.B i, Fk k n p.1 p.2 ∂(gaussPair n)

/-- `𝔼 |𝔼[F_k | T]| = ∑_i |∫_{R_i} F_k|` for a complete rectangle partition `T`. -/
noncomputable def condAbsMean {d : ℕ} (k n : ℕ) (T : RectPartition (Vec n) (Mat n) d) : ℝ :=
  ∑ i, ‖cellIntegral k n T i‖

/-- `𝓑_k(d) = sup_T 𝔼 |𝔼[F_k | T]|` over complete measurable rectangle partitions of
`ℝ^n × Sym(ℝ^n)` (represented on all of `ℝ^n × ℝ^{n × n}`) with at most `2^d` cells. -/
noncomputable def partitionBound (n k d : ℕ) : ℝ≥0∞ :=
  ⨆ T : RectPartition (Vec n) (Mat n) d, ENNReal.ofReal (condAbsMean k n T)

/-- The index of the rectangle of `T` that contains `p`. -/
noncomputable def cellOf {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {d : ℕ}
    (T : RectPartition X Y d) (p : X × Y) : Fin T.m :=
  (T.existsUnique p.1 p.2).exists.choose

/-- The surprise `a_T + b_T` of the rectangle `A × 𝒞` containing `p`, where
`a = log(1/γ_n(A))` and `b = log(1/Pr(G ∈ 𝒞))`. -/
noncomputable def surprise {d : ℕ} (n : ℕ) (T : RectPartition (Vec n) (Mat n) d)
    (p : Vec n × Mat n) : ℝ :=
  Real.log (1 / (gaussVec n (T.A (cellOf T p))).toReal) +
    Real.log (1 / (goe n (T.B (cellOf T p))).toReal)

/-- A probability law `P` on `ℝ^n` is `SG(B)`: `‖⟨v, Y⟩‖_{L^q(P)} ≤ B √q` for every unit
vector `v` and every real `q ≥ 1` (an uncentered condition). -/
def IsSG {n : ℕ} (P : Measure (Vec n)) (B : ℝ) : Prop :=
  ∀ v : Vec n, ‖v‖ = 1 → ∀ q : ℝ, 1 ≤ q →
    eLpNorm (fun Y => inner ℝ v Y) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B * Real.sqrt q)

end VSPSqrt


