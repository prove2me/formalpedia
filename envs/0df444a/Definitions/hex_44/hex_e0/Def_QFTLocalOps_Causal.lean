-- Prove2me | Definitions.hex_44.hex_e0.Def_QFTLocalOps_Causal
-- name    : QFTLocalOps_Causal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:13.450497+00:00
-- url     : https://prove2.me/theorems/44e0e30a-3f42-5bc7-aba6-23958573e90c
-- title:
--   Differences $D$, semi-sums $S(d)$, coefficients $c^d_s$, partitions $P(d)$; network instruments (70)
-- statement:
--   For a Weyl channel with matrix representation $(\mathbf Q,\mathbf Z)$, $Q_j=\Phi(f_j)$ pairwise different: $D=\{[f_j-f_k]\}$ (56), $S(d)=\{[(f_j+f_k)/2]:[f_j-f_k]=d\}$ (57), $c^d_s=Z(j,k)e^{i\langle f_j,Ef_k\rangle/2}$ (60), $G_d=\operatorname{int}(\operatorname{supp}Ed)\cap O^-$, and $P(d)$ the partitions $\{A_1,\dots,A_n\}$ of $S(d)$ for which a region $R_+\subset O^+$ has $J^-(R_+)\not\supset G_d$ and, for any two different blocks, a point $x\in R_+$ with $(Es)(x)\ne(Et)(x)$ for all $s\in A_j$, $t\in A_k$.
--
--   For compacts $O_1,\dots,O_n$, $\wedge j=\{l:O_j\subset O_l^\vee\}$, and the network instrument is $\Omega_c=\Omega^{1,c(\wedge1)}_{c_1}\circ\dots\circ\Omega^{n,c(\wedge n)}_{c_n}$ (70).
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 17-19, Section IV A, eqs. (56)-(63), Section IV C, eq. (70)

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-! # Causal Weyl channels and networks of instruments
(arXiv:2607.12976v2, Section IV A, pp. 17-18, eqs. (56)-(63); Section IV C, p. 19, eq. (70))

For a Weyl channel on the free-field Weyl algebra with matrix representation `(Q, Z)`,
`Q_j = Φ(f_j)` pairwise different: the set of differences `D = {[f_j - f_k]}` (56), the
semi-sums `S(d) = {[(f_j + f_k)/2] : [f_j - f_k] = d}` (57), the coefficients
`c^d_s = Z(j,k) e^{i⟨f_j, E f_k⟩/2}` (60), the set `G_d = int(supp(Ed)) ∩ O⁻`, and the admissible
partitions `P(d)` of `S(d)`. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

namespace FreeScalarQFT

open Classical

variable {st : Spacetime E M} (Φ : FreeScalarQFT st)

/-- The set of differences `D = {Q_j - Q_k}` (eq. (56)). -/
noncomputable def diffSet {A : ℕ} (R : WeylMatrixRep Φ.Quad A) : Finset Φ.Quad :=
  Finset.univ.image (fun jk : Fin R.s × Fin R.s => R.Q jk.1 - R.Q jk.2)

/-- The semi-sums `S(d) = {(Q_j + Q_k)/2 : Q_j - Q_k = d}` (eq. (57)). -/
noncomputable def semiSums {A : ℕ} (R : WeylMatrixRep Φ.Quad A) (d : Φ.Quad) :
    Finset Φ.Quad :=
  (Finset.univ.filter (fun jk : Fin R.s × Fin R.s => R.Q jk.1 - R.Q jk.2 = d)).image
    (fun jk => (2 : ℝ)⁻¹ • (R.Q jk.1 + R.Q jk.2))

/-- The coefficient `c^d_s = Z(j,k) e^{i⟨f_j, E f_k⟩/2}` for the unique pair `(j,k)` with
`Q_j - Q_k = d`, `(Q_j + Q_k)/2 = s` (eq. (60)); `0` if there is no such pair. -/
noncomputable def coeff (R : WeylMatrixRep Φ.Quad 1) (d s : Φ.Quad) : ℂ :=
  ∑ jk ∈ Finset.univ.filter (fun jk : Fin R.s × Fin R.s =>
      R.Q jk.1 - R.Q jk.2 = d ∧ (2 : ℝ)⁻¹ • (R.Q jk.1 + R.Q jk.2) = s),
    R.Z 0 jk.1 jk.2 * Complex.exp (Complex.I * (Φ.σ (R.Q jk.1) (R.Q jk.2) : ℂ) / 2)

/-- `G_d := int(supp(E d)) ∩ O⁻`. -/
def Gset (O : Set M) (d : Φ.Quad) : Set M := interior (tsupport (Φ.Es d)) ∩ st.inR O

/-- A partition `{A_1, …, A_n}` of `S(d)` belongs to `P(d)`: there is a region `R₊ ⊂ O⁺` with
(1) `J⁻(R₊) ⊉ G_d` and (2) for any two different blocks `A_j, A_k` a point `x ∈ R₊` with
`(Es)(x) ≠ (Et)(x)` for all `s ∈ A_j`, `t ∈ A_k`. -/
def IsAdmissiblePartition (O : Set M) {A : ℕ} (R : WeylMatrixRep Φ.Quad A) (d : Φ.Quad)
    (P : Finpartition (Φ.semiSums R d)) : Prop :=
  ∃ Rp : Set M, st.IsRegion Rp ∧ Rp ⊆ st.outR O ∧ ¬ (Φ.Gset O d ⊆ st.Jm Rp) ∧
    ∀ B₁ ∈ P.parts, ∀ B₂ ∈ P.parts, B₁ ≠ B₂ →
      ∃ x ∈ Rp, ∀ s ∈ B₁, ∀ t ∈ B₂, Φ.Es s x ≠ Φ.Es t x

/-- The effective instrument (70) of an `n`-node network: for outcomes `c = (c_1, …, c_n)`,
`Ω_c = Ω^{1,c(∧1)}_{c_1} ∘ … ∘ Ω^{n,c(∧n)}_{c_n}` (Heisenberg picture). The node-`j` instrument
is given as a function of the whole outcome vector; that it depends only on `c(∧j)` is a
separate hypothesis. -/
noncomputable def networkInstr {n : ℕ} {A : Fin n → ℕ}
    (Ω : (j : Fin n) → ((l : Fin n) → Fin (A l)) → Fin (A j) → Φ.Alg → Φ.Alg)
    (c : (l : Fin n) → Fin (A l)) : Φ.Alg → Φ.Alg :=
  (List.finRange n).foldr (fun j g => Ω j c (c j) ∘ g) id

/-- The set `∧j = {l : O_j ⊂ O_l^∨}` of nodes whose outcomes are accessible at node `j`. -/
def _root_.QFTLocalOps.Spacetime.accessible (st : Spacetime E M) {n : ℕ} (O : Fin n → Set M) (j : Fin n) : Set (Fin n) :=
  {l | O j ⊆ st.totalFuture (O l)}

end FreeScalarQFT

end QFTLocalOps


