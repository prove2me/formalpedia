-- Prove2me | Definitions.hex_6d.hex_4b.Def_ChanTomoPT_localTester
-- name    : ChanTomoPT_localTester
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:53.466514+00:00
-- url     : https://prove2.me/theorems/6d4bc86a-d4c4-5db2-819e-1d4bf85757f3
-- title:
--   The twirled tester $\overline T_i$ and the local tester $\widetilde T_i$ (Notation 3.8, Eqs. (9)-(10))
-- statement:
--   For a tester of isometries $V:\mathbb C^{d_1}\to\mathbb C^{d_2}\otimes\mathbb C^r$: $\overline T_i=\mathbb E_{U\sim\mathbb U_r}[U^{\otimes n}T_iU^{\dagger\otimes n}]$ with $U^{\otimes n}$ on the ancillas (Eq. (9)), and $\widetilde T_i=\bigoplus_{\lambda\vdash_s n}(\dim P_\lambda\dim Q^r_\lambda)^{-1}I_{P_{AB,\lambda}}\otimes\operatorname{tr}_{Q^r_{anc,\lambda}}(\langle\!\langle I_{P_\lambda}|\overline T_i|I_{P_\lambda}\rangle\!\rangle)$, $s=\min\{d_1d_2,r\}$ (Eq. (10)), in Schur–Weyl bases of the $AB$ and ancilla systems; also $|V\rangle\!\rangle^{\otimes n}$ as a vector of $(\mathbb C^{d_1}\otimes\mathbb C^{d_2})^{\otimes n}\otimes(\mathbb C^r)^{\otimes n}$.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Notation 3.8 and Eqs. (9)-(10), pp. 22-23

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_f2.hex_71.Def_ChanTomoPT_SchurWeyl

open Matrix MeasureTheory

namespace ChanTomoPT

/-!
# The local tester (Notation 3.8, Equations (9)–(10))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §3.2, Notation 3.8 and Eqs. (9)–(10),
pp. 22–23.

A tester for isometries `V ∈ ISO_{d1, r d2}`, `V : ℂ^{d1} → ℂ^{d2} ⊗ ℂ^r`, acts on
`⊗_{j=1}^n (H_{A,j} ⊗ H_{B,j} ⊗ H_{anc,j})`, with basis `x : Fin n → Fin d1 × (Fin d2 × Fin r)`.
Notation 3.8 regroups it as `(⊗_j H_{A,j} ⊗ H_{B,j}) ⊗ (⊗_j H_{anc,j})` and applies Schur–Weyl
duality to both factors (`AB` with local dimension `d1 d2`, `anc` with local dimension `r`).
Haar-random unitaries use the published normalized Haar measure
`QAdvFew.PoQOracle.Supplement.haarU`.
-/

/-- Basis index of the tester space of `n` queries to `V ∈ ISO_{d1, r d2}`. -/
abbrev IsoIdx (d1 d2 r n : ℕ) : Type := Fin n → Fin d1 × (Fin d2 × Fin r)

/-- The basis vector `x_{AB} ⊗ z_{anc}` of `(⊗_j H_{A,j} ⊗ H_{B,j}) ⊗ (⊗_j H_{anc,j})` as a basis
vector of `⊗_j (H_{A,j} ⊗ H_{B,j} ⊗ H_{anc,j})`. -/
def joinIdx {d1 d2 r n : ℕ} (x : Fin n → Fin d1 × Fin d2) (z : Fin n → Fin r) :
    IsoIdx d1 d2 r n :=
  fun j => ((x j).1, ((x j).2, z j))

/-- An operator on `⊗_j (H_{A,j} ⊗ H_{B,j} ⊗ H_{anc,j})` written on
`(⊗_j H_{A,j} ⊗ H_{B,j}) ⊗ (⊗_j H_{anc,j})` (Notation 3.8). -/
def regroupOp {d1 d2 r n : ℕ} (M : Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ) :
    Matrix ((Fin n → Fin d1 × Fin d2) × (Fin n → Fin r))
      ((Fin n → Fin d1 × Fin d2) × (Fin n → Fin r)) ℂ :=
  Matrix.of fun x y => M (joinIdx x.1 x.2) (joinIdx y.1 y.2)

/-- `U^{⊗n}` acting on `⊗_j H_{anc,j}` (and trivially on the `A`, `B` factors). -/
def ancPow {d1 d2 r : ℕ} (U : Matrix (Fin r) (Fin r) ℂ) (n : ℕ) :
    Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ :=
  Matrix.of fun x y => ∏ j,
    if (x j).1 = (y j).1 ∧ (x j).2.1 = (y j).2.1 then U (x j).2.2 (y j).2.2 else 0

/-- `T̄ᵢ := E_{U∼U_r}[U^{⊗n} Tᵢ U^{†⊗n}]`, `U^{⊗n}` acting on `⊗_j H_{anc,j}` (Eq. (9), p. 22).
The Haar expectation of a matrix is taken entrywise. -/
noncomputable def twirl {d1 d2 r n : ℕ} {ι : Type}
    (T : ι → Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ) (i : ι) :
    Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ :=
  Matrix.of fun x y => ∫ U, (ancPow (d1 := d1) (d2 := d2) (U : Matrix (Fin r) (Fin r) ℂ) n * T i *
    (ancPow (d1 := d1) (d2 := d2) (U : Matrix (Fin r) (Fin r) ℂ) n)ᴴ :
      Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ) x y
      ∂QAdvFew.PoQOracle.Supplement.haarU (Fin r)

/-- The local tester `T̃ᵢ` on `⊗_j (H_{A,j} ⊗ H_{B,j})` (Eq. (10), p. 23):
`T̃ᵢ = ⊕_{λ ⊢_s n} (dim P_λ · dim Q^r_λ)⁻¹ I_{P_{AB,λ}} ⊗ tr_{Q^r_{anc,λ}}(⟨⟨I_{P_λ}| T̄ᵢ |I_{P_λ}⟩⟩)`,
`s = min{d1 d2, r}`, written back in the computational basis of `⊗_j (H_{A,j} ⊗ H_{B,j})` with the
Schur–Weyl basis `SAB`; `SR` is the Schur–Weyl basis of `⊗_j H_{anc,j}`.

**Formalization Note.** The sum runs over all multiplicity indices of `SAB`; a diagram `λ` with
more than `s` rows contributes `0` (no `AB` index carries it if it has more than `d1 d2` rows, and
`tr_{Q^r_{anc,λ}}` is an empty sum if it has more than `r` rows), so this is the sum over
`λ ⊢_s n`. `dim P_λ = #SYT(λ)`, `dim Q^r_λ = SR.dimQ λ`. -/
noncomputable def localTester {d1 d2 r n : ℕ} {ι : Type}
    (SAB : SWBasis (Fin d1 × Fin d2) n) (SR : SWBasis (Fin r) n)
    (T : ι → Matrix (IsoIdx d1 d2 r n) (IsoIdx d1 d2 r n) ℂ) (i : ι) :
    Matrix (Fin n → Fin d1 × Fin d2) (Fin n → Fin d1 × Fin d2) ℂ :=
  Matrix.of fun x y => ∑ qa, ∑ qa',
    if SAB.lab qa = SAB.lab qa' then
      (((1 : ℝ) / ((Fintype.card (SYT (SAB.lab qa)) : ℝ) * (SR.dimQ (SAB.lab qa) : ℝ)) : ℝ) : ℂ) *
        ∑ u : SYT (SAB.lab qa), ∑ u' : SYT (SAB.lab qa'),
          if u.1 = u'.1 then
            SAB.W x ⟨qa, u⟩ * swBlock SAB SR (regroupOp (twirl T i)) qa qa' * star (SAB.W y ⟨qa', u'⟩)
          else 0
    else 0

/-- `|V⟩⟩^{⊗n}` for `V : ℂ^{d1} → ℂ^{d2} ⊗ ℂ^r`, with `|V⟩⟩` viewed as a bipartite vector in
`(ℂ^{d1} ⊗ ℂ^{d2}) ⊗ ℂ^r` (Lemma 3.9, item 2, p. 24): the entry at `(x_{AB}, z_{anc})` is
`∏_j ⟨(x j).2, z j| V |(x j).1⟩`. -/
def vecPowIso {d1 d2 r : ℕ} (V : Matrix (Fin d2 × Fin r) (Fin d1) ℂ) (n : ℕ) :
    (Fin n → Fin d1 × Fin d2) × (Fin n → Fin r) → ℂ :=
  fun x => ∏ j, V ((x.1 j).2, x.2 j) (x.1 j).1

end ChanTomoPT


