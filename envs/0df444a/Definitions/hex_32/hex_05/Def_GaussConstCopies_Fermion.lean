-- Prove2me | Definitions.hex_32.hex_05.Def_GaussConstCopies_Fermion
-- name    : GaussConstCopies_Fermion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:55.162845+00:00
-- url     : https://prove2.me/theorems/32057229-a187-5f7b-9873-8d0d9c49d93a
-- title:
--   Fermionic Gaussian unitaries, the pure Gaussian states $G_m$ and the two-copy test $P=\mathrm{proj}\ker\Lambda$
-- statement:
--   The $m$-mode fermionic Fock space is identified with $(\mathbb C^2)^{\otimes m}=\ell^2(\{0,1\}^m)$ by the Jordan–Wigner transformation (p. 10). The Majorana operators are $c_{2k-1}=Z_1\cdots Z_{k-1}X_k$ and $c_{2k}=Z_1\cdots Z_{k-1}Y_k$, the published `FermiCap.Gaussian.majorana`, with 0-based indices.
--
--   - A **fermionic Gaussian unitary** is a unitary $U$ with $Uc_jU^\dagger=\sum_kR_{kj}c_k$ for some $R\in SO(2m)$ (Eq. (5.1)). Such $U$ are determined by $R$ up to a global phase.
--   - The **pure fermionic Gaussian states** are $G_m=G^+_m\cup G^-_m$, the unit vectors $U|x\rangle$ with $U$ a Gaussian unitary and $x\in\{0,1\}^m$. The even (odd) Gaussian states are the orbit of any standard basis state of even (odd) Hamming weight (p. 10). Both parities and all global phases are included.
--   - On $H_m\otimes H_m$, with the ordinary (ungraded) Kronecker product, $\Lambda=\sum_{j=1}^{2m}c_j\otimes c_j$. $P$ is the orthogonal projection onto $\ker\Lambda$, and the acceptance probability is $p(\psi)=\langle\psi^{\otimes2},P\psi^{\otimes2}\rangle$ (p. 10).
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 5, Eqs. (5.1)-(5.2), pp. 9-10

import Definitions.hex_a4.hex_51.Def_GaussConstCopies_Hilbert
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana

namespace GaussConstCopies

/-!
# Fermionic Gaussian states and the fermionic two-copy test (Section 5)

Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 5, pp. 9-10, Eqs. (5.1)-(5.2).

* The `m`-mode fermionic Fock space is identified with `(ℂ²)^{⊗m}` by the Jordan–Wigner
  transformation (p. 10): `FockF m = ℓ²({0,1}^m)` (basis `Fin m → Fin 2`), and the Majorana operators
  are the published `FermiCap.Gaussian.majorana m p` (`p = 0, …, 2m − 1`), the Pauli strings
  `Z⋯Z X_k` (`p = 2k`) and `Z⋯Z Y_k` (`p = 2k + 1`). Modes and Majoranas are 0-based: the paper's
  `c_{2k−1} = Z₁⋯Z_{k−1}X_k` and `c_{2k} = Z₁⋯Z_{k−1}Y_k` are `majorana m (2(k−1))` and
  `majorana m (2k−1)`.
* `IsGaussU m U`: `U` is a fermionic Gaussian unitary, i.e. a unitary with
  `U c_j U† = ∑_k R_{kj} c_k` for some `R ∈ SO(2m)` (Eq. (5.1)). Unitaries satisfying (5.1) are
  determined by `R` up to a phase, and the set is closed under phases.
* `Gf m = G_m = G⁺_m ∪ G⁻_m`: the unit vectors `U |x⟩` with `U` a Gaussian unitary and
  `x ∈ {0,1}^m` a standard basis state (p. 10: "the even (odd) Gaussian states are the orbit of any
  standard basis state with even (odd) Hamming weight under the Gaussian unitaries"); both parities
  and all global phases are included.
* `lamF m = Λ = ∑_{j=1}^{2m} c_j ⊗ c_j` on `H_m ⊗ H_m`, the ordinary (ungraded) Kronecker product
  (p. 10); `kerLamF m = ker Λ ⊆ ℓ²({0,1}^m × {0,1}^m)` and `PF m = P`, the orthogonal projection
  onto `ker Λ`. The acceptance probability is `pAcc (PF m) ψ = ⟨ψ⊗ψ, P ψ⊗ψ⟩` (module
  `TwoCopyTest`).
-/

/-- The fermionic Fock space on `m` modes, `ℓ²({0,1}^m) ≅ (ℂ²)^{⊗m}` (Jordan–Wigner). -/
noncomputable abbrev FockF (m : ℕ) := Ell2 (FermiCap.Gaussian.Qubits m)

/-- `U` is a fermionic Gaussian unitary: `U` is unitary and `U c_j U† = ∑_k R_{kj} c_k` for all `j`,
for some `R ∈ SO(2m)` (Eq. (5.1)). -/
def IsGaussU (m : ℕ) (U : FermiCap.Gaussian.Op m) : Prop :=
  U ∈ Matrix.unitaryGroup (FermiCap.Gaussian.Qubits m) ℂ ∧
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ, ∀ j : Fin (2 * m),
      U * FermiCap.Gaussian.majorana m j * star U =
        ∑ k : Fin (2 * m), (R k j : ℂ) • FermiCap.Gaussian.majorana m k

/-- The pure fermionic Gaussian states `G_m`: unit vectors `ψ = U |x⟩` with `U` a fermionic
Gaussian unitary and `x ∈ {0,1}^m`. -/
def Gf (m : ℕ) : Set (FockF m) :=
  {ψ | ‖ψ‖ = 1 ∧ ∃ U, IsGaussU m U ∧ ∃ x : FermiCap.Gaussian.Qubits m,
    ∀ y, ψ y = U.mulVec (Pi.single x 1) y}

/-- `Λ = ∑_{j} c_j ⊗ c_j` on `H_m ⊗ H_m` (ordinary Kronecker product), p. 10. -/
noncomputable def lamF (m : ℕ) :
    Matrix (FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m)
      (FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m) ℂ :=
  ∑ j : Fin (2 * m),
    Matrix.kronecker (FermiCap.Gaussian.majorana m j) (FermiCap.Gaussian.majorana m j)

/-- `ker Λ ⊆ H_m ⊗ H_m`. -/
def kerLamF (m : ℕ) : Set (Ell2 (FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m)) :=
  {Φ | (lamF m).mulVec (fun x => Φ x) = 0}

/-- The fermionic two-copy test `P`: the orthogonal projection onto `ker Λ`. -/
noncomputable def PF (m : ℕ) :
    Ell2 (FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m) →L[ℂ]
      Ell2 (FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m) :=
  projOntoSet (kerLamF m)

end GaussConstCopies


