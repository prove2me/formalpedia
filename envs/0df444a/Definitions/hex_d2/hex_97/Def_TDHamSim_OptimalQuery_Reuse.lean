-- Prove2me | Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse
-- name    : TDHamSim_OptimalQuery_Reuse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:10.053757+00:00
-- url     : https://prove2.me/theorems/d297979a-b0aa-5f25-96d4-f536e85816d9
-- title:
--   The reuse circuit V_N = F̃_N† T_{N−1}⋯T_0 F̃_N and P_N of (27)-(28), and Ũ = Σ λ_N P_N (Section 5, 7.1)
-- statement:
--   Let $S=S^\circ(I\oplus O)$ act on a public space $E$ and a private space $\mathcal P$. For $N\ge1$ and a matrix $F_N$ on $\mathbb C^N$, the **reuse circuit** acts on $\mathbb C^N\otimes(E\oplus\mathcal P)$ (reuse label $\ell<N$):
--   - $\widetilde F_N=F_N\otimes|0\rangle\langle0|_P+I_K\otimes|1\rangle\langle1|_P$ mixes the public components with $F_N$;
--   - $\widetilde X_N=I_K\otimes|0\rangle\langle0|_P+X_N\otimes|1\rangle\langle1|_P$ moves the private component from label $\ell$ to $\ell+1\bmod N$;
--   - $S^\circ_\ell=|\ell\rangle\langle\ell|_K\otimes S^\circ+(I_K-|\ell\rangle\langle\ell|_K)\otimes I$;
--   - $T_\ell=\widetilde X_N S^\circ_\ell(I_K\otimes\mathrm{ctrl}(O))$ and $V_N=\widetilde F_N^\dagger T_{N-1}\cdots T_0\widetilde F_N$ (27).
--
--   $P_N\psi$ is the public component at label $0$ of $V_N$ applied to $\psi$ placed in the public summand at label $0$ (28). $F_N$ is **admissible** if it is unitary and $F_N|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$. For the one-query Cayley transducer ($S^\circ=R_{J-1}\cdots R_0$, $O=$ HAM-T), `cayleyReuseP` is the matrix of $P_N$ on $\mathcal H_S$, and `cayleyUTilde` is $\widetilde U=\sum_{N=1}^{4q}\lambda_N P_N$ with the coefficients $\lambda_N$ of (48)–(50).
--
--   **Formalization Note** The paper's reuse register has $\lceil\log_2N\rceil$ qubits, of which the operations use only the first $N$ basis states (preserving their span, identity elsewhere). The input $|0\rangle_K$ lies in this span, so the state is modelled on the span itself, as a function $\mathrm{Fin}\,N\to E\times\mathcal P$. The flag encoding of Convention 1 becomes the pair (public, private), and the padded public states that are never reached are omitted. $P_N$ is linear, so its matrix is given column by column.
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Section 5, (25)-(28), pp. 15-16; Section 7.1, p. 22

import Definitions.hex_d9.hex_d0.Def_TDHamSim_QueryOptimal_Resources

open scoped Matrix.Norms.L2Operator

/-!
The reuse circuit `V_N` and the operator `P_N` of Section 5 — Chen, Gao, Wang, Zhou,
*Time-Dependent Hamiltonian Simulation with Optimal Query Complexity*, arXiv:2608.06094v1,
Section 5, (27)–(28), pp. 15–16 (and Section 7.1, p. 22, for `Ũ = Σ_{N=1}^{4q} λ_N P_N`).

The construction is stated for an arbitrary transducer `S = S° (I ⊕ O)` on a public space `E` and
a private space `P` (the continuous transducer of Appendix A, p. 34, reuses it: "For the continuous
transducer, define P_N by (28)").

**Formalization Note** The paper's reuse register `K` has `⌈log₂ N⌉` qubits, of which only the
first `N` basis states are used; every operation preserves their span and acts as the identity on
the other labels, and the input `|0⟩_K` lies in that span. We therefore model the register state
as its restriction to that span: a function `Fin N → E × P`, the `ℓ`-th entry being the
(public, private) component with `K = ℓ` (flag `P = 0` public, `P = 1` private, Convention 1,
p. 12). The unused padded public states are never reached and are omitted.
`F_N` is any matrix on `Fin N` (the theorems assume it unitary with first column
`N^{-1/2}(1,…,1)`), `X_N` is the cyclic shift `ℓ ↦ ℓ + 1 mod N` (`finRotate`).
-/

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal

variable {E P : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]

/-- The encoded state of the registers `K ⊗ (public ⊕ private)` on the span of the first `N`
reuse labels: the component with reuse label `ℓ`. -/
abbrev ReuseState (N : ℕ) (E P : Type*) := Fin N → E × P

/-- `F̃_N = F_N ⊗ |0⟩⟨0|_P + I_K ⊗ |1⟩⟨1|_P` (p. 15): `F_N` on `K` for the public summand,
the identity on the private summand. -/
def prepTilde {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) (v : ReuseState N E P) :
    ReuseState N E P :=
  fun k => (∑ l, F k l • (v l).1, (v k).2)

/-- `X̃_N = I_K ⊗ |0⟩⟨0|_P + X_N ⊗ |1⟩⟨1|_P` with `X_N|ℓ⟩ = |ℓ + 1 mod N⟩` (p. 15): the private
summand moves from label `ℓ` to label `ℓ + 1 mod N`. -/
def shiftTilde {N : ℕ} (v : ReuseState N E P) : ReuseState N E P :=
  fun k => ((v k).1, (v ((finRotate N).symm k)).2)

/-- `I_K ⊗ ctrl(O)`: the oracle on the private summand (flag `P = 1`), for every value of `K`. -/
def queryAll {N : ℕ} (O : P → P) (v : ReuseState N E P) : ReuseState N E P :=
  fun k => ((v k).1, O (v k).2)

/-- `S°_ℓ = |ℓ⟩⟨ℓ|_K ⊗ S° + (I_K − |ℓ⟩⟨ℓ|_K) ⊗ I` (p. 16). -/
def updateAt {N : ℕ} (Sc : E × P → E × P) (ℓ : Fin N) (v : ReuseState N E P) :
    ReuseState N E P :=
  fun k => if k = ℓ then Sc (v k) else v k

/-- Reuse call `T_ℓ = X̃_N S°_ℓ (I_K ⊗ ctrl(O))`, (27), p. 16. -/
def reuseCall {N : ℕ} (Sc : E × P → E × P) (O : P → P) (ℓ : Fin N) :
    ReuseState N E P → ReuseState N E P :=
  shiftTilde ∘ updateAt Sc ℓ ∘ queryAll O

/-- `V_N = F̃_N† T_{N−1} ⋯ T_0 F̃_N`, (27), p. 16 (`T_0` applied first). -/
noncomputable def reuseV {N : ℕ} (Sc : E × P → E × P) (O : P → P)
    (F : Matrix (Fin N) (Fin N) ℂ) : ReuseState N E P → ReuseState N E P :=
  prepTilde F.conjTranspose ∘
    (List.ofFn (fun ℓ : Fin N => reuseCall Sc O ℓ)).foldl (fun acc T => T ∘ acc) id ∘
    prepTilde F

/-- `P_N`, (28), p. 16: `(⟨0|_{KPTA} ⊗ I) V_N (|0⟩_{KPTA} ⊗ ψ)`, i.e. start with `ψ` in the public
summand at reuse label `0` and zero elsewhere, and read the public summand at label `0`. -/
noncomputable def reuseP {N : ℕ} [NeZero N] (Sc : E × P → E × P) (O : P → P)
    (F : Matrix (Fin N) (Fin N) ℂ) (ψ : E) : E :=
  (reuseV Sc O F (fun k => if k = 0 then (ψ, 0) else 0) 0).1

/-- The matrix of `P_N` on a finite system `ι` (its columns are the images of the basis vectors;
`P_N` is linear). -/
noncomputable def reuseMat {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    (Sc : Ket ι × P → Ket ι × P) (O : P → P) (F : Matrix (Fin N) (Fin N) ℂ) : Mat ι :=
  Matrix.of fun x y => reuseP Sc O F (EuclideanSpace.single y 1) x

/-- The paper's choice of `F_N` (p. 15): a unitary with `F_N|0⟩ = N^{-1/2} Σ_{ℓ<N} |ℓ⟩`. -/
def IsUniformPrep {N : ℕ} [NeZero N] (F : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUnitary F ∧ ∀ k : Fin N, F k 0 = ((Real.sqrt N : ℝ) : ℂ)⁻¹

/-- A matrix on `ι ⊕ κ` acting on (public, private) pairs. -/
noncomputable def splitAct {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix (Sum ι κ) (Sum ι κ) ℂ) (p : Ket ι × Ket κ) : Ket ι × Ket κ :=
  let u := act M (join p.1 p.2)
  (WithLp.toLp 2 (fun x => u (Sum.inl x)), WithLp.toLp 2 (fun y => u (Sum.inr y)))

/-- `P_N` for the one-query Cayley transducer `S = S°(I ⊕ HAM-T)` of (22), p. 14:
`S° = updates` (the published `R_{J−1} ⋯ R_0`) and the oracle `HAM-T = hamT O`. -/
noncomputable def cayleyReuseP {n a J : ℕ} (N : ℕ) [NeZero N] (w : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (F : Matrix (Fin N) (Fin N) ℂ) : Mat (Bits n) :=
  reuseMat (splitAct (updates J a n w)) (act (hamT O)) F

/-- `Ũ = Σ_{N=1}^{4q} λ_N P_N` of Section 7.1, p. 22, with the published `λ_N = lambda q N`
of (48)–(50) and one choice `Fs N` of `F_N` for every reuse length. -/
noncomputable def cayleyUTilde {n a J : ℕ} (q : ℕ) (w : ℝ) (O : Fin J → Mat (Bits a × Bits n))
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) : Mat (Bits n) :=
  ∑ r ∈ Finset.range (4 * q), (lambda q (r + 1) : ℂ) • cayleyReuseP (r + 1) w O (Fs (r + 1))

end TDHamSim.OptimalQuery


