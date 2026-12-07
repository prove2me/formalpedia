-- Prove2me | Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
-- name    : BosonAntiConc_Photonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:43.579482+00:00
-- url     : https://prove2.me/theorems/56172c30-3238-5456-98cf-8d13c3ebdef2
-- title:
--   Photonic homomorphism $\varphi_n$, adjoint action $\omega$, output probability $p_U(S)$, $P_2(m,n)$, anti-concentration probability and $f_U(\rho,O)$
-- statement:
--   1. **Photonic homomorphism** (Eqs. (4)–(6), p. 3). For an $m\times m$ matrix $U$, $\varphi_n(U)=U^{\otimes n}|_{F_n}$ has matrix entries
--   $$\langle T|\varphi_n(U)|S\rangle=\frac{\mathrm{Per}(U_{T,S})}{\sqrt{\prod_i s_i!\,\prod_j t_j!}},$$
--   where $U_{T,S}$ is the $n\times n$ matrix whose rows are the rows of $U$ with row $i$ repeated $t_i$ times and whose columns are the columns of $U$ with column $j$ repeated $s_j$ times.
--   2. **Adjoint action** (Eqs. (9)–(10)). $\omega_n(U)(X)=\varphi_n(U)X\varphi_n(U)^\dagger$ on $W_n$, and $\omega(U)=\bigoplus_n\omega_n(U)$ on $\mathcal W$; $U$ ranges over the unitary group $U(m)$.
--   3. **Output probability** (Eq. (24), (E33)). With the collision-free input $|S_{\mathrm{cf}}\rangle=|1,\dots,1,0,\dots,0\rangle$ ($n$ ones, $n\le m$),
--   $$p_U(S)=\mathrm{Tr}\big[|S_{\mathrm{cf}}\rangle\langle S_{\mathrm{cf}}|\varphi_n(U)^\dagger|S\rangle\langle S|\varphi_n(U)\big]=|\langle S|\varphi_n(U)|S_{\mathrm{cf}}\rangle|^2 .$$
--   4. **Normalized average outcome-collision probability** (Eqs. (26), (E32)):
--   $$P_2(m,n)=|\Phi_m^n|\sum_{S\in\Phi_m^n}\mathbb E_{U\sim U(m)}\big[p_U(S)^2\big],$$
--   with $U$ Haar-distributed on $U(m)$.
--   5. **Anti-concentration probability** (Definition 2, p. 6; Eq. (E128)): $\Pr_{U\sim U(m),S\sim\Phi_m^n}[p_U(S)\ge\alpha/|\Phi_m^n|]$ for $U$ Haar and $S$ uniform, independent.
--   6. **Expectation value** (Eqs. (30)–(31)): $f_U(\rho,O)=\mathrm{Tr}[\rho\,\varphi(U)^\dagger O\varphi(U)]=\sum_k\mathrm{Tr}[\rho_k\varphi_k(U)^\dagger O_k\varphi_k(U)]$ for block-diagonal data $\rho_k,O_k\in W_k$.
--
--   $P_2(m,n)$ is the quantity whose closed form is the goal of the mission, and the anti-concentration probability is the quantity bounded in Corollary 1 (Appendix E).
--
--   **Formalization Note** The orientation of $U_{T,S}$ (rows from the output pattern $T$, columns from the input pattern $S$) makes $\varphi_n$ a homomorphism with $\varphi_1(U)=U$; the paper's wording "$s_i$ copies of the $i$-th row" would give the transpose (an anti-homomorphism). $P_2$ and the anti-concentration probability are unaffected because the Haar measure is invariant under transposition. The Haar measure is the published `QAdvFew.PoQOracle.Supplement.haarU (Fin m)`, the normalized Haar probability measure on `Matrix.unitaryGroup (Fin m) ℂ`. $P_2$ and the anti-concentration probability are defined for $n\le m$ only; for $n>m$ they are set to the placeholder $0$, which no theorem uses. $f_U$ is the real part of the sum over blocks (real for Hermitian data); it is used only when one of the two families has a single nonzero block.
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, p. 3 (Eqs. (4)–(6)), p. 4 (Eqs. (9)–(10)), p. 6 (Eqs. (24), (26), Definition 2), pp. 7–8 (Eqs. (30)–(31)), p. 48 (Eqs. (E32)–(E33)), p. 55 (Eq. (E128))

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock

/-!
# The photonic homomorphism, its adjoint action, output probabilities and `P₂(m,n)`

Mhiri, Thomas, Monbroussou, Chabaud, Holmes, Kashefi, *Boson sampling beyond the dilute regime:
second moments and anti-concentration*, arXiv:2604.14323v1:
Eqs. (4)–(6), p. 3 (photonic homomorphism `φ_n`, permanent formula);
Eqs. (9)–(10), p. 4 (adjoint representation `ω`, `ω_n`);
Eqs. (24), (26), p. 6 and (E32)–(E33), p. 48 (output probability `p_U(S)`, collision-free input,
normalized average outcome-collision probability `P₂(m,n)`);
Eqs. (30)–(31), pp. 7–8 (expectation value `f_U(ρ, O)`).

Haar-random interferometers `U ∼ U(m)` are drawn from the normalized Haar measure
`QAdvFew.PoQOracle.Supplement.haarU (Fin m)` on `Matrix.unitaryGroup (Fin m) ℂ`.
-/

noncomputable section

namespace BosonAntiConc

open Matrix MeasureTheory

/-- The list of modes of an occupation pattern `t`: mode `i` repeated `tᵢ` times, modes in
increasing order. -/
def modeList {m : ℕ} (t : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (t i) i

lemma modeList_length {m : ℕ} (t : Fin m → ℕ) : (modeList t).length = ∑ i, t i := by
  simp [modeList, List.length_flatMap, Fin.sum_univ_def]

/-- The pattern `T ∈ Φ_m^n` unrolled into a map `Fin n → Fin m` listing every photon's mode
(mode `i` occurs `tᵢ` times). -/
def expand {m n : ℕ} (T : Cfg m n) : Fin n → Fin m := fun a =>
  (modeList (T : Fin m → ℕ)).get (Fin.cast (by
    rw [modeList_length, (Finset.Nat.mem_antidiagonalTuple.mp T.2)]) a)

/-- The `n × n` matrix `U_{T,S}` built from `U`: its rows are the rows of `U` with row `i`
repeated `tᵢ` times (output pattern `T`), its columns the columns of `U` with column `j` repeated
`s_j` times (input pattern `S`) (Eq. (6), p. 3, in the homomorphic orientation, see `phi`). -/
def subMat {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (T S : Cfg m n) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => U (expand T a) (expand S b)

/-- The **photonic homomorphism** `φ_n(U) = U^{⊗n}|_{F_n}` in the Fock basis (Eqs. (5)–(6),
p. 3): `⟨T|φ_n(U)|S⟩ = Per(U_{T,S}) / √(∏ᵢ sᵢ! ∏ⱼ tⱼ!)`. With rows indexed by the output pattern
`T` and columns by the input pattern `S`, `φ_1(U) = U` and `φ_n(UV) = φ_n(U) φ_n(V)`. -/
def phi (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) : Op m n := fun T S =>
  (subMat U T S).permanent /
    ((Real.sqrt (((∏ i, ((S : Fin m → ℕ) i).factorial) *
      ∏ j, ((T : Fin m → ℕ) j).factorial : ℕ) : ℝ) : ℝ) : ℂ)

/-- The **adjoint action** `ω_n(U)(X) = φ_n(U) X φ_n(U)†` on `W_n` (Eq. (10), p. 4). -/
def omegaN (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (Op m n) where
  toFun X := phi m n U * X * (phi m n U)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-- The adjoint representation `ω(U) = ⊕ₙ ω_n(U)` on `𝒲`, acting blockwise (Eq. (9), p. 4). -/
def omega (m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (OpSpace m) :=
  DirectSum.toModule ℂ ℕ (OpSpace m) fun n =>
    (DirectSum.lof ℂ ℕ (fun n => Op m n) n).comp (omegaN m n U)

/-- The family `U ↦ ω_n(U)` indexed by the unitary group `U(m)`. -/
def omegaU (m n : ℕ) : Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ (Op m n) :=
  fun U => omegaN m n (U : Matrix (Fin m) (Fin m) ℂ)

/-- The family `U ↦ ω(U)` on `𝒲` indexed by the unitary group `U(m)`. -/
def omegaUW (m : ℕ) : Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ (OpSpace m) :=
  fun U => omega m (U : Matrix (Fin m) (Fin m) ℂ)

lemma sum_cf {m n : ℕ} (h : n ≤ m) :
    (∑ i : Fin m, if (i : ℕ) < n then 1 else 0) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then 1 else 0) m, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [show (Finset.range m).filter (· < n) = Finset.range n by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp

/-- The **collision-free input** `|S_cf⟩ = |1,…,1,0,…,0⟩` with `n` ones among the `m` modes
(p. 6; Eq. (E33), p. 48); it exists only for `n ≤ m`. -/
def Scf (m n : ℕ) (h : n ≤ m) : Cfg m n :=
  ⟨fun i => if (i : ℕ) < n then 1 else 0,
    Finset.Nat.mem_antidiagonalTuple.mpr (sum_cf h)⟩

/-- The **output probability** `p_U(S) = Tr[|S_cf⟩⟨S_cf| φ_n(U)† |S⟩⟨S| φ_n(U)]
= |⟨S|φ_n(U)|S_cf⟩|²` of measuring `S ∈ Φ_m^n` when the collision-free state is sent through the
interferometer `U` (Eq. (24), p. 6; Eq. (E33), p. 48). -/
def pU (m n : ℕ) (h : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ) (S : Cfg m n) : ℝ :=
  Complex.normSq (phi m n U S (Scf m n h))

/-- The **normalized average outcome-collision probability**
`P₂(m,n) = |Φ_m^n| Σ_{S ∈ Φ_m^n} E_{U∼Haar(U(m))}[p_U(S)²]` (Eq. (26), p. 6; Eq. (E32), p. 48).
Defined for `n ≤ m` (the collision-free input needs `n ≤ m`); the value `0` for `n > m` is a
placeholder that no theorem of the mission uses. -/
def P2 (m n : ℕ) : ℝ :=
  if h : n ≤ m then
    (Fintype.card (Cfg m n) : ℝ) *
      ∑ S : Cfg m n, ∫ U, (pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S) ^ 2
        ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin m))
  else 0

/-- The probability `Pr_{U∼U(m), S∼Φ_m^n}[p_U(S) ≥ α/|Φ_m^n|]` of the anti-concentration event
(Definition 2, p. 6; Eq. (E128), p. 55), for `U` Haar-random on `U(m)` and `S` uniform on `Φ_m^n`
independently: `(1/|Φ_m^n|) Σ_S Haar{U : p_U(S) ≥ α/|Φ_m^n|}`. Defined for `n ≤ m`; the value `0`
for `n > m` is a placeholder that no theorem uses. -/
def antiConcProb (m n : ℕ) (α : ℝ) : ℝ :=
  if h : n ≤ m then
    (1 / (Fintype.card (Cfg m n) : ℝ)) *
      ∑ S : Cfg m n, (QAdvFew.PoQOracle.Supplement.haarU (Fin m)).real
        {U | α / (Fintype.card (Cfg m n) : ℝ) ≤ pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S}
  else 0

/-- The **expectation value** `f_U(ρ, O) = Tr[ρ φ(U)† O φ(U)]` of a photon-number-preserving
observable `O` in the state `ρ` evolved by the interferometer `U` (Eq. (30), p. 7). Since `φ(U)`
and `O` are block diagonal, only the diagonal blocks `ρ_k` of `ρ` enter:
`f_U(ρ, O) = Σ_k Tr[ρ_k φ_k(U)† O_k φ_k(U)]` (Eq. (31), p. 8). `ρ` and `O` are given by their
diagonal blocks `ρ_k, O_k ∈ W_k`; the value is the real part of the (possibly infinite) sum, which
is real for Hermitian `ρ_k, O_k`. -/
def fU (m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (ρ O : (k : ℕ) → Op m k) : ℝ :=
  (∑' k, (ρ k * (phi m k U)ᴴ * O k * phi m k U).trace).re

end BosonAntiConc


