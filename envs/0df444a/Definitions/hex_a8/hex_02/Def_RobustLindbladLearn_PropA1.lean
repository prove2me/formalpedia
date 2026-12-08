-- Prove2me | Definitions.hex_a8.hex_02.Def_RobustLindbladLearn_PropA1
-- name    : RobustLindbladLearn_PropA1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:33:39.448507+00:00
-- url     : https://prove2.me/theorems/a8024886-00f4-5bad-97fa-5237a113a0ff
-- title:
--   The diagonal dissipator, probes and design rows of Proposition A.1
-- statement:
--   On 2m qubits (shared s_j = site j−1, markers p_j = site m+j−1): the supports and strings P_j = Z_{p_j}Z_{s_j}Z_{s_{j−1}}Z_{s_{j−3}}, the decomposition into the terms P_jρP_j − ρ, the dissipator L, the real unknowns of the Hermitian coefficient matrix on Ŝ_D, L_a, the design rows a ↦ 2^{−2m}Tr[O L_a†(Q)], the probes X_{s_i}, the ∞→∞ norm of a real matrix, and λ⋆ (largest real root of λ³ = λ² + 1).
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Appendix A, pp. 58–60

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# The construction of Proposition A.1 (rank-only completion can be ill-conditioned)

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2, Appendix A, Proposition A.1 and its
proof (pp. 58–60).

On `2m` qubits, the shared qubits `s_1, …, s_m` are the sites `0, …, m − 1` and the private markers
`p_1, …, p_m` are the sites `m, …, 2m − 1` (0-indexed: `s_{j+1} = j`, `p_{j+1} = m + j`). The
strings are `P_j = Z_{p_j} Z_{s_j} Z_{s_{j−1}} Z_{s_{j−3}}` (factors with indices outside
`{1, …, m}` omitted) and the dissipator is `L(ρ) = Σ_j (P_j ρ P_j − ρ)`. The design rows are the
linear functionals `a ↦ 2^{−2m} Tr[O L_a†(Q)]` of the Hermitian dissipative coefficient matrix `a`
on the candidate support `Ŝ_D = {P_1, …, P_m}`, `L_a = Σ_{j,ℓ} a_{jℓ}(P_j · P_ℓ − ½{P_ℓ P_j, ·})`,
in the real coordinates `(a_11, …, a_mm, Re a_{jℓ}, Im a_{jℓ} (j < ℓ))`.
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {m : ℕ}

/-- The shared qubit `s_{j+1}` (0-indexed `j`). -/
def sQ (j : Fin m) : Fin (2 * m) := ⟨j.val, by omega⟩

/-- The private marker qubit `p_{j+1}` (0-indexed `j`). -/
def pQ (j : Fin m) : Fin (2 * m) := ⟨m + j.val, by omega⟩

/-- The support `{p_j, s_j, s_{j−1}, s_{j−3}}` of `P_j` (0-indexed, out-of-range factors omitted). -/
def suppA1 (j : Fin m) : Finset (Fin (2 * m)) :=
  {pQ j, sQ j} ∪ (if h : 1 ≤ j.val then {sQ ⟨j.val - 1, by omega⟩} else ∅) ∪
    (if h : 3 ≤ j.val then {sQ ⟨j.val - 3, by omega⟩} else ∅)

/-- `P_j = Z_{p_j} Z_{s_j} Z_{s_{j−1}} Z_{s_{j−3}}`. -/
def PA1 (j : Fin m) : Pauli (2 * m) := zString (suppA1 j)

/-- The local data of the term `L_j(ρ) = P_j ρ P_j − ρ` on the region `supp P_j`: no Hamiltonian
and the single jump operator `P_j`. -/
def DA1 (m : ℕ) : Decomp (2 * m) := fun e =>
  if h : ∃ j : Fin m, suppA1 j = e then
    ⟨fun _ => 0, 1, fun _ P => if P = PA1 h.choose then 1 else 0⟩
  else ⟨fun _ => 0, 0, fun a _ => Fin.elim0 a⟩

/-- The diagonal dissipator `L(ρ) = Σ_j (P_j ρ P_j − ρ)`. -/
def LA1 (m : ℕ) : SOp (2 * m) := ∑ j : Fin m, (lr (pm (PA1 j)) (pm (PA1 j)) - lr 1 1)

/-- The real unknowns of the Hermitian dissipative coefficient matrix on `Ŝ_D`: the diagonal
entries, and the real (`false`) and imaginary (`true`) parts of the entries above the diagonal. -/
abbrev UnkA1 (m : ℕ) : Type := Fin m ⊕ ({p : Fin m × Fin m // p.1 < p.2} × Bool)

/-- The Hermitian matrix `a` with real coordinates `u`. -/
def aOf (u : UnkA1 m → ℝ) (j l : Fin m) : ℂ :=
  if hjl : j = l then (u (Sum.inl j) : ℂ)
  else if h : j < l then (u (Sum.inr (⟨(j, l), h⟩, false)) : ℂ) +
      (u (Sum.inr (⟨(j, l), h⟩, true)) : ℂ) * Complex.I
  else if h' : l < j then (u (Sum.inr (⟨(l, j), h'⟩, false)) : ℂ) -
      (u (Sum.inr (⟨(l, j), h'⟩, true)) : ℂ) * Complex.I
  else 0

/-- `L_a = Σ_{j,ℓ} a_{jℓ} (P_j · P_ℓ − ½{P_ℓ P_j, ·})`. -/
def LaA1 (u : UnkA1 m → ℝ) : SOp (2 * m) :=
  ∑ j : Fin m, ∑ l : Fin m, aOf u j l • dissBasis (PA1 j) (PA1 l)

/-- The design row of the probe `(O, Q)`: the coefficient vector of the real linear functional
`u ↦ 2^{−2m} Tr[O L_{a(u)}†(Q)]` (real for Hermitian `a`). -/
def rowA1 (O Q : Pauli (2 * m)) (c : UnkA1 m) : ℝ :=
  ((pm O * app (adjHS (LaA1 (fun c' => if c' = c then 1 else 0))) (pm Q)).trace /
    (2 : ℂ) ^ (2 * m)).re

/-- The probe `O_i = Q_i = X_{s_i}`. -/
def probeA1 (i : Fin m) : Pauli (2 * m) := single (sQ i) 1

/-- The max-row-sum norm `‖C‖_{∞→∞} = max_i Σ_j |C_{ij}|` of a real square matrix. -/
def infNormMat {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) : ℝ := ⨆ i : ι, ∑ j, |C i j|

/-- `λ⋆`: the largest real root of `λ³ = λ² + 1` (`≈ 1.46557`; the polynomial has exactly one real
root). -/
def lamStar : ℝ := sSup {x : ℝ | x ^ 3 = x ^ 2 + 1}

end RobustLindbladLearn


