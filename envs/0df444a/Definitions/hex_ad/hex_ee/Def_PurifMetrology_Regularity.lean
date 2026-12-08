-- Prove2me | Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
-- name    : PurifMetrology_Regularity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:49.99082+00:00
-- url     : https://prove2.me/theorems/adee61af-391e-523e-9b94-3dfc97bd3996
-- title:
--   Appendix A — regularity conditions (1)–(9) for the parameterized state
-- statement:
--   The parameterized state is ρ : ℝ^m → ℂ^{d×d} with eigen-decomposition data λ_i : ℝ^m → ℝ and |e_i⟩ : ℝ^m → ℂ^d (i ∈ Fin d, indices from 0, so the support indices are i < r).
--
--   SpectralOn S ρ r λ e (Appendix A (2)–(4) on S): for θ ∈ S, Tr ρ_θ = 1, {|e_i,θ⟩} is orthonormal, ρ_θ = Σ_i λ_i,θ |e_i,θ⟩⟨e_i,θ|, λ_i,θ > 0 for i < r, λ_i,θ = 0 for i ≥ r, the positive eigenvalues are distinct, and every λ_i and every entry of |e_i⟩ is three times continuously differentiable on S.
--
--   RegularOn S (Appendix A (2)–(6)): SpectralOn S, ρ injective on S (5), and J(ρ_θ) ≻ 0 for θ ∈ S (6).
--
--   AppendixA Θ (conditions (1)–(6)): Θ ⊆ ℝ^m is open and bounded and RegularOn Θ.
--
--   AppendixA_Thm2 Θ Θ⋄ (conditions (1)–(9), assumed by Theorem 2 and Lemmas S1–S6): Θ open and bounded; Θ⋄ open and bounded with closure Θ ⊆ Θ⋄ (9); RegularOn Θ⋄ (9: all regularity assumptions except (1) extend to Θ⋄); (7) there is c > 0 with λ_i,θ ≥ c for all θ ∈ Θ⋄ and i < r; (8) there are a, b > 0 with a·1 ⪯ J(ρ_θ) ⪯ b·1 for all θ ∈ Θ⋄.
--
--   **Formalization Note** Appendix A (2) prints ρθ ∈ ℝ^{d×d}; the state is read as a complex density matrix (the real case is included). Condition (2) (ρ is C³) and the rank r and positivity in (3) are consequences of (4) with C³ data and are not repeated. Because (9) extends every regularity assumption except (1), (7) and (8) are stated on Θ⋄.
-- source:
--   arXiv:2605.03975v3, Appendix A, SM p. 1 (PDF 9); Preliminaries, p. 2

import Mathlib
import Definitions.hex_37.hex_22.Def_PurifMetrology_qfim

/-!
# Regularity conditions of Appendix A

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3,
Appendix A, SM p. 1 (PDF 9), and the Preliminaries, p. 2.

The family is `ρ : ℝ^m → ℂ^{d×d}` (Appendix A (2) prints `ℝ^{d×d}`; the complex case is the one the
paper uses and contains the real one).  The eigen-decomposition of condition (4) is the data
`lam : Fin d → ℝ^m → ℝ`, `e : Fin d → ℝ^m → ℂ^d`, indexed from `0`: the support is
`{i : Fin d | i < r}` (the paper's `i ≤ r`), and `lam i θ = 0` for `i ≥ r`.

* `SpectralOn S ρ r lam e`: conditions (2)–(4) on `S`, plus `Tr ρ_θ = 1` (density matrices).
  Condition (2) (`ρ` is `C³`) and the rank / positive-semidefiniteness of (3) are consequences of
  (4) (`ρ_θ = Σ_{i<r} λ_i |e_i⟩⟨e_i|` with `C³` data, `λ_i > 0`, orthonormal `e_i`) and are not
  repeated.
* `RegularOn S ρ r lam e`: (2)–(6) on `S`: adds (5) `ρ` injective on `S` and (6) `J(ρ_θ) ≻ 0`.
* `AppendixA Θ ρ r lam e`: (1)–(6): `Θ` open and bounded and (2)–(6) on `Θ`.
* `AppendixA_Thm2 Θ Θd ρ r lam e`: (1)–(9): `Θ` open and bounded; an open bounded `Θd = Θ⋄` with
  `closure Θ ⊆ Θd` (9) on which (2)–(6) hold together with the uniform bounds (7) and (8) (condition
  (9): "all regularity assumptions (except for (1)) extend from `Θ` to `Θ⋄`").
-/

namespace PurifMetrology

open Matrix

variable {m d : ℕ}

/-- Appendix A (2)–(4) on the set `S`, for the density-matrix family `ρ` with eigen-decomposition
`(lam, e)` of rank `r`. -/
structure SpectralOn (S : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)) : Prop where
  /-- `ρ_θ` is a state: unit trace (positivity follows from `decomp`, `pos`, `zero`). -/
  trace_one : ∀ θ ∈ S, (ρ θ).trace = 1
  /-- (4) `{|e_i,θ⟩}_{i ≤ d}` is an orthonormal basis of `ℂ^d`. -/
  orthonormal : ∀ θ ∈ S, ∀ i j, star (e i θ) ⬝ᵥ e j θ = if i = j then 1 else 0
  /-- (4) `ρ_θ = Σ_i λ_i,θ |e_i,θ⟩⟨e_i,θ|`. -/
  decomp : ∀ θ ∈ S, ρ θ = ∑ i : Fin d, (lam i θ : ℂ) • vecMulVec (e i θ) (star (e i θ))
  /-- (3)–(4) `λ_i,θ > 0` for the `r` support indices. -/
  pos : ∀ θ ∈ S, ∀ i : Fin d, (i : ℕ) < r → 0 < lam i θ
  /-- (4) `λ_i,θ = 0` for `i ≥ r + 1` (indices `≥ r` from `0`). -/
  zero : ∀ θ ∈ S, ∀ i : Fin d, r ≤ (i : ℕ) → lam i θ = 0
  /-- (3) the positive eigenvalues are distinct. -/
  distinct : ∀ θ ∈ S, ∀ i j : Fin d, (i : ℕ) < r → (j : ℕ) < r → lam i θ = lam j θ → i = j
  /-- (4) every `λ_i,θ` is three times continuously differentiable. -/
  smooth_lam : ∀ i, ContDiffOn ℝ 3 (lam i) S
  /-- (4) every `|e_i,θ⟩` is three times continuously differentiable (entrywise). -/
  smooth_e : ∀ i a, ContDiffOn ℝ 3 (fun θ => e i θ a) S

/-- Appendix A (2)–(6) on the set `S`. -/
structure RegularOn (S : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)) : Prop where
  spectral : SpectralOn S ρ r lam e
  /-- (5) `θ` is identifiable: `ρ` is injective. -/
  injective : Set.InjOn ρ S
  /-- (6) `J(ρ_θ) ≻ 0`. -/
  qfim_posDef : ∀ θ ∈ S, (qfim ρ θ).PosDef

/-- Appendix A (1)–(6): `Θ ⊆ ℝ^m` open and bounded, and (2)–(6) on `Θ`. -/
structure AppendixA (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)) : Prop where
  isOpen : IsOpen Θ
  isBounded : Bornology.IsBounded Θ
  regular : RegularOn Θ ρ r lam e

/-- Appendix A (1)–(9), the hypotheses of Theorem 2 and of Lemmas S1–S6: `Θ` open and bounded (1);
an open bounded `Θd` (the paper's `Θ⋄`) with `closure Θ ⊆ Θd` on which (2)–(6) hold (9), with the
uniform constants of (7) and (8) on `Θd`. -/
structure AppendixA_Thm2 (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)) : Prop where
  isOpen : IsOpen Θ
  isBounded : Bornology.IsBounded Θ
  /-- (9) `Θ⋄` is open and bounded. -/
  isOpen_ext : IsOpen Θd
  isBounded_ext : Bornology.IsBounded Θd
  /-- (9) `Θ ⊆ closure Θ ⊆ Θ⋄`. -/
  closure_subset : closure Θ ⊆ Θd
  /-- (9) the regularity conditions (2)–(6) hold on `Θ⋄`. -/
  regular : RegularOn Θd ρ r lam e
  /-- (7) the minimum non-zero eigenvalue of `ρ_θ` is above a positive constant. -/
  eig_lower : ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Θd, ∀ i : Fin d, (i : ℕ) < r → c ≤ lam i θ
  /-- (8) the minimum (maximum) eigenvalue of `J(ρ_θ)` is above (below) a positive constant:
  `a • 1 ⪯ J(ρ_θ) ⪯ b • 1`. -/
  qfim_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ θ ∈ Θd,
    (qfim ρ θ - a • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      (b • (1 : Matrix (Fin m) (Fin m) ℝ) - qfim ρ θ).PosSemidef

end PurifMetrology


