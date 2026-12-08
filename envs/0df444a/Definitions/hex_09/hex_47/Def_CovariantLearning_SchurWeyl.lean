-- Prove2me | Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl
-- name    : CovariantLearning_SchurWeyl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:41.961992+00:00
-- url     : https://prove2.me/theorems/094753d9-55cc-56bf-bc60-0107386ee0ae
-- title:
--   PCovChan_{k,d}, Young-diagram data, Kronecker coefficients, w_{µν}, the Young window Y^d_k(∆), P_{k,d}(∆), c_ν, D_∆, r_Y, D_Y, weak Schur sampling
-- statement:
--   # Permutation symmetry: Schur-Weyl data, Young windows, compressed Choi spaces
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8, Eqs. (14)-(20)),
--   Sec. 4.3 (p. 23, Eq. (117)), Sec. 5 (p. 24, Eqs. (121)-(123)), Sec. 5.2 (pp. 33-34,
--   Eqs. (201)-(211)), Appendix D.2 (p. 83, Eqs. (581)-(584)), Appendix E (Prop. 31, p. 92).
--
--   Reused published definitions (`QAlgorithms.Schur`): `Partition d k` (Young diagrams `λ ⊢_d k`
--   with `k` boxes and at most `d` rows), `tensorPermutation d k σ = π_d(σ)` (Eq. (14)),
--   `spechtSpace λ` (so `d_λ = dim S_λ`), `schurModule λ` (so `m^{(d)}_λ = dim U^{(d)}_λ`),
--   `spechtCharacter λ σ` (the character `χ_λ(σ)`), and `isotypicProjector λ`, the projector onto the
--   `λ`-isotypic component of `(ℂ^d)^{⊗k}`, which is the Young projector `P_λ` of Eq. (20) (the
--   isotypic projector does not depend on the choice of Schur transform).
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8), Sec. 5 (p. 24, Eqs. (121)-(123)), Sec. 5.2 (pp. 33-34, Eqs. (201)-(211)), Appendix D.2 (p. 83, Eqs. (581)-(584))

import Mathlib
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Permutation symmetry: Schur-Weyl data, Young windows, compressed Choi spaces

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.3 (p. 8, Eqs. (14)-(20)),
Sec. 4.3 (p. 23, Eq. (117)), Sec. 5 (p. 24, Eqs. (121)-(123)), Sec. 5.2 (pp. 33-34,
Eqs. (201)-(211)), Appendix D.2 (p. 83, Eqs. (581)-(584)), Appendix E (Prop. 31, p. 92).

Reused published definitions (`QAlgorithms.Schur`): `Partition d k` (Young diagrams `λ ⊢_d k`
with `k` boxes and at most `d` rows), `tensorPermutation d k σ = π_d(σ)` (Eq. (14)),
`spechtSpace λ` (so `d_λ = dim S_λ`), `schurModule λ` (so `m^{(d)}_λ = dim U^{(d)}_λ`),
`spechtCharacter λ σ` (the character `χ_λ(σ)`), and `isotypicProjector λ`, the projector onto the
`λ`-isotypic component of `(ℂ^d)^{⊗k}`, which is the Young projector `P_λ` of Eq. (20) (the
isotypic projector does not depend on the choice of Schur transform).
-/

namespace CovariantLearning

open QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-- `PCovChan_{k,d}` (Eq. (121)): channels on `(ℂ^d)^{⊗k}` covariant under `S_k` acting by `π_d`
on input and output. -/
def PCovChan (k d : ℕ) : Set (LMap (Fin k → Fin d) (Fin k → Fin d)) :=
  covChan (G := Equiv.Perm (Fin k)) (permOp k (Fin d)) (permOp k (Fin d))

/-- `d_λ = dim S_λ`. -/
def dimS {d k : ℕ} (μ : Partition d k) : ℕ := Module.finrank ℂ (spechtSpace μ)

/-- `m^{(d)}_λ = dim U^{(d)}_λ`. -/
def multU {d k : ℕ} (μ : Partition d k) : ℕ := Module.finrank ℂ (schurModule μ)

/-- A Young diagram with `k` boxes has at most `k` rows. -/
theorem colLen_le_of_partition {d k : ℕ} (μ : Partition d k) : μ.val.colLen 0 ≤ k := by
  by_contra h
  have hmem : (k, 0) ∈ μ.val := YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_not_ge h)
  exact absurd (partition_cell_bound μ hmem).1 (lt_irrefl k)

/-- View `λ ⊢_d k` as a Young diagram `λ ⊢ k` (at most `k` rows). -/
def toFull {d k : ℕ} (μ : Partition d k) : Partition k k :=
  ⟨μ.val, μ.property.1, colLen_le_of_partition μ⟩

/-- View `λ ⊢_d k` as a diagram with at most `D ≥ d` rows. -/
def liftRows {d D k : ℕ} (h : d ≤ D) (μ : Partition d k) : Partition D k :=
  ⟨μ.val, μ.property.1, le_trans μ.property.2 h⟩

/-- The Kronecker coefficient `g_{μαν} = (1/k!) Σ_σ χ_μ(σ) χ_α(σ) χ_ν(σ)` (the multiplicity of
`S_ν` in `S_μ ⊗ S_α`; characters of `S_k` are real). -/
def kronCoef {d k : ℕ} (μ α : Partition d k) (ν : Partition k k) : ℝ :=
  (((k.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin k),
    spechtCharacter (toFull μ) σ * spechtCharacter (toFull α) σ * spechtCharacter ν σ).re

/-- `w_{µν} = Σ_{α ⊢_d k} m^{(d)}_µ m^{(d)}_α g_{µαν}` (Eq. (204)). -/
def wCoef {d k : ℕ} (μ : Partition d k) (ν : Partition k k) : ℝ :=
  ∑ α : Partition d k, (multU μ : ℝ) * multU α * kronCoef μ α ν

/-- Row lengths `λ_1 ≥ ⋯ ≥ λ_d` (padded with zeros). -/
def rowsOf {d k : ℕ} (μ : Partition d k) : Fin d → ℕ := fun i => μ.val.rowLen i

/-- The centered Young window `Y^d_k(∆)` (Eq. (205)):
`‖x‖₁ ≤ √(d(d+1)∆)` with `x_i = (λ_i - k/d)/√k`. -/
def youngWindow (d k : ℕ) (Δ : ℝ) : Finset (Partition d k) :=
  Finset.univ.filter fun μ =>
    ∑ i, |((rowsOf μ i : ℝ) - (k : ℝ) / d) / Real.sqrt k| ≤ Real.sqrt ((d : ℝ) * (d + 1) * Δ)

/-- `P_{k,d}(∆) = Σ_{µ ∈ Y^d_k(∆)} P_µ` (Eq. (208)). -/
def Pkd (d k : ℕ) (Δ : ℝ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  ∑ μ ∈ youngWindow d k Δ, isotypicProjector μ

/-- `c_ν(Y) = Σ_{µ ∈ Y} w_{µν}` for a set `Y` of input diagrams (Eqs. (207), (582)). -/
def cNu {d k : ℕ} (Y : Finset (Partition d k)) (ν : Partition k k) : ℝ := ∑ μ ∈ Y, wCoef μ ν

/-- `D_Y = Σ_{ν ⊢ k} c_ν(Y)²` (Eqs. (210), (584)). -/
def DY {d k : ℕ} (Y : Finset (Partition d k)) : ℝ := ∑ ν : Partition k k, cNu Y ν ^ 2

/-- The compressed dimension `D_∆ = Σ_ν c_ν(∆)²` (Eq. (210)). -/
def Ddelta (d k : ℕ) (Δ : ℝ) : ℝ := DY (youngWindow d k Δ)

/-- `r_Y = Σ_{µ ∈ Y} d_µ m^{(d)}_µ` (Eq. (584)). -/
def rY {d k : ℕ} (Y : Finset (Partition d k)) : ℝ := ∑ μ ∈ Y, (dimS μ : ℝ) * multU μ

/-- Weak Schur sampling (Eq. (211)): `Prob[λ = λ′] = Tr[P_{λ′} ρ^{⊗k}]`. -/
def wssProb {d k : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (μ : Partition d k) : ℝ :=
  (isotypicProjector μ * tpow k ρ).trace.re

/-- The spectrum of a Hermitian `ρ` in nonincreasing order (`spec(ρ)` of Lemma 11). -/
def specSorted {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : ρ.IsHermitian) : Fin d → ℝ :=
  fun i => h.eigenvalues₀ (Fin.cast (by simp) i)

/-- `m^{(d³)}_λ` for `λ ⊢_d k` (Eq. (123)). -/
def multU3 {d k : ℕ} (μ : Partition d k) : ℕ :=
  multU (liftRows (Nat.le_self_pow (by norm_num : (3 : ℕ) ≠ 0) d) μ)

end CovariantLearning


