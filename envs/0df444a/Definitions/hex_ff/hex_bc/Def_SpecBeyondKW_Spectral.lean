-- Prove2me | Definitions.hex_ff.hex_bc.Def_SpecBeyondKW_Spectral
-- name    : SpecBeyondKW_Spectral
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:11.85051+00:00
-- url     : https://prove2.me/theorems/ffbc026b-2799-509e-8b4d-3b6baf649fea
-- title:
--   Spectral projectors and the bucketing projector (Definition 5.2)
-- statement:
--   The eigenvalue set and spectral projector at $x$ of a Hermitian matrix (measuring an observable outputs its eigenvalue $x$ with probability $\mathrm{tr}(E_x\tau)$), and the bucketing projector $\Pi$ onto the eigenvectors of $\hat\rho$ with eigenvalue $\ge B$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Definition 5.2, p. 36 (PDF 36)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- The set of eigenvalues of a Hermitian matrix (empty for a non-Hermitian one). -/
def eigvals {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a a ℂ) : Finset ℝ :=
  if h : M.IsHermitian then Finset.univ.image h.eigenvalues else ∅

/-- The spectral projector of a Hermitian `M` at `x`: the orthogonal projector onto the
`x`-eigenspace, `Σ_{i : λᵢ = x} |eᵢ⟩⟨eᵢ|` for an orthonormal eigenbasis `{eᵢ}` (the columns of
Mathlib's `eigenvectorUnitary`); it does not depend on the eigenbasis. `0` when `x` is not an
eigenvalue (and for a non-Hermitian `M`). Measuring the observable `M` means measuring
`{specProj M x}_x` and outputting `x` (p. 20). -/
def specProj {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a a ℂ) (x : ℝ) : Matrix a a ℂ :=
  if h : M.IsHermitian then
    ∑ i, if h.eigenvalues i = x then
      pure (fun y => (h.eigenvectorUnitary : Matrix a a ℂ) y i) else 0
  else 0

/-- **The bucketing projector** (Definition 5.2, step 1(a), p. 36): the projector `Π` onto the
eigenvectors of the Hermitian `ρ̂` with eigenvalue at least `B` (the sum of the spectral
projectors at eigenvalues `≥ B`; no tie-breaking is involved). -/
def bucketProj {a : Type} [Fintype a] [DecidableEq a] (ρhat : Matrix a a ℂ) (B : ℝ) :
    Matrix a a ℂ :=
  if h : ρhat.IsHermitian then
    ∑ i, if B ≤ h.eigenvalues i then
      pure (fun y => (h.eigenvectorUnitary : Matrix a a ℂ) y i) else 0
  else 0

end SpecBeyondKW


