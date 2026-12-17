-- Prove2me | Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
-- name    : Young_Hybrid_PairAvgBound
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:54:18.864007+00:00
-- url     : https://prove2.me/theorems/f9a184f7-7720-5826-a3e2-580ad8879741
-- title:
--   Young hybrid large sieve: PairAvgBound definitions
-- statement:
--   Definitions for module `PairAvgBound` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.pairAvgX`: The conductor average with the kernel in the variables $(\gamma , \psi _1, \psi _2)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairAvgBound.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

/-!
# Bounding the conductor averages of Lemma 4.9 (Theorem 1.5, stage E2)

`pairAvg H r' = |G_{r'}|⁻¹ Σ_γ Σ_u c(u) Σ_{ψ₁, ψ₂} \bar ψ₁(u) ψ₂(u) H(γψ₁, γψ₂)`.
`norm_pairAvg_le`: if every twisted bilinear form `Σ_{ψ₁, ψ₂} \bar w₁(ψ₁) w₂(ψ₂) H(γψ₁, γψ₂)` with
`|wᵢ| ≤ 1` is at most `B (Σ_{ψ₁} n₁(γψ₁)²)^{1/2} (Σ_{ψ₂} n₂(γψ₂)²)^{1/2}`, then
`|pairAvg H r'| ≤ (Σ_u |c(u)|) B (Σ_ν n₁(ν)²)^{1/2} (Σ_ν n₂(ν)²)^{1/2}` (Cauchy–Schwarz over `γ`).
(`sum_norm_cPrim_le`: `Σ_u |c(u)| ≤ τ(r')`.)
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid







/-- The conductor average with the kernel in the variables `(γ, ψ₁, ψ₂)`. -/
noncomputable def pairAvgX {R r' : ℕ} [NeZero r']
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) : ℂ :=
  (Fintype.card (DirichletCharacter ℂ r') : ℂ)⁻¹ *
    ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', ψ₁⁻¹ u * ψ₂ u * H γ ψ₁ ψ₂







end Young.Hybrid


