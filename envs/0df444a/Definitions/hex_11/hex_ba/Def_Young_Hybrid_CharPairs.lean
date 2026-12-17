-- Prove2me | Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
-- name    : Young_Hybrid_CharPairs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:04.974603+00:00
-- url     : https://prove2.me/theorems/11ba6ab5-65c2-55e6-86e4-b1bf4f11e082
-- title:
--   Young hybrid large sieve: CharPairs definitions
-- statement:
--   Definitions for module `CharPairs` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.neZero_of_dvd`
--   - `Young.Hybrid.splitA`: $A_{\delta ,u} = Σ_{\psi  mod k'} b_{\delta \psi } \psi ^{-1}(u)$.
--   - `Young.Hybrid.splitTerm`: The $k'$-term of (4.14): $|G_{k'}|^{-1} Σ_\delta  Σ_u c_{k'}(u) |A_{\delta ,u}|^2$.
--   - `Young.Hybrid.pairAvg`: The $r'$-term of the pair decomposition: $|G_{r'}|^{-1} Σ_\gamma  Σ_u c_{r'}(u) Σ_{\psi _1, \psi _2} \psi _1^{-1}(u) \psi _2(u) H(\gamma \psi _1, \gamma \psi _2)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharPairs.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

/-!
# Pairs of characters with a given conductor of the quotient (Theorem 1.5, stage C)

Lemma 4.6, Corollary 4.7 and Lemma 4.9 of the paper. Write `G_q` for the characters mod `q`, and
for `r ∣ q` view `G_r ⊆ G_q` through `changeLevel`.

Instead of a transversal of `G_q / G_r`, we average over all `γ ∈ G_q` with weight `1/|G_r|`;
each pair `(χ₁, χ₂)` with `χ₁⁻¹ χ₂ ∈ G_r` arises from exactly `|G_r|` triples `(γ, ψ₁, ψ₂)`.

* `sum_pairs_factorsThrough_eq` (Lemma 4.6):
  `Σ_{χ₁⁻¹χ₂ ∈ G_r} F(χ₁, χ₂) = |G_r|⁻¹ Σ_{γ ∈ G_q} Σ_{ψ₁, ψ₂ ∈ G_r} F(γψ₁, γψ₂)`.
* `sum_pairs_conductor_eq` (Corollary 4.7): with `cond(χ₁⁻¹χ₂) = r` the right side gets the
  factor `Σ_u c_r(u) ψ₁⁻¹(u) ψ₂(u)`, which separates `ψ₁` from `ψ₂`.
* `normSq_sum_char_eq` (Lemma 4.9, (4.14)):
  `|Σ_θ b_θ|² = Σ_{k' ∣ k} |G_{k'}|⁻¹ Σ_{δ ∈ G_k} Σ_u c_{k'}(u) (Σ_{θ'} b_{δθ'} θ'(u)) conj(…)`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q r : ℕ} [NeZero q] [NeZero r]









theorem neZero_of_dvd {k k' : ℕ} [NeZero k] (hk : k' ∣ k) : NeZero k' :=
  ⟨fun h ↦ by subst h; exact NeZero.ne k (zero_dvd_iff.1 hk)⟩

/-- `A_{δ,u} = Σ_{ψ mod k'} b_{δψ} ψ⁻¹(u)`. -/
noncomputable def splitA {k k' : ℕ} [NeZero k'] (hk : k' ∣ k) (b : DirichletCharacter ℂ k → ℂ)
    (δ : DirichletCharacter ℂ k) (u : (ZMod k')ˣ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ k', b (δ * changeLevel hk ψ) * ψ⁻¹ u

/-- The `k'`-term of (4.14): `|G_{k'}|⁻¹ Σ_δ Σ_u c_{k'}(u) |A_{δ,u}|²`. -/
noncomputable def splitTerm {k : ℕ} [NeZero k] (b : DirichletCharacter ℂ k → ℂ) (k' : ℕ)
    (hk : k' ∣ k) : ℂ :=
  haveI := neZero_of_dvd hk
  (Fintype.card (DirichletCharacter ℂ k') : ℂ)⁻¹ *
    ∑ δ : DirichletCharacter ℂ k, ∑ u : (ZMod k')ˣ,
      cPrim k' u * (splitA hk b δ u * conj (splitA hk b δ u))



/-- The `r'`-term of the pair decomposition: `|G_{r'}|⁻¹ Σ_γ Σ_u c_{r'}(u) Σ_{ψ₁, ψ₂} ψ₁⁻¹(u) ψ₂(u)
H(γψ₁, γψ₂)`. -/
noncomputable def pairAvg {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) (r' : ℕ) (hr : r' ∣ R) : ℂ :=
  haveI := neZero_of_dvd hr
  (Fintype.card (DirichletCharacter ℂ r') : ℂ)⁻¹ *
    ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        ψ₁⁻¹ u * ψ₂ u * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)



end Young.Hybrid


