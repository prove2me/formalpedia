-- Prove2me | Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
-- name    : Young_Hybrid_Glue411
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:56:52.655124+00:00
-- url     : https://prove2.me/theorems/767343fc-d5a3-5cb3-b867-fa74d42fb209
-- title:
--   Young hybrid large sieve: Glue411 definitions
-- statement:
--   Definitions for module `Glue411` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.validSet`: The admissible inner pairs $(a, b)$ of an outer tuple.
--   - `Young.Hybrid.cfgH`: The kernel of an outer tuple, the inner data summed.
--   - `Young.Hybrid.cfgN₁`: The side-1 norms of an outer tuple.
--   - `Young.Hybrid.cfgN₂`: The side-2 norms of an outer tuple.
--   - `Young.Hybrid.CfgBound`: The twisted bilinear bound asked of the configurations of an outer tuple: for each $(r', k')$ a configuration kernel agreeing with $cfgH$ on the primitive pairs, with its twisted bilinear forms bounded by $Bc r' k'$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Glue411.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# One outer tuple of Lemma 4.11 (Theorem 1.5, stage E2)

After `sum_pairs_lemma411`, an outer tuple contributes
`Σ_x Σ_{χ₁', ζ₁, χ₂', ζ₂} Σ_{r'} pairAvg_R(ν ↦ Σ_{k'} pairAvg_k(θ ↦ F))`.
`config_bound`: if every twisted bilinear form of the configuration `(r', k', γ, γ_k)` is bounded by
`B(r', k')` times the side norms, the contribution of the outer tuple is at most
`Σ_{r', k'} τ(r') τ(k') B(r', k') (Σ_{ν, θ} N₁)^{1/2} (Σ_{ν, θ} N₂)^{1/2}`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

section linear

variable {R : ℕ} [NeZero R]

















end linear



section pairs

variable {k : ℕ}



/-- The admissible inner pairs `(a, b)` of an outer tuple. -/
noncomputable def validSet (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 1 (Qs.sup id) ×ˢ Icc 1 (Qs.sup id)).filter (validInner Qs Qs o)

/-- The kernel of an outer tuple, the inner data summed. -/
noncomputable def cfgH (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (ν₁ : DirichletCharacter ℂ o.2.2.2.2) (θ₁ : DirichletCharacter ℂ k)
    (ν₂ : DirichletCharacter ℂ o.2.2.2.2) (θ₂ : DirichletCharacter ℂ k) : ℂ :=
  ∑ x ∈ validSet Qs o, ∑ χ₁' : DirichletCharacter ℂ x.1,
    ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1), ∑ χ₂' : DirichletCharacter ℂ x.2,
      ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
        F (x.1 * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
          (x.2 * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂

/-- The side-1 norms of an outer tuple. -/
noncomputable def cfgN₁ (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (ν : DirichletCharacter ℂ o.2.2.2.2) (θ : DirichletCharacter ℂ k) : ℝ :=
  ∑ a ∈ (validSet Qs o).image Prod.fst, ∑ χ₁' : DirichletCharacter ℂ a,
    ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1),
      nrm (a * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν)) θ ^ 2

/-- The side-2 norms of an outer tuple. -/
noncomputable def cfgN₂ (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (ν : DirichletCharacter ℂ o.2.2.2.2) (θ : DirichletCharacter ℂ k) : ℝ :=
  ∑ b ∈ (validSet Qs o).image Prod.snd, ∑ χ₂' : DirichletCharacter ℂ b,
    ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
      nrm (b * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν)) θ ^ 2





/-- The twisted bilinear bound asked of the configurations of an outer tuple: for each `(r', k')`
a configuration kernel agreeing with `cfgH` on the primitive pairs, with its twisted bilinear forms
bounded by `Bc r' k'`. -/
def CfgBound (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (Bc : ℕ → ℕ → ℝ) : Prop :=
  ∀ r' (hr : r' ∈ o.2.2.2.2.divisors) k' (hk : k' ∈ k.divisors),
    haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
    haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
    0 ≤ Bc r' k' ∧
    ∃ G : DirichletCharacter ℂ o.2.2.2.2 → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' →
        DirichletCharacter ℂ k → DirichletCharacter ℂ k' → DirichletCharacter ℂ k' → ℂ,
      (∀ γ ψ₁ ψ₂ γk φ₁ φ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → (φ₁⁻¹ * φ₂).IsPrimitive →
        cfgH Qs o F (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
          (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂) = G γ ψ₁ ψ₂ γk φ₁ φ₂) ∧
    ∀ (γ : DirichletCharacter ℂ o.2.2.2.2) (γk : DirichletCharacter ℂ k)
      (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
      (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
      ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
        G γ ψ₁ ψ₂ γk φ₁ φ₂‖ ≤
      Bc r' k' *
        Real.sqrt (∑ φ, ∑ ψ, cfgN₁ Qs o nrm (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ)) *
        Real.sqrt (∑ φ, ∑ ψ, cfgN₂ Qs o nrm (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ))



end pairs

end Young.Hybrid


