-- Prove2me | Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:51.182792+00:00
-- url     : https://prove2.me/theorems/cf9b3f3a-df1c-57fc-ba2f-3f57a157d874
-- title:
--   Schur JT
-- statement:
--   Definitions and structural lemmas for Schur JT, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/SchurJT.lean

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
namespace PositivityTheory.RgJS
variable {m m' : ℕ}
def hN (p : ℕ) (α : Fin m → ℂ) : ℂ := ∑ k ∈ Finset.Nat.antidiagonalTuple m p, ∏ i, α i ^ k i
def hZ (z : ℤ) (α : Fin m → ℂ) : ℂ := if z < 0 then 0 else hN z.toNat α
def jt (α : Fin m → ℂ) (l : Fin m' → ℕ) : ℂ := (Matrix.of fun i j : Fin m' => hZ ((l j : ℤ) - j + i) α).det
def eEx (α : Fin m → ℂ) (i : Fin m) (r : ℕ) : ℂ := ∑ S ∈ (univ.erase i).powersetCard r, ∏ l ∈ S, α l
def altN (α : Fin m → ℂ) (μ : Fin m → ℕ) : ℂ := (Matrix.of fun i j => α i ^ μ j).det
def stair (m : ℕ) : Fin m → ℕ := fun j => m - 1 - j
def padN (m : ℕ) (l : Fin m' → ℕ) : Fin m → ℕ := fun i => if h : (i : ℕ) < m' then l ⟨i, h⟩ else 0
def cjt (m : ℕ) (A : ℝ) (l : Fin m' → ℕ) : ℝ :=
  (m'.factorial : ℝ) * ∏ j, (((l j + m' + 1 : ℕ) : ℝ) ^ m * A ^ l j * max A A⁻¹ ^ m')
def HGen : Prop := ∀ (m : ℕ) (α : Fin m → ℂ) (u : ℂ) (A : ℝ), 0 ≤ A → (∀ i, ‖α i‖ ≤ A) → A * ‖u‖ < 1 →
  HasSum (fun p => hN p α * u ^ p) (∏ i, (1 - α i * u)⁻¹) ∧ ∀ p, ‖hN p α‖ ≤ ((p + 1 : ℕ) : ℝ) ^ m * A ^ p
def ERel : Prop := ∀ (m : ℕ) (α : Fin m → ℂ) (i : Fin m) (p : ℕ),
  α i ^ p = ∑ r ∈ range m, (-1) ^ r * eEx α i r * hZ ((p : ℤ) - r) α
def AltJT : Prop := ∀ (m : ℕ) (α : Fin m → ℂ) (l : Fin m → ℕ), altN α (l + stair m) = altN α (stair m) * jt α l
def JTPad : Prop := ∀ (m m' : ℕ), m' ≤ m → ∀ (α : Fin m → ℂ) (l : Fin m' → ℕ), jt α (padN m l) = jt α l
def SchurJT : Prop := ∀ (m : ℕ) (z : Fin m → ℂˣ) (l : Fin m → ℕ),
  evalAt z (schur fun i => (l i : ℤ)) = jt (fun i => (z i : ℂ)) l
def SumBd : Prop := ∀ (m m' : ℕ) (A B ρ : ℝ), 0 < A → 0 < B → 0 ≤ ρ → ρ * A * B < 1 →
  Summable (fun l : {l : Fin m' → ℕ // Antitone l} => cjt m A l.1 * cjt m' B l.1 * ρ ^ (∑ j, l.1 j)) ∧
  ∀ (α : Fin m → ℂ), (∀ i, ‖α i‖ ≤ A) → ∀ l : Fin m' → ℕ, ‖jt α l‖ ≤ cjt m A l
def BetaGen : Prop := ∀ (m m' : ℕ) (α : Fin m → ℂ) (β : Fin m' → ℂˣ) (X : ℂ) (A B : ℝ), 0 < A → 0 < B →
  (∀ i, ‖α i‖ ≤ A) → (∀ j, ‖(β j : ℂ)‖ ≤ B) → ‖X‖ * A * B < 1 → Pairwise (fun j j' => (β j : ℂ) ≠ β j') →
  HasSum (fun l : {l : Fin m' → ℕ // Antitone l} => jt α l.1 * evalAt β (schur fun j => (l.1 j : ℤ)) * X ^ (∑ j, l.1 j))
    (∏ i, ∏ j, (1 - α i * β j * X)⁻¹)
def BetaAll : Prop := ∀ (m m' : ℕ) (α : Fin m → ℂ) (β : Fin m' → ℂˣ) (X : ℂ) (A B : ℝ), 0 < A → 0 < B →
  (∀ i, ‖α i‖ ≤ A) → (∀ j, ‖(β j : ℂ)‖ ≤ B) → ‖X‖ * A * B < 1 →
  HasSum (fun l : {l : Fin m' → ℕ // Antitone l} => jt α l.1 * evalAt β (schur fun j => (l.1 j : ℤ)) * X ^ (∑ j, l.1 j))
    (∏ i, ∏ j, (1 - α i * β j * X)⁻¹)
def Cauchy : Prop := ∀ (m m' : ℕ), m' ≤ m → ∀ (α : Fin m → ℂˣ) (β : Fin m' → ℂˣ) (X : ℂ) (A B : ℝ),
  (∀ i, ‖(α i : ℂ)‖ ≤ A) → (∀ j, ‖(β j : ℂ)‖ ≤ B) → ‖X‖ * A * B < 1 →
  Summable (fun l : {l : Fin m' → ℕ // Antitone l} =>
    ‖evalAt α (schur fun i => (padN m l.1 i : ℤ)) * evalAt β (schur fun j => (l.1 j : ℤ)) * X ^ (∑ j, l.1 j)‖) ∧
  HasSum (fun l : {l : Fin m' → ℕ // Antitone l} =>
    evalAt α (schur fun i => (padN m l.1 i : ℤ)) * evalAt β (schur fun j => (l.1 j : ℤ)) * X ^ (∑ j, l.1 j))
    (∏ i, ∏ j, (1 - (α i : ℂ) * β j * X)⁻¹)
end PositivityTheory.RgJS


