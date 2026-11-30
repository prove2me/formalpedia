-- Prove2me | Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:17:50.075808+00:00
-- url     : https://prove2.me/theorems/0a0490d3-71bf-48a6-a922-a227cacc544a
-- title:
--   Hodge Cpt Frame Minor Valuation
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Frame Minor Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
def ColFac {Ω : Type} [Field Ω] (R : Subring Ω) {a b : ℕ} (M : Matrix (Fin a) (Fin b) Ω) (X : Ω) : Prop :=
  ∃ (U : Matrix (Fin a) (Fin b) Ω) (U' : Matrix (Fin b) (Fin a) Ω),
    (∀ i j, U i j ∈ R) ∧ (∀ i j, U' i j ∈ R) ∧ U' * U = 1 ∧ M = X • U
section Pure
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
def inlB (k₀ : K₀) : NonPluckerBlocks (blkF Ψ p q K₀) :=
  ⟨.inl k₀, fun r h => by
    unfold blkF at h
    split_ifs at h
    simp at h⟩
def fullW (τ : Ψ) (hp : 0 < p) : NonPluckerBlocks (blkF Ψ p q K₀) :=
  ⟨.inr ⟨.inl τ, ⟨p - 1, by show p - 1 < p; omega⟩⟩, fun r h => by
    unfold blkF at h
    split_ifs at h with hr
    have e := Sum.inr_injective (Option.some_injective _ h)
    unfold stepOf at e
    split_ifs at e with hl
    · have : (r.2 : ℕ) = p - 1 := by
        rcases r with ⟨τ', i⟩
        simp only [Sigma.mk.injEq, Sum.inl.injEq] at e
        obtain ⟨rfl, e2⟩ := e
        simpa using Fin.val_eq_of_eq (eq_of_heq e2)
      exact hr.1 (by omega)
    · exact Sum.inr_ne_inl (congrArg Sigma.fst e)⟩
def fullO (τ : Ψ) (hq : 0 < q) : NonPluckerBlocks (blkF Ψ p q K₀) :=
  ⟨.inr ⟨.inr τ, ⟨q - 1, by show q - 1 < q; omega⟩⟩, fun r h => by
    unfold blkF at h
    split_ifs at h with hr
    have e := Sum.inr_injective (Option.some_injective _ h)
    unfold stepOf at e
    split_ifs at e with hl
    · exact Sum.inl_ne_inr (congrArg Sigma.fst e)
    · have : (r.2 : ℕ) - p = q - 1 := by
        rcases r with ⟨τ', i⟩
        simp only [Sigma.mk.injEq, Sum.inr.injEq] at e
        obtain ⟨rfl, e2⟩ := e
        simpa using Fin.val_eq_of_eq (eq_of_heq e2)
      exact hr.2 (by have := r.2.2; omega)⟩
abbrev FrameD (n : Ψ ⊕ Ψ → ℕ) (J₀ : K₀ → Type) (Ω : Type) [Field Ω] (p q : ℕ) : Type :=
  FrameData (idx (p := p) (q := q) J₀ n) Ψ (p + q) Ω (blkF Ψ p q K₀)
variable {A x₀}
def c₀ (F : FrameD n J₀ Ω p q) (k₀ : K₀) : J₀ k₀ := F.c (inlB k₀)
variable (A x₀)
def chartX (F : FrameD n J₀ Ω p q) : Ω := ∏ k₀, x₀ ⟨k₀, c₀ F k₀⟩
def zW (F : FrameD n J₀ Ω p q) (τ : Ψ) (hp : 0 < p) : Ω := xb A x₀ ⟨fullW τ hp, F.c (fullW τ hp)⟩
def zO (F : FrameD n J₀ Ω p q) (τ : Ψ) (hq : 0 < q) : Ω := xb A x₀ ⟨fullO τ hq, F.c (fullO τ hq)⟩
def wtOf (r : Ψ × Fin (p + q)) : ℕ := rkW r.2 * m (.inl r.1) + rkO r.2 * m (.inr r.1)
def FrameIds (F : FrameD n J₀ Ω p q) : Prop :=
  (∀ τ, IsBlockDiag p (F.T τ) ∧ (F.T τ).det ≠ 0) ∧
  (∀ r k, blkF Ψ p q K₀ r = some k → ∀ (i : idx J₀ n k) (h : Matrix (Fin (p + q)) (Fin (p + q)) Ω),
    IsBlockDiag p h →
    detFac p r.2 (F.T r.1) * ∑ I, coefF A ⟨k, i⟩ I * minorIJ (F.T r.1 * h) I (stepCols (p + q) p r.2) =
      (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * ∑ I, F.u ⟨k, i⟩ I * minorIJ h I (stepCols (p + q) p r.2)) ∧
  (∀ r k, blkF Ψ p q K₀ r = some k → ∀ I I', IsStepRows (p + q) p r.2 I → IsStepRows (p + q) p r.2 I' →
    ∑ i : idx J₀ n k, F.u' I ⟨k, i⟩ * F.u ⟨k, i⟩ I' = if I = I' then 1 else 0) ∧
  ∀ r, blkF Ψ p q K₀ r = none →
    detFac p r.2 (F.T r.1) * 1 = (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * F.υ r
def BaseGood (R : Subring Ω) (F : FrameD n J₀ Ω p q) : Prop :=
  (∀ k, xb A x₀ ⟨k, F.c k⟩ ≠ 0 ∧ ∀ i, xb A x₀ ⟨k, i⟩ / xb A x₀ ⟨k, F.c k⟩ ∈ R) ∧
  (∀ t I, F.u t I ∈ R ∧ F.u' I t ∈ R) ∧
  ∀ r, blkF Ψ p q K₀ r = none → F.υ r ≠ 0 ∧ F.υ r ∈ R ∧ (F.υ r)⁻¹ ∈ R
end Pure
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
section Pure
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
end Pure
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
section Pure
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
end Pure
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
section Pure
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}
variable (A x₀) in

def aW (F : FrameD n J₀ Ω p q) (τ : Ψ) : Ω := if h : 0 < p then (zW A x₀ F τ h)⁻¹ else 1
end Pure
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt


