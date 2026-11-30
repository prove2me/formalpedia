-- Prove2me | Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:54.677887+00:00
-- url     : https://prove2.me/theorems/9ec20240-d57a-54c4-a00b-517ec74c2a9c
-- title:
--   Hodge Cpt Frame Change Determinant
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Frame Change Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeDeterminant.lean

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Theorems.hex_54.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_PB_BasesOver_refl
import Theorems.hex_07.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_refl
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
section Point
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
end Point
section Blocks
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ}
abbrev FullStep (Ψ : Type) (p q : ℕ) : Type := {t : StepIx Ψ p q // (t.2 : ℕ) + 1 = rk Ψ p q t.1}
theorem blkF_ne_full (K₀ : Type) (t : FullStep Ψ p q) (r : Ψ × Fin (p + q)) :
    blkF Ψ p q K₀ r ≠ some (.inr t.1) := by
  classical
  obtain ⟨⟨s, j⟩, ht⟩ := t
  obtain ⟨τ, i⟩ := r
  unfold blkF
  split_ifs with hp
  · intro h
    have h' : stepOf Ψ p q (τ, i) = ⟨s, j⟩ := by simpa using h
    unfold stepOf at h'
    obtain ⟨hp1, hp2⟩ := hp
    split_ifs at h' with hi
    · cases h'
      exact hp1 ht
    · cases h'
      have := i.2
      apply hp2
      simp only [Sum.elim_inr] at ht hi ⊢
      omega
  · simp
theorem exists_blkF_of_not_full (K₀ : Type) (t : StepIx Ψ p q) (ht : (t.2 : ℕ) + 1 ≠ rk Ψ p q t.1) :
    ∃ r, blkF Ψ p q K₀ r = some (.inr t) := by
  classical
  obtain ⟨s, j⟩ := t
  have hj := j.2
  rcases s with τ | τ
  · simp only [Sum.elim_inl] at ht hj
    refine ⟨(τ, ⟨j, by omega⟩), ?_⟩
    have hP : IsProperStep (p + q) p (⟨j, by omega⟩ : Fin (p + q)) := ⟨ht, by simp only; omega⟩
    unfold blkF
    rw [if_pos hP]
    unfold stepOf
    simp only [dif_pos hj]
  · simp only [Sum.elim_inr] at ht hj
    refine ⟨(τ, ⟨p + j, by omega⟩), ?_⟩
    have hP : IsProperStep (p + q) p (⟨p + j, by omega⟩ : Fin (p + q)) :=
      ⟨by simp only; omega, by simp only; omega⟩
    unfold blkF
    rw [if_pos hP]
    unfold stepOf
    have hn : ¬ (p + (j : ℕ) < p) := by omega
    simp only [dif_neg hn]
    congr 2
    exact congrArg (fun z => (⟨.inr τ, z⟩ : StepIx Ψ p q)) (Fin.ext (by simp))
variable (Ψ p q) in

def baseFun (K₀ : Type) : K₀ ⊕ FullStep Ψ p q → NonPluckerBlocks (blkF Ψ p q K₀)
  | .inl k => ⟨.inl k, fun r => by
      classical
      unfold blkF
      split_ifs <;> simp⟩
  | .inr t => ⟨.inr t.1, fun r => blkF_ne_full K₀ t r⟩
theorem baseFun_bijective (K₀ : Type) : Function.Bijective (baseFun Ψ p q K₀) := by
  constructor
  · rintro (k | t) (k' | t') h
    · simpa [baseFun] using h
    · simp [baseFun] at h
    · simp [baseFun] at h
    · have : t.1 = t'.1 := by simpa [baseFun] using h
      exact congrArg _ (Subtype.ext this)
  · rintro ⟨k | t, hk⟩
    · exact ⟨.inl k, rfl⟩
    · by_cases ht : (t.2 : ℕ) + 1 = rk Ψ p q t.1
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩
      · obtain ⟨r, hr⟩ := exists_blkF_of_not_full K₀ t ht
        exact absurd hr (hk r)
variable (Ψ p q) in

def baseEquiv (K₀ : Type) : K₀ ⊕ FullStep Ψ p q ≃ NonPluckerBlocks (blkF Ψ p q K₀) :=
  Equiv.ofBijective _ (baseFun_bijective K₀)
variable {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
abbrev fullIx (n : Ψ ⊕ Ψ → ℕ) (t : FullStep Ψ p q) : Type := Fin ((t.1.2 : ℕ) + 1) → Fin (n t.1.1)
def fullMinor (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) : (Σ t : FullStep Ψ p q, fullIx n t) → Ω :=
  fun r => ((A r.1.1.1).submatrix r.2 (Fin.castLE r.1.1.2.2)).det
variable {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
def baseIxEquiv (n : Ψ ⊕ Ψ → ℕ) : ∀ a : K₀ ⊕ FullStep Ψ p q, Sum.elim J₀ (fullIx n) a ≃
    baseIdx (idx (p := p) (q := q) J₀ n) (blkF Ψ p q K₀) (baseEquiv Ψ p q K₀ a)
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _
end Blocks
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph


