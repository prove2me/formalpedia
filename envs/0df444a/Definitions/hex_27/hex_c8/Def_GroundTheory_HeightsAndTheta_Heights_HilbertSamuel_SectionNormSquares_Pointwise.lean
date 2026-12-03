-- Prove2me | Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T01:25:05.431431+00:00
-- url     : https://prove2.me/theorems/27c83f78-cd39-5443-8f96-c8474f835703
-- title:
--   Pointwise
-- statement:
--   Definitions and structural lemmas for Pointwise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
abbrev ev (F : MRing ι) (x : (Σ k, ι k) → ℂ) : ℂ := eval x (map (Int.castRingHom ℂ) F)
def nrm (k : K) (x : (Σ k, ι k) → ℂ) : ℝ := ∑ i, ‖x ⟨k, i⟩‖ ^ 2
def Nd (d : K → ℕ) (x : (Σ k, ι k) → ℂ) : ℝ := ∏ k, nrm k x ^ d k
variable (ι) in

def blockNZ : Set ((Σ k, ι k) → ℂ) := {x | ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0}
variable {N : ℕ}
def Qf (d : (∀ k, ι k) → K → ℕ) (G : (∀ k, ι k) → Fin N → MRing ι) (x : (Σ k, ι k) → ℂ) : ℝ :=
  ∑ c, ∑ j, ‖ev (G c j) x‖ ^ 2 / Nd (d c) x
def Rf (d : (∀ k, ι k) → K → ℕ) (x : (Σ k, ι k) → ℂ) : ℝ :=
  ∑ c, ‖ev (chartMon c (d c)) x‖ ^ 2 / Nd (d c) x
def Ef (A : HermLine ι) (m : ℕ) (F : Finset (MRing ι × (K → ℕ))) (x : (Σ k, ι k) → ℂ) : ℝ :=
  A.h x ^ (2 * m) * ∑ p ∈ F, ‖ev p.1 x‖ ^ 2 / Nd p.2 x
def Sf (d : (∀ k, ι k) → K → ℕ) (G : (∀ k, ι k) → Fin N → MRing ι) (A : HermLine ι) (m : ℕ)
    (F : Finset (MRing ι × (K → ℕ))) (x : (Σ k, ι k) → ℂ) : ℝ :=
  (Qf d G x + Ef A m F x) / (Rf d x * A.h x ^ (2 * m))
section Data
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
end Data
section Scaling
def wt (c : K → ℂ) (n : K → ℤ) : ℝ := ∏ k, ‖c k‖ ^ n k
end Scaling
section Conj
end Conj
section Value
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
end Value
end SectionNormSqExtension
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


