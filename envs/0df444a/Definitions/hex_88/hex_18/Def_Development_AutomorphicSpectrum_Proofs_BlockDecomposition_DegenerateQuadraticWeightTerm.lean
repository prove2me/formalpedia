-- Prove2me | Definitions.hex_88.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateQuadraticWeightTerm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateQuadraticWeightTerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:36.87238+00:00
-- url     : https://prove2.me/theorems/881891eb-9bef-5d5a-8d83-b891dd00ed0e
-- title:
--   Degenerate Quadratic Weight Term
-- statement:
--   Definitions and structural lemmas for Degenerate Quadratic Weight Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegenerateQuadraticWeightTerm.lean

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Filter Topology
namespace GlobalTheory.CompanionTheory.RowPolarization
def HD (f : M22 → ℂ) (h e : M22) (d : ℂ) : Prop :=
  ∃ L : M22 →L[ℝ] ℂ, HasFDerivAt f L h ∧ L e = d
variable {f g : M22 → ℂ} {h e : M22} {d d' : ℂ}
def Dl (x : M22) : ℂ := (x 0 0 : ℂ) * (x 1 1 : ℂ) - (x 0 1 : ℂ) * (x 1 0 : ℂ)
def Ac (x : M22) : ℂ := (x 0 0 : ℂ) + (x 1 0 : ℂ) * Complex.I
def Bc (x : M22) : ℂ := (x 0 1 : ℂ) + (x 1 1 : ℂ) * Complex.I
def Gc (x : M22) : ℂ := (Ac x)⁻¹
def Tc : ℂ := 2 * Real.pi * Complex.I
def Fk (p : ℕ) (x : M22) : ℂ :=
  Dl x ^ (p + 1) * Gc x ^ (2 * p + 2 + 1) * Complex.exp (Tc * (Bc x * Gc x))
def Xc (p : ℕ) (x : M22) : ℂ :=
  (-(2 * (p : ℂ) + 3)) * Gc x * (x 0 0 : ℂ) + Tc * (Gc x * (x 0 1 : ℂ) - Bc x * (Gc x * Gc x) * (x 0 0 : ℂ))
def Yc (p : ℕ) (x : M22) : ℂ :=
  (-(2 * (p : ℂ) + 3)) * Gc x * (x 1 0 : ℂ) + Tc * (Gc x * (x 1 1 : ℂ) - Bc x * (Gc x * Gc x) * (x 1 0 : ℂ))
end GlobalTheory.CompanionTheory.RowPolarization


