-- Prove2me | Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:01:31.596786+00:00
-- url     : https://prove2.me/theorems/eec31fe7-a00f-4795-85a3-28d7ac8f51b8
-- title:
--   Is Block Diag Map Gen Block
-- statement:
--   Definitions and structural lemmas for Is Block Diag Map Gen Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsBlockDiagMapGenBlock.lean

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
section Homog
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
def IsFormQuot {Φ : Type} [Field Φ] (y : (Σ k, ι k) → Φ) (s : Φ) : Prop :=
  ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval y h ≠ 0 ∧ aeval y g = s * aeval y h
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
end Homog
section Minors
variable {N : ℕ}
def genBlock (Ω : Type) [Field Ω] (N j : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) Ω) :=
  fun a b => if ((a : ℕ) < N - j ↔ (b : ℕ) < N - j) then X (a, b) else 0
end Minors
section Model
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ}
end Model
end GlobalTheory.CompanionTheory.Ar.PB


