-- Prove2me | Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:44:25.066202+00:00
-- url     : https://prove2.me/theorems/bf49a802-8dad-4d19-9975-b4aa5fc46385
-- title:
--   Exists Finsupp
-- statement:
--   Definitions and structural lemmas for Exists Finsupp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsupp.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
namespace GlobalTheory.SiegTwo
def jets (M : ℕ) (A : ℤ) (v : ℂ) (s : ℤ) : AddSubgroup (ℂ × ℂ) :=
  AddSubgroup.closure {x | ∃ k : ℤ, (M : ℤ) ∣ s - A * k ∧ x = (v ^ k, k * v ^ k)}
def dm (x y : ℂ × ℂ) : ℂ × ℂ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
variable {M : ℕ} {A : ℤ} {v : ℂ}
abbrev Hol (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F (Metric.ball 0 1)
def dc (U L : ℂ → ℂ) (n : ℕ) : ℂ × ℂ := (tc U n, tc (fun z => U z * L z) n)
structure IsU (M : ℕ) (A : ℤ) (v : ℂ) (U L : ℂ → ℂ) : Prop where
  dU : Hol U
  dL : Hol L
  ne : ∀ z, ‖z‖ < 1 → U z ≠ 0
  U0 : U 0 = 1
  L0 : L 0 = 0
  mem : ∀ n : ℕ, dc U L n ∈ jets M A v n
def lam (M : ℕ) (w : ℂ) (e : ℕ) (z : ℂ) : ℂ := ∑' m : ℕ, w * z ^ (e + m * M) / (1 - w * z ^ (e + m * M))
def Form (M : ℕ) (A : ℤ) (v : ℂ) (f l : ℂ → ℂ) : Prop :=
  ∃ (k i : ℤ) (σ : ℂ) (U L : ℂ → ℂ), (σ = 1 ∨ σ = -1) ∧ (M : ℤ) ∣ k - A * i ∧ IsU M A v U L ∧
    ∀ z, z ≠ 0 → ‖z‖ < 1 → f z = σ * z ^ k * v ^ i * U z ∧ l z = i + L z
def Th (q t : ℂ) : ℂ := (1 - t) * gP q t * gP q t⁻¹
end GlobalTheory.SiegTwo


