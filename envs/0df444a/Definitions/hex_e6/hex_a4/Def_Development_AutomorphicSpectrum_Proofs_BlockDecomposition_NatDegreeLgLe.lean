-- Prove2me | Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:42:59.376778+00:00
-- url     : https://prove2.me/theorems/e6a42a3e-e813-5069-bff0-6541067fcdb2
-- title:
--   Nat Degree Lg Le
-- statement:
--   Definitions and structural lemmas for Nat Degree Lg Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatDegreeLgLe.lean

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
section Ring
variable {S : Type*} [CommRing S] [Algebra ℚ S]
def dv (k : ℕ) (x : S) : S := ((k.factorial : ℚ)⁻¹) • x ^ k
def DP (T : Subring S) (x : S) : Prop := ∀ k, dv k x ∈ T
def large₂ (N : ℕ) (u : S) : S :=
  ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : S) * dv (k + 1) u
def FF (N : ℕ) (x y : S) : S := large₂ N (x + y + x * y) - large₂ N x - large₂ N y
end Ring
section Poly
variable {S : Type*} [CommRing S] [Algebra ℚ S]
def TX (T : Subring S) : Subring S[X] where
  carrier := {p | ∀ n, p.coeff n ∈ T}
  mul_mem' hp hq n := by
    rw [coeff_mul]
    exact T.sum_mem fun c _ => T.mul_mem (hp _) (hq _)
  one_mem' n := by
    rw [coeff_one]
    split_ifs
    exacts [T.one_mem, T.zero_mem]
  add_mem' hp hq n := by
    rw [coeff_add]
    exact T.add_mem (hp n) (hq n)
  zero_mem' n := by
    rw [coeff_zero]
    exact T.zero_mem
  neg_mem' hp n := by
    rw [coeff_neg]
    exact T.neg_mem (hp n)
end Poly
end GlobalTheory.CompanionTheory.LogAlgPf


