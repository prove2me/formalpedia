-- Prove2me | Definitions.hex_e3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:54:55.59141+00:00
-- url     : https://prove2.me/theorems/e335f9b4-de4f-5e97-91d4-dc43bfc4a90b
-- title:
--   Full Lattice Contains Scaled Basis
-- statement:
--   Definitions and structural lemmas for Full Lattice Contains Scaled Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticeContainsScaledBasis.lean

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
namespace GlobalTheory.LatNat
theorem natMul_integral {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : K) * c) := by
  have hc : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · have : ((y.natAbs : ℕ) : K) * c = y • c := by
      conv_rhs => rw [h]
      simp [zsmul_eq_mul]
    rw [this]; exact hint
  · have : ((y.natAbs : ℕ) : K) * c = -(y • c) := by
      conv_rhs => rw [h]
      simp [zsmul_eq_mul]
    rw [this]; exact hint.neg
def natSat {K : Type} [Field K] [NumberField K] {g : ℕ} (L : Submodule (𝓞 K) (Fin g → K)) :
    Submodule K (Fin g → K) where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ L}
  add_mem' := by
    rintro x y ⟨n₁, h₁, hx⟩ ⟨n₂, h₂, hy⟩
    refine ⟨n₁ * n₂, Nat.mul_pos h₁ h₂, ?_⟩
    have : (n₁ * n₂) • (x + y) = n₂ • (n₁ • x) + n₁ • (n₂ • y) := by
      rw [smul_add, smul_smul n₂ n₁, smul_smul n₁ n₂, mul_comm n₂ n₁]
    rw [this]
    exact L.add_mem (L.toAddSubmonoid.nsmul_mem hx n₂) (L.toAddSubmonoid.nsmul_mem hy n₁)
  zero_mem' := ⟨1, one_pos, by simp⟩
  smul_mem' := by
    rintro c x ⟨n, hn, hx⟩
    obtain ⟨m, hm, hint⟩ := natMul_integral c
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    let a : 𝓞 K := ⟨(m : K) * c, hint⟩
    have : (m * n) • (c • x) = a • (n • x) := by
      rw [← algebraMap_smul K a (n • x)]
      show (m * n) • (c • x) = ((m : K) * c) • (n • x)
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K n x, smul_smul, smul_smul]
      congr 1
      push_cast; ring
    rw [this]
    exact L.smul_mem a hx
end GlobalTheory.LatNat


