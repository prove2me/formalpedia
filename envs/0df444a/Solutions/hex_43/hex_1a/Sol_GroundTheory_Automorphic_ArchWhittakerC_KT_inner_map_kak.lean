-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.KT.inner_map_kak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:14.116438+00:00
-- url     : https://prove2.me/submissions/1cdb28ec-3e39-4fb3-915d-8b5eaa209cdf

import Mathlib
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Theorems.hex_cd.hex_b0.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_conj_psi_inv
import Theorems.hex_3b.hex_67.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_Q_map_dC_eq_zero
import Theorems.hex_7c.hex_88.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_sum_smul_sum
import Theorems.hex_13.hex_43.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_map_kC_of_mem
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit
import Theorems.hex_ef.hex_40.Thm_GroundTheory_Automorphic_UnitaryRep_inner_map_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open GroundTheory.Automorphic.ArchWhittaker (topologicalClosure_span_orbit eq_zero_of_forall_inner_map
  eq_smul_one_of_commute)
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)
namespace GroundTheory.Automorphic.ArchWhittakerC.KT
theorem _root_.solution {n : ℕ} {q : ℤ} {x y : H} (hx : x ∈ W σ n q) (hy : y ∈ W σ n q)
    (k₁ k₂ : U2) (d₁ d₂ : ℝ) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    ⟪y, σ (kC k₁ * dC d₁ d₂ h₁ h₂ * kC k₂) x⟫_ℂ =
      ∑ i ∈ range (n + 1), ((n.choose i : ℂ) ^ 2 * psi n q i (transposeU k₁) * psi n q i k₂) *
        ⟪((normSqInt n q)⁻¹ : ℂ) • Q σ n q i y,
          σ (dC d₁ d₂ h₁ h₂) (((normSqInt n q)⁻¹ : ℂ) • Q σ n q i x)⟫_ℂ := by
  rw [UnitaryRep.map_mul_apply, UnitaryRep.map_mul_apply, UnitaryRep.inner_map_right,
    ← map_inv, map_kC_of_mem σ hx, map_kC_of_mem σ hy]
  rw [show (σ (dC d₁ d₂ h₁ h₂)) = (σ (dC d₁ d₂ h₁ h₂) : H →L[ℂ] H) from rfl, inner_sum_smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single j]
  · rw [map_mul, conj_psi_inv, map_natCast]; ring
  · intro i hi hij
    rw [map_smul, inner_smul_left, inner_smul_right,
      inner_Q_map_dC_eq_zero σ n q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hij]
    ring
  · intro h; exact absurd hj h
end GroundTheory.Automorphic.ArchWhittakerC.KT
