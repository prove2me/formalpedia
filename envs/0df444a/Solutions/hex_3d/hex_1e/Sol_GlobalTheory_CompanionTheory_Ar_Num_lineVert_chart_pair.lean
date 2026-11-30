-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.lineVert_chart_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:16.496556+00:00
-- url     : https://prove2.me/submissions/f97a61d4-1ea2-4180-97d8-dc57fc38d3ca

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
import Definitions.hex_79.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeLatticePrimeScaling
import Theorems.hex_16.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVertMono_homog
import Theorems.hex_79.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVertMono_aeval
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_mem_of_homog
import Theorems.hex_0e.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_chart_form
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
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution [Fintype K] (y : (Σ k, ι k) → Ω) (m : ℕ) (b b' : K → ℤ) (s : Ω)
    (hs : s ≠ 0) (c : ∀ k, ι k) (hc : segreVec y c ≠ 0)
    (h1 : ∀ t ∈ degLat ℤ y b c, ∃ n : ℕ, ∃ t' ∈ degLat ℤ y b' c, (m : Ω) ^ n * t = s * t')
    (h2 : ∀ t' ∈ degLat ℤ y b' c, ∃ n : ℕ, ∃ t ∈ degLat ℤ y b c, (m : Ω) ^ n * (s * t') = t) :
    ∃ (U V : MRing ι ℤ) (dU dV : K → ℕ), IsMultiHomog U dU ∧ IsMultiHomog V dV ∧
      (∀ k, (dV k : ℤ) - dU k = b k - b' k) ∧ s * aeval y U = aeval y V ∧
      ∀ W : Ideal (MRing ι ℤ), W.IsPrime → pointIdeal ℤ y ≤ W → (∀ k, (X ⟨k, c k⟩ : MRing ι ℤ) ∉ W) →
        (C (m : ℤ) : MRing ι ℤ) ∉ W → U ∉ W ∧ V ∉ W := by
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.mp hc k (Finset.mem_univ k)
  have hZ : ∀ e : K → ℤ, (∏ k, y ⟨k, c k⟩ ^ e k) ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hy k)
  obtain ⟨n, t', ⟨a, ha, rfl⟩, e1⟩ := h1 (1 * ∏ k, y ⟨k, c k⟩ ^ b k) ⟨1, one_mem _, rfl⟩
  obtain ⟨n', t, ⟨a', ha', rfl⟩, e2⟩ := h2 (1 * ∏ k, y ⟨k, c k⟩ ^ b' k) ⟨1, one_mem _, rfl⟩
  obtain ⟨r, G, hG, hGa⟩ := lineVert_chart_form y c hc ha
  obtain ⟨r', G', hG', hGa'⟩ := lineVert_chart_form y c hc ha'
  rw [one_mul] at e1 e2
  set Yb := ∏ k, y ⟨k, c k⟩ ^ b k with hYb
  set Yb' := ∏ k, y ⟨k, c k⟩ ^ b' k with hYb'
  have hYb0 : Yb ≠ 0 := hZ b
  have hYb'0 : Yb' ≠ 0 := hZ b'
  set x := segreVec y c with hx
  have hxp : ∀ r : ℕ, ∏ k, y ⟨k, c k⟩ ^ r = x ^ r := fun r => by
    rw [hx, segreVec, Finset.prod_pow]

  let e : K → ℤ := fun k => b' k - b k + r'
  let dP : K → ℕ := fun k => (e k).toNat
  let dN : K → ℕ := fun k => (-e k).toNat
  have haa : a * a' = (m : Ω) ^ n * (m : Ω) ^ n' := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs hYb0) hYb'0)
    linear_combination (-((m : Ω) ^ n' * s * Yb')) * e1 - (s * a * Yb') * e2
  have hGG : aeval y G * aeval y G' = (m : Ω) ^ (n + n') * x ^ (r + r') := by
    rw [← hGa, ← hGa', pow_add, pow_add]
    linear_combination (x ^ r * x ^ r') * haa
  have key : Yb' * x ^ r' * (∏ k, y ⟨k, c k⟩ ^ dN k) = Yb * ∏ k, y ⟨k, c k⟩ ^ dP k := by
    rw [← hxp, hYb, hYb', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hy k), ← zpow_add₀ (hy k),
      ← zpow_add₀ (hy k)]
    congr 1
    simp only [dP, dN, e]
    omega
  refine ⟨C ((m : ℤ) ^ n') * lineVertMono c dP, G' * lineVertMono c dN, dP, (fun _ => r') + dN,
    ?_, IsWeightedHomogeneous.mul hG' (lineVertMono_homog c dN), ?_, ?_, ?_⟩
  · have a₀ := (isWeightedHomogeneous_C (blockWeight ι) ((m : ℤ) ^ n')).mul (lineVertMono_homog c dP)
    rw [zero_add] at a₀
    exact a₀
  · intro k
    simp only [Pi.add_apply, dP, dN, e]
    push_cast
    omega
  · apply mul_right_cancel₀ hYb0
    rw [map_mul, map_mul, lineVertMono_aeval, lineVertMono_aeval, aeval_C]
    simp only [map_pow, eq_intCast, Int.cast_natCast]
    linear_combination (-(s * (m : Ω) ^ n')) * key + (x ^ r' * ∏ k, y ⟨k, c k⟩ ^ dN k) * e2 +
      (Yb * ∏ k, y ⟨k, c k⟩ ^ dN k) * hGa'
  · intro W hW hPW hX hm
    have hmono : ∀ d : K → ℕ, lineVertMono c d ∉ W := by
      intro d hd
      obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.mp hd
      exact hX k (hW.mem_of_pow_mem _ hk)
    have hmpow : ∀ j : ℕ, (C ((m : ℤ) ^ j) : MRing ι ℤ) ∉ W := by
      intro j hj
      rw [map_pow] at hj
      exact hm (hW.mem_of_pow_mem _ hj)
    have hG'W : G' ∉ W := by
      intro hg
      have hH : G * G' - C ((m : ℤ) ^ (n + n')) * lineVertMono c (fun _ => r + r') ∈ W := by
        apply hPW
        apply lineVert_mem_of_homog y (b := fun _ => r + r')
        · have a₁ := IsWeightedHomogeneous.mul hG hG'
          have a₂ := (isWeightedHomogeneous_C (blockWeight ι) ((m : ℤ) ^ (n + n'))).mul
            (lineVertMono_homog (ι := ι) c fun _ => r + r')
          rw [zero_add] at a₂
          exact (weightedHomogeneousSubmodule ℤ (blockWeight ι) _).sub_mem a₁ a₂
        · rw [map_sub, map_mul, map_mul, lineVertMono_aeval, hxp, hGG, aeval_C]
          simp
      have h3 := W.sub_mem (W.mul_mem_left G hg) hH
      rw [sub_sub_cancel] at h3
      rcases hW.mem_or_mem h3 with h | h
      · exact hmpow _ h
      · exact hmono _ h
    constructor
    · intro h
      rcases hW.mem_or_mem h with h | h
      · exact hmpow _ h
      · exact hmono _ h
    · intro h
      rcases hW.mem_or_mem h with h | h
      · exact hG'W h
      · exact hmono _ h
end GlobalTheory.CompanionTheory.Ar.Num
