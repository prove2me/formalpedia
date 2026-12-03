-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.vertical_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:34:05.640069+00:00
-- url     : https://prove2.me/submissions/175b2f43-82a4-46a5-93e3-14d0b1ec92cf

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_sub_mem_pointIdeal
import Theorems.hex_d0.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_not_mem_pointIdeal
import Theorems.hex_ae.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_mem_formIdeal
import Theorems.hex_ba.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_formIdeal_isPrime
import Theorems.hex_26.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_not_mem_formIdeal_of_uniformiser
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
open GroundTheory.Heights₂.Heights.NumbersDVR (pointConeMap blockWeight IsRelevant IsVerticalDivisor)
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type)
    [Field Ω] (y : (Σ k, J k) → Ω) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
    (ϖ : O) (f g : MvPolynomial (Σ k, J k) O) (bf bg : K → ℕ)
    (hbf : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f bf) (hbg : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g bg)
    (hf : aeval y f ≠ 0) (hg : aeval y g ≠ 0)
    (H : ∀ c : (k : K) → J k, segreVec y c ≠ 0 → ∀ P : Ideal (chartRing O (segreVec y) c), P.IsPrime →
      (∀ s : chartRing O (segreVec y) c, (s : Ω) = algebraMap O Ω ϖ → s ∉ P) →
      ∃ s t : chartRing O (segreVec y) c, s ∉ P ∧ t ∉ P ∧
        (s : Ω) * (aeval y f * ∏ k, y ⟨k, c k⟩ ^ bg k) = (t : Ω) * (aeval y g * ∏ k, y ⟨k, c k⟩ ^ bf k)) :
    GroundTheory.Heights₂.Heights.NumbersDVR.IsVerticalDivisor (pointIdeal O y) ϖ (fun k => (bf k : ℤ) - bg k) f g := by
  refine IsVerticalDivisor.of_unit_off_special ⟨bf, bg, hbf, hbg, rfl⟩ (not_mem_pointIdeal y hbf hf)
    (not_mem_pointIdeal y hbg hg) ?_
  intro W hW hPW hrel hϖW
  choose c hcW using hrel
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    apply hcW k
    apply hPW
    rw [pointIdeal, RingHom.mem_ker]
    simp [GroundTheory.Heights₂.Heights.NumbersDVR.pointConeMap, h0]
  have hc : segreVec y c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hyc k
  have hxW : ∀ b : K → ℕ, (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) ∉ W := by
    intro b hmem
    obtain ⟨k, -, hk⟩ := (hW.prod_mem_iff).1 hmem
    exact hcW k (hW.mem_of_pow_mem _ hk)
  obtain ⟨s, t, hs, ht, heq⟩ := H c hc (formIdeal y c hc W) (formIdeal_isPrime y hc hW hPW hxW)
    (not_mem_formIdeal_of_uniformiser y hc hW hPW hxW hϖW)
  obtain ⟨b1, hs', hhs, hvs⟩ := exists_form y c hc s.2
  obtain ⟨b2, ht', hht, hvt⟩ := exists_form y c hc t.2
  have hsW : hs' ∉ W := fun h => hs ((mem_formIdeal y).2 ⟨b1, hs', hhs, hvs, h⟩)
  have htW : ht' ∉ W := fun h => ht ((mem_formIdeal y).2 ⟨b2, ht', hht, hvt, h⟩)
  have hu : hs' * (∏ k, X ⟨k, c k⟩ ^ (bg + b2) k) ∉ W := fun h => (hW.mem_or_mem h).elim hsW (hxW (bg + b2))
  have hv : ht' * (∏ k, X ⟨k, c k⟩ ^ (bf + b1) k) ∉ W := fun h => (hW.mem_or_mem h).elim htW (hxW (bf + b1))
  refine ⟨_, _, hu, hv, ?_⟩
  have hdeg : b2 + (bf + b1) + bg = b1 + (bg + b2) + bf := by
    funext k
    simp only [Pi.add_apply]
    omega
  have e1 := mh_mul (mh_mul hhs (isMultiHomog_coord (O := O) c (bg + b2))) hbf
  have e2 := mh_mul' hdeg.symm (mh_mul hht (isMultiHomog_coord (O := O) c (bf + b1))) hbg
  refine sub_mem_pointIdeal y e1 e2 ?_
  rw [map_mul, map_mul, map_mul, map_mul, aeval_coord, aeval_coord, hvs, hvt, Y_add, Y_add]
  linear_combination (∏ k, y ⟨k, c k⟩ ^ b1 k) * (∏ k, y ⟨k, c k⟩ ^ b2 k) * heq
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
