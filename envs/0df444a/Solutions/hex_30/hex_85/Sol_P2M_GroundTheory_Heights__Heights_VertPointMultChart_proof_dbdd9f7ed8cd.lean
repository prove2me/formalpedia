-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VertPointMultChart_proof_dbdd9f7ed8cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:15:34.576739+00:00
-- url     : https://prove2.me/submissions/663d4858-9c33-4302-933b-3fc1fd7762ed

import Mathlib
import Definitions.hex_0d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointNagata
import Definitions.hex_4f.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointResidue
import Definitions.hex_ce.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointMultChart
import Theorems.hex_87.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointMultiplicityChart_length_localizedModule_quotient_377175effe8c
import Theorems.hex_33.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointMultiplicityChart_length_quotient_of_surjective_03e6ae1fdf04
import Theorems.hex_35.hex_32.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointMultiplicityChart_aeval_C_mul_X_e703e1c7feb0
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_61.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_aeval_div_1ef3501bc392


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open VerticalPointMultiplicityChart
namespace GroundTheory.Heights₂.Heights
namespace VertPointMultChart
theorem _root_.solution (hCh : VertPointChart.Statement) (hN : VertPointNagata.Statement) :
    VertPointMultChart.Statement := by
  intro T _ K' _ _ y s hP hs hsP W hW t ht a b hb hab
  obtain ⟨hmax, hrat, -⟩ := hCh T K' y s hP hs hsP W hW t ht
  have hWp : W.IsPrime := hW.1.1.1
  have hmp : (curvePtIdeal y W).IsPrime := hmax.isPrime
  choose a' b' hb' hab' using hrat
  obtain ⟨Φ, hsurj, hker, hΦ⟩ := hN T K' y s hP hs hsP W hW t ht a' b' hb' hab'
  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hW.1.1.2
  have hyt : y ⟨(), t⟩ ≠ 0 := by
    intro h0
    apply ht
    apply hPW
    change _ ∈ RingHom.ker _
    rw [RingHom.mem_ker, mConeMap, aeval_X, h0, map_zero, zero_mul]

  have hunit : ∀ x : (curvePtIdeal y W).primeCompl, IsUnit ((curveRing y).subtype x) := fun x =>
    isUnit_iff_ne_zero.mpr fun h => x.2 (by
      rw [show (x : curveRing y) = 0 from Subtype.ext h]; exact zero_mem _)
  let ι : Localization.AtPrime (curvePtIdeal y W) →+* K' := IsLocalization.lift hunit
  have hinj : Function.Injective ι := by
    rw [IsLocalization.lift_injective_iff]
    intro x z
    rw [(IsLocalization.injective (M := (curvePtIdeal y W).primeCompl) (Localization.AtPrime (curvePtIdeal y W))
      (le_nonZeroDivisors_of_noZeroDivisors fun h => h (zero_mem _))).eq_iff]
    exact Subtype.val_injective.eq_iff.symm
  have hbc : b ∈ (curvePtIdeal y W).primeCompl := hb
  have hbc' : ∀ u, b' u ∈ (curvePtIdeal y W).primeCompl := hb'
  let r : (Σ _ : Unit, T) → Localization.AtPrime (curvePtIdeal y W) := fun p =>
    IsLocalization.mk' _ (a' p.2) (⟨b' p.2, hbc' p.2⟩ : (curvePtIdeal y W).primeCompl)
  have hιr : ∀ p, ι (r p) = y p / y ⟨(), t⟩ := by
    rintro ⟨⟨⟩, u⟩
    exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr (hab' u).symm
  have hιa : ∀ f : MRing (fun _ : Unit => T), ι (aeval r f) = aeval (fun p => ι (r p)) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have hsr : aeval r s = IsLocalization.mk' _ a (⟨b, hbc⟩ : (curvePtIdeal y W).primeCompl) := by
    apply hinj
    rw [hιa, funext hιr, VerticalPointResidue.aeval_div y t s 1 hs]
    symm
    refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
    change (a : K') = (b : K') * (aeval y s * (y ⟨(), t⟩ ^ 1)⁻¹)
    rw [pow_one, ← mul_assoc, hab, mul_assoc, mul_inv_cancel₀ hyt, mul_one]

  have hX : (Polynomial.X : Polynomial (Localization.AtPrime (curvePtIdeal y W))) ∈
      ((IsLocalRing.maximalIdeal (Localization.AtPrime (curvePtIdeal y W))).map
        (Polynomial.C : _ →+* Polynomial _)).primeCompl := by
    intro h
    have h1 := Ideal.mem_map_C_iff.mp h 1
    rw [Polynomial.coeff_X_one] at h1
    exact (IsLocalRing.maximalIdeal _).ne_top_iff_one.mp (IsLocalRing.maximalIdeal.isMaximal _).ne_top h1
  have hbu : IsUnit (IsLocalization.mk' (Localization.AtPrime (curvePtIdeal y W)) (1 : curveRing y)
      (⟨b, hbc⟩ : (curvePtIdeal y W).primeCompl)) := by
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ b, (IsLocalization.mk'_spec _ _ _).trans (map_one _)⟩
  have hΦs : Φ (algebraMap _ _ s) =
      algebraMap (Localization.AtPrime (curvePtIdeal y W)) (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
        (algebraMap (curveRing y) _ a) *
      (algebraMap (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
        (Polynomial.C (IsLocalization.mk' (Localization.AtPrime (curvePtIdeal y W)) (1 : curveRing y)
          (⟨b, hbc⟩ : (curvePtIdeal y W).primeCompl))) *
        algebraMap (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing (Localization.AtPrime (curvePtIdeal y W))) Polynomial.X) := by
    have hΦ' : Φ (algebraMap _ _ s) = algebraMap (Polynomial (Localization.AtPrime (curvePtIdeal y W)))
        (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
        (aeval (fun p => Polynomial.C (r p) * Polynomial.X) s) := hΦ s
    rw [hΦ', aeval_def, RingHom.ext_int (algebraMap ℤ (Polynomial (Localization.AtPrime (curvePtIdeal y W))))
      (Int.castRingHom (Polynomial (Localization.AtPrime (curvePtIdeal y W)))), aeval_C_mul_X r s 1 hs,
      ← RingHom.ext_int (algebraMap ℤ (Localization.AtPrime (curvePtIdeal y W)))
        (Int.castRingHom (Localization.AtPrime (curvePtIdeal y W))), ← aeval_def, hsr, IsLocalization.mk'_eq_mul_mk'_one, pow_one, map_mul, map_mul,
      map_mul, IsScalarTower.algebraMap_apply (Localization.AtPrime (curvePtIdeal y W))
        (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing _), Polynomial.algebraMap_eq,
      mul_assoc]
  have hv : IsUnit (algebraMap (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
        (Polynomial.C (IsLocalization.mk' (Localization.AtPrime (curvePtIdeal y W)) (1 : curveRing y)
          (⟨b, hbc⟩ : (curvePtIdeal y W).primeCompl))) *
        algebraMap (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing (Localization.AtPrime (curvePtIdeal y W))) Polynomial.X) :=
    ((hbu.map Polynomial.C).map _).mul (IsLocalization.map_units _ ⟨_, hX⟩)

  have hJ : ((mCoordIdeal y ⊔ Ideal.span {s}).map (algebraMap _ (Localization.AtPrime W))).map Φ =
      (Ideal.span {algebraMap (curveRing y) (Localization.AtPrime (curvePtIdeal y W)) a}).map
        (algebraMap _ (nagataRing (Localization.AtPrime (curvePtIdeal y W)))) := by
    rw [Ideal.map_sup, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).mpr hker.ge, bot_sup_eq,
      Ideal.map_span, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Set.image_singleton, hΦs, Ideal.span_singleton_mul_right_unit hv]

  have hmap : (IsLocalRing.maximalIdeal (Localization.AtPrime (curvePtIdeal y W))).map
      (algebraMap _ (nagataRing (Localization.AtPrime (curvePtIdeal y W)))) =
      IsLocalRing.maximalIdeal (nagataRing (Localization.AtPrime (curvePtIdeal y W))) := by
    rw [IsScalarTower.algebraMap_eq (Localization.AtPrime (curvePtIdeal y W))
      (Polynomial (Localization.AtPrime (curvePtIdeal y W))) (nagataRing _), ← Ideal.map_map,
      Polynomial.algebraMap_eq, IsLocalization.AtPrime.map_eq_maximalIdeal]
  have : IsLocalHom (algebraMap (Localization.AtPrime (curvePtIdeal y W))
      (nagataRing (Localization.AtPrime (curvePtIdeal y W)))) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hx'
    have h1 : x ∈ IsLocalRing.maximalIdeal _ := hx'
    have h2 := Ideal.mem_map_of_mem (algebraMap _ (nagataRing (Localization.AtPrime (curvePtIdeal y W)))) h1
    rw [hmap] at h2
    exact h2 hx
  have hfib : Module.length (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
      (nagataRing (Localization.AtPrime (curvePtIdeal y W)) ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime (curvePtIdeal y W))).map
          (algebraMap _ (nagataRing (Localization.AtPrime (curvePtIdeal y W))))) = 1 := by
    rw [hmap]
    have : IsSimpleModule (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
        (nagataRing (Localization.AtPrime (curvePtIdeal y W)) ⧸
          IsLocalRing.maximalIdeal (nagataRing (Localization.AtPrime (curvePtIdeal y W)))) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one _ _

  rw [multAt, dif_pos hWp, locLen, dif_pos hmp]
  congr 1
  rw [length_localizedModule_quotient, length_localizedModule_quotient,
    length_quotient_of_surjective Φ hsurj _ (hker.le.trans (Ideal.map_mono le_sup_left)), hJ,
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (nagataRing (Localization.AtPrime (curvePtIdeal y W)))
      (Ideal.span {algebraMap (curveRing y) (Localization.AtPrime (curvePtIdeal y W)) a})).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, hfib, mul_one, Ideal.map_span, Set.image_singleton]
end VertPointMultChart
end GroundTheory.Heights₂.Heights
