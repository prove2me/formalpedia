-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.powerSumsVanish_extTo_of_atPlacesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:42.872346+00:00
-- url     : https://prove2.me/submissions/0b0f15ec-a044-4f6e-a74c-81bea88e5cf4

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces
import Theorems.hex_af.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Num_mem_fibre_minimalPrimes_iff
import Theorems.hex_87.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Num_mem_minimalPrimes_of_unique_contraction
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Num_intCast_injective_of_isArithVar
import Theorems.hex_55.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Num_exists_algebra_of_injective
import Theorems.hex_31.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Num_isPrime_map_and_comap_map
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Num_exists_card_quotient_eq_pow
import Theorems.hex_50.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Num_intNumL_of_isFibreComp
import Theorems.hex_30.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Num_classNum_eq_zero_of_vNumL_eq
import Theorems.hex_8e.hex_6d.Thm_GlobalTheory_T_localization_model_over_place
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_T_point_ideal_comap_prime_lift
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (A : Type) [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A], Function.Injective (algebraMap A Ω) → HasConstants ℤ A y → ∀ D : ℕ, IsArithVar (mCoordIdeal y) (D + 1) → ∀ (p : Nat.Primes) (N : ℕ) (x : Fin N → K → ℤ), (AtPlacesOver A Ω p fun O _ _ _ _ => PowerSumsVanish (pointIdeal O y) D x) → PowerSumsVanish (extTo (ZP p) (mCoordIdeal y)) D x := by
  intro K _ _ ι _ Ω _ y A _ _ _ _ hinj hconst D harith p N x hpl
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hint := intCast_injective_of_isArithVar harith
  have hinjZ : Function.Injective (algebraMap ℤ Ω) := by
    have h : algebraMap ℤ Ω = Int.castRingHom Ω := RingHom.ext_int _ _
    rwa [h]
  have hconstZ : HasConstants ℤ ℤ y := fun c _ a => Subalgebra.algebraMap_mem _ a
  obtain ⟨algZ, towZ⟩ := exists_algebra_of_injective ℤ Ω hinjZ (Ideal.span {((p : ℕ) : ℤ)}) (ZP p)
  have hcastZ : algebraMap ℤ (ZP p) = Int.castRingHom (ZP p) := RingHom.ext_int _ _
  have hP0 : pointIdeal ℤ y = mCoordIdeal y := by
    have h := (GlobalTheory.T.point_ideal_comap_prime_lift K ι Ω y ℤ (fun c _ a => Subalgebra.algebraMap_mem _ a)).1
    have e : (MvPolynomial.map (Int.castRingHom ℤ) : MRing ι ℤ →+* MRing ι ℤ) = RingHom.id _ := by
      rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _]
      exact RingHom.ext fun f => MvPolynomial.map_id f
    rw [e, Ideal.comap_id] at h
    exact h
  have hZ' := (GlobalTheory.T.localization_model_over_place K ι Ω y ℤ hinjZ hconstZ D harith (Ideal.span {((p : ℕ) : ℤ)}) (ZP p)).1
  rw [hP0] at hZ'
  have hZ : extTo (ZP p) (mCoordIdeal y) = pointIdeal (ZP p) y := by
    rw [hZ', hcastZ]
    rfl
  rw [hZ]
  intro W hW k hk Q hQ
  have hWmin := hW.1
  rw [hZ'] at hWmin
  have hW0min := (mem_fibre_minimalPrimes_iff (Ideal.span {((p : ℕ) : ℤ)}) _ W).1 hWmin
  rw [hcastZ] at hW0min
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = W.comap (MvPolynomial.map (Int.castRingHom (ZP p)) : MRing ι ℤ →+* MRing ι (ZP p)) := ⟨_, rfl⟩
  rw [← hW₀] at hW0min
  have hW0p : W₀.IsPrime := hW0min.1.1
  have hW0rel : IsRelevant W₀ := by
    intro k
    obtain ⟨i, hi⟩ := hW.2 k
    refine ⟨i, fun h => hi ?_⟩
    rw [hW₀, Ideal.mem_comap, map_X] at h
    exact h
  have hle : mCoordIdeal y ≤ W₀ := le_sup_left.trans hW0min.1.2
  obtain ⟨hcomp, hex, -⟩ := GlobalTheory.T.point_ideal_comap_prime_lift K ι Ω y A hconst
  obtain ⟨Wa, ⟨hWap, hWapt, hWac⟩, hu⟩ := hex W₀ hW0p hW0rel hle
  obtain ⟨m, hm⟩ : ∃ m, m = Wa.comap (C : A →+* MRing ι A) := ⟨_, rfl⟩
  haveI hmp : m.IsPrime := hm ▸ Ideal.comap_isPrime _ _
  have hCp : (C ((p : ℕ) : ℤ) : MRing ι ℤ) ∈ W₀ :=
    (le_sup_right.trans hW0min.1.2) (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  have hmapC : ∀ n : ℤ, (MvPolynomial.map (Int.castRingHom A) (C n : MRing ι ℤ)) = C (n : A) := by
    intro n
    rw [map_C]
    rfl
  have hpm : ((p : ℕ) : A) ∈ m := by
    rw [← hWac, Ideal.mem_comap, hmapC] at hCp
    rw [hm, Ideal.mem_comap]
    simpa using hCp
  have hp0 : ((p : ℕ) : A) ≠ 0 := by
    intro h0
    have h1 : algebraMap A Ω ((p : ℕ) : A) = 0 := by rw [h0, map_zero]
    rw [map_natCast] at h1
    have h2 : Int.castRingHom Ω ((p : ℕ) : ℤ) = 0 := by simpa using h1
    have h3 : ((p : ℕ) : ℤ) = 0 := hint (by rw [h2, map_zero])
    exact p.2.ne_zero (by exact_mod_cast h3)
  have hmne : m ≠ ⊥ := fun h => hp0 ((Submodule.mem_bot _).1 (h ▸ hpm))
  haveI hmax : m.IsMaximal := Ideal.IsPrime.isMaximal hmp hmne
  obtain ⟨fd, hfd⟩ := exists_card_quotient_eq_pow (p : ℕ) m hpm
  haveI hdvr : IsDiscreteValuationRing (Localization.AtPrime m) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hmne (Localization.AtPrime m)
  obtain ⟨algO, towO⟩ := exists_algebra_of_injective A Ω hinj m (Localization.AtPrime m)
  have hO := (GlobalTheory.T.localization_model_over_place K ι Ω y A hinj hconst D harith m (Localization.AtPrime m)).1
  have hWaMin : Wa ∈ (pointIdeal A y ⊔ m.map (C : A →+* MRing ι A)).minimalPrimes := by
    refine mem_minimalPrimes_of_unique_contraction
      (MvPolynomial.map (Int.castRingHom A) : MRing ι ℤ →+* MRing ι A) hW0min hWap
      (sup_le hWapt (Ideal.map_le_iff_le_comap.2 hm.le)) hWac ?_ le_sup_left
      (fun Q hQ hPQ hc => hu Q ⟨hQ, hPQ, hc⟩)
    refine sup_le (hcomp.ge.trans (Ideal.comap_mono le_sup_left)) (Ideal.map_le_iff_le_comap.2 ?_)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_comap, hmapC]
    refine Ideal.mem_sup_right ?_
    have h := Ideal.mem_map_of_mem (C : A →+* MRing ι A) hpm
    simpa using h
  obtain ⟨hW'p, hW'c⟩ := isPrime_map_and_comap_map (O := Localization.AtPrime m) m.primeCompl hWap
    (fun s hs h => hs (show s ∈ m by rw [hm, Ideal.mem_comap]; exact h))
  obtain ⟨W', hW'⟩ : ∃ W', W' = Wa.map (MvPolynomial.map (algebraMap A (Localization.AtPrime m)) :
      MRing ι A →+* MRing ι (Localization.AtPrime m)) := ⟨_, rfl⟩
  rw [← hW'] at hW'p hW'c
  have hcomp' : (MvPolynomial.map (Int.castRingHom (Localization.AtPrime m)) :
      MRing ι ℤ →+* MRing ι (Localization.AtPrime m)) =
      (MvPolynomial.map (algebraMap A (Localization.AtPrime m))).comp
        (MvPolynomial.map (Int.castRingHom A)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp
  have hc0 : W'.comap (MvPolynomial.map (Int.castRingHom (Localization.AtPrime m))) = W₀ := by
    rw [hcomp', ← Ideal.comap_comap, hW'c, hWac]
  have hfib : IsFibreComp (pointIdeal (Localization.AtPrime m) y) W' := by
    refine ⟨?_, fun k => ?_⟩
    · rw [hO]
      refine (mem_fibre_minimalPrimes_iff m _ W').2 ?_
      rw [hW'c]
      exact hWaMin
    · obtain ⟨i, hi⟩ := hW0rel k
      refine ⟨i, fun h => hi ?_⟩
      rw [← hc0, Ideal.mem_comap, map_X]
      exact h
  have hv : PowerSumsVanish (pointIdeal (Localization.AtPrime m) y) D x :=
    hpl m hpm (Localization.AtPrime m)
  have hA := intNumL_of_isFibreComp y hconst (p : ℕ) m (Localization.AtPrime m) hpm fd hfd hfib
  have hcardZ : Nat.card (ℤ ⧸ Ideal.span {((p : ℕ) : ℤ)}) = (p : ℕ) ^ 1 := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod (p : ℕ)).toEquiv, Nat.card_zmod, pow_one]
  have hB := intNumL_of_isFibreComp y hconstZ (p : ℕ) (Ideal.span {((p : ℕ) : ℤ)}) (ZP p)
    (by simpa using Ideal.mem_span_singleton_self (((p : ℕ) : ℤ))) 1 hcardZ hW
  refine classNum_eq_zero_of_vNumL_eq (fd : ℤ) (fun l => ?_) x _ Q (hv W' hfib k hk Q hQ)
  have h1 := hB l
  have h2 := hA l
  rw [← hW₀] at h1
  rw [hc0] at h2
  rw [← h2, h1]
  simp
end GlobalTheory.CompanionTheory.Ar.Num
