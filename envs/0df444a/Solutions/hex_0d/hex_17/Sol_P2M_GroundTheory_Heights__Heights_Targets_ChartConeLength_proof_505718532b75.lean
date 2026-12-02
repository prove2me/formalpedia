-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_proof_505718532b75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:27:24.341146+00:00
-- url     : https://prove2.me/submissions/d6286683-5ab5-4fcd-98a0-15b5a29b6fbf

import Mathlib
import Definitions.hex_fa.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeLength
import Definitions.hex_31.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StConeRingLaurent
import Definitions.hex_f1.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDehomIdeal
import Definitions.hex_f3.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLocalMultComap
import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_26.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeLength
import Theorems.hex_1b.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_map_algebraMap_eq_map_ratioMap_246f24c1c071
import Theorems.hex_ff.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_comap_ratioMap_map_d7bbba7e8df1
import Theorems.hex_5c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_isRadical_map_dehom_2fb7df6c98f1
import Theorems.hex_d8.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_isMultiHomogIdeal_sup_span_9601cb234c05
import Theorems.hex_ab.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FundCycleBaseChange_proof_63fe28d8b32b
import Theorems.hex_f8.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PrimeComplexRadical_proof_585253e2adbe
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_da.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Targets_LocalMultComap_proof_04be5379acb4
import Theorems.hex_b7.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Targets_chartSection_eq_chartSubst_f181932709c0
import Theorems.hex_d2.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Targets_evalOne_comp_algebraMap_86cab739d7f1
import Theorems.hex_eb.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Targets_evalOne_comp_ratioMap_fd9f5e3b1f68
import Theorems.hex_7c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Targets_segreDehom_chartSubst_45c6b3f69e75
import Theorems.hex_74.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_Targets_segreDehom_surjective_b59a58e33f95
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsMultiHomogIdeal divSuppArith)
open GroundTheory.Heights₂.Heights (localMult localMult_map_of_flat segreChartIdeal segreChartComponents
  mem_segreChartComponents)
open ChartConeLength
namespace GroundTheory.Heights₂.Heights.Targets
namespace ChartConeLength
theorem _root_.solution (hT : ConeRingLaurent.Statement) (hN : ChartDehomIdeal.Statement) :
    ChartConeLength.Statement := by
  intro K _ _ ι _ P n m σ i A s hP hs W hW hWh W' hW' W'' hW'' hle
  classical
  have hρ : Function.Surjective (segreDehom σ i) := segreDehom_surjective σ i
  obtain ⟨hTf, hTp⟩ := hT K ι i
  have hWa := (divSuppArith K ι P (n + 1) A s W hP hs hW).1 hWh
  have hPm : IsMultiHomogIdeal P := hP.2.1.2.1
  have hWm : IsMultiHomogIdeal W := hWa.2.1.2.1
  obtain ⟨a, -, hsa, -⟩ := hs
  have hJm : IsMultiHomogIdeal (P ⊔ Ideal.span {s}) := isMultiHomogIdeal_sup_span hPm hsa
  have hPrad : ((P.map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)).IsRadical :=
    isRadical_map_dehom i (HilbertSamuel.PrimeComplexRadical.proof _ P hP.2.1.1) (map_algebraMap_eq_map_ratioMap i hPm)
  have hIP := hN K ι P m σ i hPm
  rw [hPrad.radical] at hIP
  have hIW := hN K ι W m σ i hWm

  have hker : ∀ J : Ideal (DehomRing i), RingHom.ker (segreDehom σ i) ≤ J.comap (segreDehom σ i) := fun J =>
    Ideal.comap_mono bot_le
  have hLHS : segreChartIdeal P σ i ⊔ Ideal.span {chartSection σ i s} =
      (((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)).comap (segreDehom σ i) := by
    have hJy : ((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i) =
        (segreChartIdeal P σ i ⊔ Ideal.span {chartSection σ i s}).map (segreDehom σ i) := by
      rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_sup, hIP, Ideal.map_comap_of_surjective _ hρ, Ideal.map_span,
        Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, Set.image_singleton,
        chartSection_eq_chartSubst, segreDehom_chartSubst]
    rw [hJy, Ideal.comap_map_of_surjective _ hρ, eq_comm, sup_eq_left]
    exact le_sup_of_le_left (hIP ▸ hker _)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = W'.map (segreDehom σ i) := ⟨_, rfl⟩
  have hW'min : W' ∈ (segreChartIdeal W σ i).minimalPrimes := mem_segreChartComponents.1 hW'
  have : W'.IsPrime := hW'min.1.1
  have hkerW' : RingHom.ker (segreDehom σ i) ≤ W' := le_trans (hIW ▸ hker _) hW'min.1.2
  have hW'Q : W' = Q.comap (segreDehom σ i) := by
    rw [hQ, Ideal.comap_map_of_surjective _ hρ, eq_comm, sup_eq_left]
    exact hkerW'
  have hQp : Q.IsPrime := hQ ▸ Ideal.map_isPrime_of_surjective hρ hkerW'
  have hQmin : Q ∈ ((W.map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)).minimalPrimes := by
    have hWyQ : (W.map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i) ≤ Q := by
      rw [hQ]
      intro g hg
      obtain ⟨f, rfl⟩ := hρ g
      apply Ideal.mem_map_of_mem
      apply hW'min.1.2
      rw [hIW]
      exact Ideal.le_radical hg
    refine ⟨⟨hQp, hWyQ⟩, fun q hq hqQ => ?_⟩
    have : q.IsPrime := hq.1
    have hc : W' ≤ q.comap (segreDehom σ i) := hW'min.2
      ⟨Ideal.comap_isPrime _ _, by rw [hIW]; exact Ideal.comap_mono ((Ideal.IsPrime.radical_le_iff hq.1).2 hq.2)⟩
      (by rw [hW'Q]; exact Ideal.comap_mono hqQ)
    rw [hQ]
    exact (Ideal.map_mono hc).trans Ideal.map_comap_le
  have hL : localMult (segreChartIdeal P σ i ⊔ Ideal.span {chartSection σ i s}) W' =
      localMult (((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)) Q := by
    rw [hLHS, hW'Q]
    exact LocalMultComap.proof _ _ (segreDehom σ i : MvPolynomial (Fin m) ℂ →+* DehomRing i) _ Q hρ hQp

  have : W''.IsPrime := hW''.1.1
  have hu : coneUnit i ∉ W'' := by
    intro hu
    have h1 : segreDehom σ i (chartSubst σ i (coneUnit i)) ∈ Q := by
      rw [hQ]
      exact Ideal.mem_map_of_mem _ (hle (Ideal.mem_map_of_mem (chartSubst σ i : MvPolynomial (Σ k, ι k) ℂ →+*
        MvPolynomial (Fin m) ℂ) hu))
    rw [segreDehom_chartSubst, dehom_coneUnit] at h1
    exact hQp.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hdisj : Disjoint (Submonoid.powers (coneUnit i) : Set (MvPolynomial (Σ k, ι k) ℂ)) W'' :=
    (Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)).2 hu
  have h𝔓p : (W''.map (algebraMap _ (ConeRing i))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (coneUnit i)) (ConeRing i) W'' ‹_› hdisj
  have h𝔓u : (W''.map (algebraMap _ (ConeRing i))).under _ = W'' :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (coneUnit i)) (ConeRing i) ‹_› hdisj
  have h𝔓min : W''.map (algebraMap _ (ConeRing i)) ∈
      (((W.map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)).map (ratioMap i)).minimalPrimes := by
    rw [← map_algebraMap_eq_map_ratioMap i hWm,
      IsLocalization.minimalPrimes_map (Submonoid.powers (coneUnit i)) (ConeRing i), Set.mem_preimage, h𝔓u]
    exact hW''
  have : ((W''.map (algebraMap _ (ConeRing i))).comap (ratioMap i)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨q₀, hq₀min, hq₀le⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.1 h𝔓min.1.2)
  have hq₀p : q₀.IsPrime := hq₀min.1.1
  have hq₀e : W''.map (algebraMap _ (ConeRing i)) = q₀.map (ratioMap i) :=
    le_antisymm (h𝔓min.2 ⟨hTp q₀ hq₀p, Ideal.map_mono hq₀min.1.2⟩ (Ideal.map_le_iff_le_comap.2 hq₀le))
      (Ideal.map_le_iff_le_comap.2 hq₀le)
  have hq₀ : q₀ = W''.map (dehom i) := by
    have h := congrArg (Ideal.map (evalOne i)) hq₀e
    rw [Ideal.map_map, Ideal.map_map, evalOne_comp_ratioMap, Ideal.map_id, evalOne_comp_algebraMap] at h
    exact h.symm
  have hq₀Q : q₀ = Q := by
    have hle' : q₀ ≤ Q := by
      rw [hq₀, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, ← segreDehom_chartSubst σ i f, hQ]
      exact Ideal.mem_map_of_mem _ (hle (Ideal.mem_map_of_mem (chartSubst σ i : MvPolynomial (Σ k, ι k) ℂ →+*
        MvPolynomial (Fin m) ℂ) hf))
    exact le_antisymm hle' (hQmin.2 ⟨hq₀p, hq₀min.1.2⟩ hle')

  have hflat1 : localMult (((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map
      (algebraMap _ (ConeRing i))) (W''.map (algebraMap _ (ConeRing i))) =
      localMult ((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))) W'' := by
    have : (W''.map (algebraMap _ (ConeRing i))).LiesOver W'' := ⟨h𝔓u.symm⟩
    have : Module.Flat (MvPolynomial (Σ k, ι k) ℂ) (ConeRing i) :=
      IsLocalization.flat _ (Submonoid.powers (coneUnit i))
    exact localMult_map_of_flat _ W'' _ (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  have hflat2 : localMult ((((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map
      (dehom i)).map (ratioMap i)) (Q.map (ratioMap i)) =
      localMult (((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)) Q := by
    let := (ratioMap i).toAlgebra
    have : Module.Flat (DehomRing i) (ConeRing i) := hTf
    have := hTp Q hQp
    have : (Q.map (algebraMap (DehomRing i) (ConeRing i))).LiesOver Q := ⟨(comap_ratioMap_map i Q).symm⟩
    exact localMult_map_of_flat _ Q (Q.map (algebraMap (DehomRing i) (ConeRing i)))
      (IsLocalization.AtPrime.map_eq_maximalIdeal _ _)
  rw [hL, ← hflat2, ← hq₀Q, ← hq₀e, ← map_algebraMap_eq_map_ratioMap i hJm, hflat1]
end ChartConeLength
end GroundTheory.Heights₂.Heights.Targets
