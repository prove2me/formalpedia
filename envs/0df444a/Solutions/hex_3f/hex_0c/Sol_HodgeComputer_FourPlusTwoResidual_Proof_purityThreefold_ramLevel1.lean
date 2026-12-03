-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:54:51.19816+00:00
-- url     : https://prove2.me/submissions/87776749-0c95-47ff-a847-c499ef3cd377

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
import Theorems.hex_37.hex_db.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel0b

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamLevel1Proof

variable {K : Type u} [Field K] [CharZero K]

private lemma specSupportVanishes_ramified_level0 {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {b₀ : Poly2 K} (hb₀ : b₀.map π₁ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel0b.{u}).specSupportVanishes_ramified_level0 ha₀_mon ha₀_irr π₁ hπ₁_surj
    hker₁ D hb₀ fs

omit [CharZero K] in
private lemma ramified_level1_irred_map_zero {K₁ : Type u} [Field K₁]
    {h : Poly3 K} {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker₁ : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K)
    (hh0 : ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
      (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) h = 0) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  have hh1 : Ψ₁ h = 0 := by
    apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] F₁)
    rw [Polynomial.map_zero]; exact hh0
  have hh'1 : Ψ₁ h.derivative = 0 := by
    change h.derivative.map Φ₁ = 0
    rw [← Polynomial.derivative_map]; change (Ψ₁ h).derivative = 0; rw [hh1, Polynomial.derivative_zero]
  obtain ⟨W, hW⟩ := (dvd_CC_iff_map_eq_zero_of_ker π₁ hker₁ h.derivative).mpr hh'1
  refine SpecSupportVanishes.of_one_mem ?_
  have hh'_R : D.φ h.derivative = D.φ (Polynomial.C (Polynomial.C a)) * D.φ W := by
    have h0 := congrArg D.φ hW; simpa only [map_mul] using h0
  have hin : D.φ h.derivative ∈ Ideal.span (Set.range
      (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) := by
    rw [hh'_R]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  exact Ideal.eq_top_of_isUnit_mem _ hin D.h_deriv_unit ▸ Submodule.mem_top

private lemma ramified_level1_irred_closed_stratum {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) {B : Poly2 K} (hB_ne : B.map π₁ ≠ 0) :
    SpecSupportVanishes K R
      (finSnoc (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) (D.φ (Polynomial.C B))) 4 := by
  have hzl0 : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.φ (Polynomial.C B)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 3), (finSnoc (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) (D.φ (Polynomial.C B))) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · rw [finSnoc, Fin.snoc_last]; exact h 1
      · rw [finSnoc, Fin.snoc_castSucc]
        refine Fin.cases (h 0) (fun k'' => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k'') k'
    · intro h k
      refine Fin.cases ?_ (fun k₁ => Fin.cases ?_ (fun k₂ => Fin.cases ?_ (fun i => ?_) k₂) k₁) k
      · have h0 := h (0 : Fin (m + 2)).castSucc; rwa [finSnoc, Fin.snoc_castSucc] at h0
      · have hl := h (Fin.last (m + 2)); rwa [finSnoc, Fin.snoc_last] at hl
      · have h1 := h (1 : Fin (m + 2)).castSucc; rwa [finSnoc, Fin.snoc_castSucc] at h1
      · have hi := h i.succ.succ.castSucc; rwa [finSnoc, Fin.snoc_castSucc] at hi
  exact SpecSupportVanishes.of_zeroLocus_eq hzl0
    (specSupportVanishes_ramified_level0 ha_mon ha_irr π₁ hπ₁_surj hker₁ D hB_ne fs)

omit [CharZero K] in
private lemma ramified_level1_irred_D1_empty {h : Poly3 K} {a : Poly1 K}
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) (B : Poly2 K) (D₁ Q₁ : Poly3 K)
    (B₂ B₄ : Poly2 K) (W₂ W₄ : Poly3 K) (U₂ : Fin (m + 1) → Poly3 K) (U₄ : Fin 1 → Poly3 K) (N : ℕ)
    (hB₂_u : IsUnit ((D.localization_away (D.φ (Polynomial.C B))).φ (Polynomial.C B₂)))
    (hB₄_u : IsUnit ((D.localization_away (D.φ (Polynomial.C B))).φ (Polynomial.C B₄)))
    (hB₂_eq : Polynomial.C B₂ = W₂ * Polynomial.C (Polynomial.C a) + ∑ i : Fin (m + 1), U₂ i * finCons Q₁ fs i)
    (hB₄_eq : Polynomial.C B₄ * (D₁ * Q₁) ^ N = W₄ * Polynomial.C (Polynomial.C a) + U₄ 0 * h) :
    let D' := D.localization_away (D.φ (Polynomial.C B))
    SpecSupportVanishes K (Localization.Away (D'.φ D₁))
      (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
        finCons (D.φ (Polynomial.C (Polynomial.C a)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  let D' := D.localization_away (D.φ (Polynomial.C B))
  let D'' := D'.localization_away (D'.φ D₁)
  have hD₁_u : IsUnit (D''.φ D₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ D₁)
  have hB₂_u'' : IsUnit (D''.φ (Polynomial.C B₂)) := hB₂_u.map (awayMap (D'.φ D₁))
  have hB₄_u'' : IsUnit (D''.φ (Polynomial.C B₄)) := hB₄_u.map (awayMap (D'.φ D₁))
  have hB₄_D'' : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N =
      D''.φ W₄ * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (U₄ 0) * D''.φ h := by
    have h0 := congrArg D''.φ hB₄_eq
    simpa only [map_add, map_mul, map_pow] using h0
  have hB₂_D'' : D''.φ (Polynomial.C B₂) =
      D''.φ W₂ * D''.φ (Polynomial.C (Polynomial.C a)) +
      (D''.φ (U₂ 0) * D''.φ Q₁ + ∑ i : Fin m, D''.φ (U₂ i.succ) * D''.φ (fs i)) := by
    have h0 := congrArg D''.φ hB₂_eq
    rw [Fin.sum_univ_succ] at h0
    simpa only [map_add, map_mul, map_sum, finCons, Fin.cons_zero, Fin.cons_succ] using h0
  have hzl_empty : ∀ p : PrimeSpectrum (Localization.Away (D'.φ D₁)),
      (∀ k : Fin 1, (![(1 : Localization.Away (D'.φ D₁))] k) ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (awayMap (D'.φ D₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
        finCons (D.φ (Polynomial.C (Polynomial.C a)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h1 _; exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 0) isUnit_one ▸ Submodule.mem_top
    · intro hall _
      have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (hall 1)
      have hmul : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
        rw [hB₄_D'']
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
          (p.asIdeal.mul_mem_left _ hh_in)
      have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
        (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₄_u'')
      have hQ₁_in : D''.φ Q₁ ∈ p.asIdeal :=
        (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hD₁_u)
      have hB₂_in : D''.φ (Polynomial.C B₂) ∈ p.asIdeal := by
        rw [hB₂_D'']
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hall 0))
          (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hQ₁_in)
            (p.asIdeal.sum_mem fun i _ => p.asIdeal.mul_mem_left _ (hall i.succ.succ)))
      exact Ideal.eq_top_of_isUnit_mem p.asIdeal hB₂_in hB₂_u'' ▸ Submodule.mem_top
  exact SpecSupportVanishes.of_zeroLocus_eq hzl_empty
    (SpecSupportVanishes.of_one_mem (Ideal.subset_span ⟨0, rfl⟩))

private lemma ramified_level1_irred_Q1 {K₁ : Type u} [Field K₁]
    {h : Poly3 K} {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hker₁ : RingHom.ker π₁ = Ideal.span {a})
    (hh0 : ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
      (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) h ≠ 0)
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) (B : Poly2 K) (D₁ Q₁ : Poly3 K)
    (B₄ : Poly2 K) (W₄ : Poly3 K) (U₄ : Fin 1 → Poly3 K) (N : ℕ)
    (B₃f : Fin m → Poly2 K) (W₃f V₃f : Fin m → Poly3 K)
    (hB₄_u : IsUnit ((D.localization_away (D.φ (Polynomial.C B))).φ (Polynomial.C B₄)))
    (hB₃f_u : ∀ i : Fin m, IsUnit ((D.localization_away (D.φ (Polynomial.C B))).φ (Polynomial.C (B₃f i))))
    (hB₄_eq : Polynomial.C B₄ * (D₁ * Q₁) ^ N = W₄ * Polynomial.C (Polynomial.C a) + U₄ 0 * h)
    (hB₃f_eq : ∀ i : Fin m, Polynomial.C (B₃f i) * fs i = W₃f i * Polynomial.C (Polynomial.C a) + V₃f i * D₁) :
    let D' := D.localization_away (D.φ (Polynomial.C B))
    SpecSupportVanishes K (Localization.Away (D'.φ Q₁))
      (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
        finCons (D.φ (Polynomial.C (Polynomial.C a)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  let D' := D.localization_away (D.φ (Polynomial.C B))
  let D'' := D'.localization_away (D'.φ Q₁)
  have hQ₁_u : IsUnit (D''.φ Q₁) := IsLocalization.Away.algebraMap_isUnit (D'.φ Q₁)
  have hB₄_u'' : IsUnit (D''.φ (Polynomial.C B₄)) := hB₄_u.map (awayMap (D'.φ Q₁))
  have hB₃f_u'' : ∀ i : Fin m, IsUnit (D''.φ (Polynomial.C (B₃f i))) :=
    fun i => (hB₃f_u i).map (awayMap (D'.φ Q₁))
  have hB₄_D'' : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N =
      D''.φ W₄ * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (U₄ 0) * D''.φ h := by
    have h0 := congrArg D''.φ hB₄_eq
    simpa only [map_add, map_mul, map_pow] using h0
  have hB₃f_D'' : ∀ i : Fin m, D''.φ (Polynomial.C (B₃f i)) * D''.φ (fs i) =
      D''.φ (W₃f i) * D''.φ (Polynomial.C (Polynomial.C a)) + D''.φ (V₃f i) * D''.φ D₁ := fun i => by
    have h0 := congrArg D''.φ (hB₃f_eq i)
    simpa only [map_add, map_mul] using h0
  have hzl : ∀ p : PrimeSpectrum (Localization.Away (D'.φ Q₁)),
      (∀ k : Fin 2, ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (awayMap (D'.φ Q₁) ∘ awayMap (D.φ (Polynomial.C B)) ∘
        finCons (D.φ (Polynomial.C (Polynomial.C a)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h2 k
      refine Fin.cases (h2 0) (fun k₁ => Fin.cases (h2 1) (fun i => ?_) k₁) k
      have hh_in : D''.φ h ∈ p.asIdeal := D''.h_mem_of_u_mem (h2 1)
      have hmul : D''.φ (Polynomial.C B₄) * (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal := by
        rw [hB₄_D'']
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
          (p.asIdeal.mul_mem_left _ hh_in)
      have hpow : (D''.φ D₁ * D''.φ Q₁) ^ N ∈ p.asIdeal :=
        (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hB₄_u'')
      have hD₁_in : D''.φ D₁ ∈ p.asIdeal :=
        (p.isPrime.mem_or_mem (p.isPrime.mem_of_pow_mem N hpow)).resolve_right fun hu =>
          p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hQ₁_u)
      have hfs_mul : D''.φ (Polynomial.C (B₃f i)) * D''.φ (fs i) ∈ p.asIdeal := by
        rw [hB₃f_D'' i]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
          (p.asIdeal.mul_mem_left _ hD₁_in)
      exact (p.isPrime.mem_or_mem hfs_mul).resolve_left fun hu =>
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu (hB₃f_u'' i))
    · intro hall k; fin_cases k
      · exact hall 0
      · exact hall 1
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  have hcov_a' : (1 : Localization.Away (D'.φ Q₁)) ∈
      Ideal.span (Set.range ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) ⊔
      Ideal.span (Set.range ![D''.φ (Polynomial.C (Polynomial.C a.derivative))]) := by
    obtain ⟨u, v, huv⟩ := irreducible_isCoprime_derivative ha_irr
    have h1 : D''.φ (Polynomial.C (Polynomial.C u)) * D''.φ (Polynomial.C (Polynomial.C a)) +
        D''.φ (Polynomial.C (Polynomial.C v)) * D''.φ (Polynomial.C (Polynomial.C a.derivative)) = 1 := by
      have h0 := congrArg (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
    rw [← h1]
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
  refine SpecSupportVanishes.of_cover ![D''.φ (Polynomial.C (Polynomial.C a.derivative))]
    hcov_a' fun l => ?_
  fin_cases l
  change SpecSupportVanishes K (Localization.Away (D''.φ (Polynomial.C (Polynomial.C a.derivative))))
    (awayMap (D''.φ (Polynomial.C (Polynomial.C a.derivative))) ∘
      ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) 4
  let D''' := D''.localization_away (D''.φ (Polynomial.C (Polynomial.C a.derivative)))
  have ha'_u : IsUnit (D'''.φ (Polynomial.C (Polynomial.C a.derivative))) :=
    IsLocalization.Away.algebraMap_isUnit (D''.φ (Polynomial.C (Polynomial.C a.derivative)))
  have hh_ne : h ≠ 0 := fun h0 => hh0 (by rw [h0, map_zero])
  have ha_prime : Prime (Polynomial.C (Polynomial.C a) : Poly3 K) :=
    prime_C_of_irreducible (prime_C_of_irreducible ha_irr).irreducible
  have ha_ndvd : ¬(Polynomial.C (Polynomial.C a) ∣ h) := fun hd =>
    hh0 (by
      have h1 : (Polynomial.mapRingHom (Polynomial.mapRingHom π₁)) h = 0 :=
        (dvd_CC_iff_map_eq_zero_of_ker π₁ hker₁ h).mp hd
      change ((Polynomial.mapRingHom (Polynomial.mapRingHom π₁)) h).map (algebraMap K₁[X] (FractionRing K₁[X])) = 0
      rw [h1, Polynomial.map_zero])
  have hfun : (awayMap (D''.φ (Polynomial.C (Polynomial.C a.derivative))) ∘
      ![D''.φ (Polynomial.C (Polynomial.C a)), D''.ψ CyclicAffine3.uGen]) =
      ![D'''.φ (Polynomial.C (Polynomial.C a)), D'''.ψ CyclicAffine3.uGen] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]
  exact D'''.vanish_y0_u ha_mon.ne_zero hh_ne
    (isRelPrime_of_prime_not_dvd ha_prime ha_ndvd) ha'_u

private lemma ramified_level1_irred {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a : Poly1 K} (ha_mon : a.Monic) (ha_irr : Irreducible a)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let F₁ := FractionRing K₁[X]
  let ι₁ : K₁[X] →+* F₁ := algebraMap K₁[X] F₁
  let Ψ₁F : Poly3 K →+* F₁[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  have : CharZero F₁ := charZero_of_ringHom (ι₁.comp Polynomial.C)
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  by_cases hh0 : Ψ₁F h = 0
  · exact ramified_level1_irred_map_zero π₁ hker₁ D fs hh0
  · let J : Ideal F₁[X] := Ideal.span (Set.range fun i => Ψ₁F (fs i))
    obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
    obtain ⟨d₁, q₁, N, hd₁_mon, hq₁_mon, hcop_dq, hcop_qg, hd₁_g, _, hh_dvd⟩ :=
      sqfree_gcd_split hh0 g0
    obtain ⟨bd, pd, hbd_ne, _, _, hpd_map⟩ := exists_clear_denom_poly_monic hd₁_mon
    obtain ⟨bq, pq, hbq_ne, _, _, hpq_map⟩ := exists_clear_denom_poly_monic hq₁_mon
    obtain ⟨D₁, hD₁⟩ := hΨ₁_surj pd
    obtain ⟨Q₁, hQ₁⟩ := hΨ₁_surj pq
    have hbdF : ι₁ bd ≠ 0 := fun h0 =>
      hbd_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
    have hbqF : ι₁ bq ≠ 0 := fun h0 =>
      hbq_ne (IsFractionRing.injective K₁[X] F₁ (by rw [← map_zero ι₁] at h0; exact h0))
    have hΨ_D₁ : Ψ₁F D₁ = Polynomial.C (ι₁ bd) * d₁ := by
      change (Ψ₁ D₁).map ι₁ = _; rw [hD₁, hpd_map]
    have hΨ_Q₁ : Ψ₁F Q₁ = Polynomial.C (ι₁ bq) * q₁ := by
      change (Ψ₁ Q₁).map ι₁ = _; rw [hQ₁, hpq_map]
    have h1_dq : Ψ₁F 1 ∈ Ideal.span (Set.range fun i : Fin 2 => Ψ₁F (![D₁, Q₁] i)) := by
      obtain ⟨u, v, huv⟩ := hcop_dq
      rw [map_one]
      have h1 : (1 : F₁[X]) =
          (Polynomial.C (ι₁ bd)⁻¹ * u) * Ψ₁F (![D₁, Q₁] 0) +
          (Polynomial.C (ι₁ bq)⁻¹ * v) * Ψ₁F (![D₁, Q₁] 1) := by
        change (1 : F₁[X]) =
          (Polynomial.C (ι₁ bd)⁻¹ * u) * Ψ₁F D₁ + (Polynomial.C (ι₁ bq)⁻¹ * v) * Ψ₁F Q₁
        rw [hΨ_D₁, hΨ_Q₁]
        have t1 : Polynomial.C (ι₁ bd)⁻¹ * u * (Polynomial.C (ι₁ bd) * d₁) = u * d₁ := by
          calc _ = Polynomial.C ((ι₁ bd)⁻¹ * ι₁ bd) * (u * d₁) := by rw [map_mul]; ring
            _ = u * d₁ := by rw [inv_mul_cancel₀ hbdF, map_one, one_mul]
        have t2 : Polynomial.C (ι₁ bq)⁻¹ * v * (Polynomial.C (ι₁ bq) * q₁) = v * q₁ := by
          calc _ = Polynomial.C ((ι₁ bq)⁻¹ * ι₁ bq) * (v * q₁) := by rw [map_mul]; ring
            _ = v * q₁ := by rw [inv_mul_cancel₀ hbqF, map_one, one_mul]
        rw [t1, t2, huv]
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    obtain ⟨B₁, W₁, U₁, hB₁_ne, hB₁_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ ![D₁, Q₁] 1 h1_dq
    rw [mul_one, Fin.sum_univ_two] at hB₁_eq
    have h1_qg : Ψ₁F 1 ∈ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
      obtain ⟨u, v, huv⟩ := hcop_qg
      rw [map_one, ← huv]
      have hQ_mem : u * q₁ ∈ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
        have h1 : u * q₁ = (Polynomial.C (ι₁ bq)⁻¹ * u) * Ψ₁F (finCons Q₁ fs 0) := by
          change u * q₁ = (Polynomial.C (ι₁ bq)⁻¹ * u) * Ψ₁F Q₁
          rw [hΨ_Q₁]
          calc u * q₁ = Polynomial.C ((ι₁ bq)⁻¹ * ι₁ bq) * (u * q₁) := by
                rw [inv_mul_cancel₀ hbqF, map_one, one_mul]
            _ = _ := by rw [map_mul]; ring
        rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      have hgJ : g0 ∈ J := by rw [hg0]; exact Ideal.subset_span rfl
      have hJle : J ≤ Ideal.span (Set.range fun k : Fin (m + 1) => Ψ₁F (finCons Q₁ fs k)) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i.succ, rfl⟩
      exact Ideal.add_mem _ hQ_mem (Ideal.mul_mem_left _ _ (hJle hgJ))
    obtain ⟨B₂, W₂, U₂, hB₂_ne, hB₂_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (finCons Q₁ fs) 1 h1_qg
    rw [mul_one] at hB₂_eq
    have hfs_D₁ : ∀ i : Fin m, ∃ (Bi : Poly2 K) (Wi Vi : Poly3 K), Bi.map π₁ ≠ 0 ∧
        Polynomial.C Bi * fs i = Wi * Polynomial.C (Polynomial.C a) + Vi * D₁ := fun i => by
      have hiJ : Ψ₁F (fs i) ∈ Ideal.span {g0} := by
        change _ ∈ F₁[X] ∙ g0; rw [← hg0]; exact Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.mem_span_singleton] at hiJ
      obtain ⟨w, hw⟩ := hd₁_g.trans hiJ
      have hmem : Ψ₁F (fs i) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F D₁) := by
        have h1 : Ψ₁F (fs i) = (Polynomial.C (ι₁ bd)⁻¹ * w) * Ψ₁F D₁ := by
          rw [hw, hΨ_D₁]
          calc d₁ * w = Polynomial.C ((ι₁ bd)⁻¹ * ι₁ bd) * (d₁ * w) := by
                rw [inv_mul_cancel₀ hbdF, map_one, one_mul]
            _ = _ := by rw [map_mul]; ring
        rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      obtain ⟨Bi, Wi, Ui, hBi_ne, hBi_eq⟩ :=
        exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (fun _ : Fin 1 => D₁) (fs i) hmem
      refine ⟨Bi, Wi, Ui 0, hBi_ne, ?_⟩; simpa [Fin.sum_univ_one] using hBi_eq
    choose B₃f W₃f V₃f hB₃f_ne hB₃f_eq using hfs_D₁
    let B₃ : Poly2 K := ∏ i : Fin m, B₃f i
    have hB₃_ne : B₃.map π₁ ≠ 0 := by
      rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hB₃f_ne i
    have hDQ_mem : Ψ₁F ((D₁ * Q₁) ^ N) ∈ Ideal.span (Set.range fun _ : Fin 1 => Ψ₁F h) := by
      rw [map_pow, map_mul, hΨ_D₁, hΨ_Q₁]
      obtain ⟨w, hw⟩ := hh_dvd
      have h1 : (Polynomial.C (ι₁ bd) * d₁ * (Polynomial.C (ι₁ bq) * q₁)) ^ N =
          ((Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * w) * Ψ₁F h := by
        calc _ = (Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * (d₁ * q₁) ^ N := by ring
          _ = (Polynomial.C (ι₁ bd) * Polynomial.C (ι₁ bq)) ^ N * (Ψ₁F h * w) := by rw [hw]
          _ = _ := by ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨B₄, W₄, U₄, hB₄_ne, hB₄_eq⟩ :=
      exists_clear_denom_poly3_level1 π₁ hπ₁_surj hker₁ (fun _ : Fin 1 => h) ((D₁ * Q₁) ^ N) hDQ_mem
    rw [Fin.sum_univ_one] at hB₄_eq
    let B : Poly2 K := B₁ * B₂ * B₃ * B₄
    have hB_ne : B.map π₁ ≠ 0 := by
      simp only [B, Polynomial.map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB₁_ne hB₂_ne) hB₃_ne) hB₄_ne
    refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C B)) ?_ ?_
    · exact ramified_level1_irred_closed_stratum ha_mon ha_irr π₁ hπ₁_surj hker₁ D fs hB_ne
    · let D' := D.localization_away (D.φ (Polynomial.C B))
      have hB_unit : IsUnit (D'.φ (Polynomial.C B)) :=
        IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C B))
      have hB_prod : IsUnit (D'.φ (Polynomial.C B₁) * D'.φ (Polynomial.C B₂) *
          D'.φ (Polynomial.C B₃) * D'.φ (Polynomial.C B₄)) := by
        have hmul : D'.φ (Polynomial.C B) = D'.φ (Polynomial.C B₁) * D'.φ (Polynomial.C B₂) *
            D'.φ (Polynomial.C B₃) * D'.φ (Polynomial.C B₄) := by
          dsimp only [B]
          simp only [map_mul]
        rwa [hmul] at hB_unit
      have hB₁₂₃_u := isUnit_of_mul_isUnit_left hB_prod
      have hB₁₂_u := isUnit_of_mul_isUnit_left hB₁₂₃_u
      have hB₁_u := isUnit_of_mul_isUnit_left hB₁₂_u
      have hB₂_u := isUnit_of_mul_isUnit_right hB₁₂_u
      have hB₃_u := isUnit_of_mul_isUnit_right hB₁₂₃_u
      have hB₄_u := isUnit_of_mul_isUnit_right hB_prod
      have hB₃f_u : ∀ i : Fin m, IsUnit (D'.φ (Polynomial.C (B₃f i))) := fun i => by
        have hfac : D'.φ (Polynomial.C B₃) =
            D'.φ (Polynomial.C (B₃f i)) * D'.φ (Polynomial.C (∏ j ∈ Finset.univ.erase i, B₃f j)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C)
            (Finset.mul_prod_erase Finset.univ B₃f (Finset.mem_univ i)).symm
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        rw [hfac] at hB₃_u
        exact isUnit_of_mul_isUnit_left hB₃_u
      have hB₁_D' : D'.φ (Polynomial.C B₁) =
          D'.φ W₁ * D'.φ (Polynomial.C (Polynomial.C a)) +
            (D'.φ (U₁ 0) * D'.φ D₁ + D'.φ (U₁ 1) * D'.φ Q₁) := by
        have h0 := congrArg D'.φ hB₁_eq
        simpa only [map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
      have hcov : (1 : Localization.Away (D.φ (Polynomial.C B))) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C B)) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a))) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
        have hB₁_in : D'.φ (Polynomial.C B₁) ∈
            Ideal.span (Set.range (awayMap (D.φ (Polynomial.C B)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a))) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
            Ideal.span (Set.range ![D'.φ D₁, D'.φ Q₁]) := by
          rw [hB₁_D']
          exact Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.add_mem _
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
              (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))))
        exact Ideal.eq_top_of_isUnit_mem _ hB₁_in hB₁_u ▸ Submodule.mem_top
      refine SpecSupportVanishes.of_cover ![D'.φ D₁, D'.φ Q₁] hcov fun j => ?_
      fin_cases j
      · exact ramified_level1_irred_D1_empty D fs B D₁ Q₁ B₂ B₄ W₂ W₄ U₂ U₄ N hB₂_u hB₄_u hB₂_eq hB₄_eq
      · exact ramified_level1_irred_Q1 ha_mon ha_irr π₁ hker₁ hh0 D fs B D₁ Q₁ B₄ W₄ U₄ N B₃f W₃f V₃f
          hB₄_u hB₃f_u hB₄_eq hB₃f_eq

/-- **Ramified Level 1:** `V(C (C a₀), u, fs…)` vanishes below degree 4 for any nonzero `a₀ : Poly1 K`. -/
theorem specSupportVanishes_ramified_level1 {h : Poly3 K}
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 := by
  classical
  obtain ⟨a, N, ha_mon, ha_cop, ha_dvd, ha₀_dvd, hdeg⟩ := exists_sqfreePart a₀ ha₀
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 2), (finCons (D.φ (Polynomial.C (Polynomial.C a)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.cases ?_ (fun k' => h k'.succ) k
      obtain ⟨w, hw⟩ := ha_dvd
      have heq : D.φ (Polynomial.C (Polynomial.C a₀)) =
          D.φ (Polynomial.C (Polynomial.C a)) * D.φ (Polynomial.C (Polynomial.C w)) := by
        have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_mul, map_mul] using h0
      change D.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal
      rw [heq]; exact p.asIdeal.mul_mem_right _ (h 0)
    · intro h k
      refine Fin.cases ?_ (fun k' => h k'.succ) k
      obtain ⟨w, hw⟩ := ha₀_dvd
      have heq : (D.φ (Polynomial.C (Polynomial.C a))) ^ N =
          D.φ (Polynomial.C (Polynomial.C a₀)) * D.φ (Polynomial.C (Polynomial.C w)) := by
        have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hw
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.C_pow, Polynomial.C_mul, map_pow, map_mul] using h0
      have hpow : (D.φ (Polynomial.C (Polynomial.C a))) ^ N ∈ p.asIdeal := by
        rw [heq]; exact p.asIdeal.mul_mem_right _ (h 0)
      exact p.isPrime.mem_of_pow_mem N hpow
  refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
  clear ha₀ ha_dvd ha₀_dvd hdeg hzl a₀ N
  induction hd : a.natDegree using Nat.strong_induction_on generalizing R a with
  | h d ih =>
    rcases monic_separable_split ha_mon ha_cop with hdeg0 | ha_irr |
      ⟨a₁, a₂, ha₁_mon, ha₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_mon hdeg0
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : D.φ (Polynomial.C (Polynomial.C a)) = 1 := by rw [ha1, map_one, map_one, map_one]
      rw [← h0]; exact Ideal.subset_span ⟨0, rfl⟩
    · have : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha_irr
      let fK₁ : Field (Poly1 K ⧸ Ideal.span {a}) := Ideal.Quotient.field (Ideal.span {a})
      have hcK₁ : @CharZero (Poly1 K ⧸ Ideal.span {a}) fK₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (Poly1 K ⧸ Ideal.span {a}) _ _ fK₁
          ((Ideal.Quotient.mk (Ideal.span {a})).comp Polynomial.C)
      exact @ramified_level1_irred K _ _ (Poly1 K ⧸ Ideal.span {a}) fK₁ hcK₁ h a ha_mon ha_irr
        (Ideal.Quotient.mk (Ideal.span {a})) Ideal.Quotient.mk_surjective Ideal.mk_ker R _ _ D m fs
    · have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a)))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![D.φ (Polynomial.C (Polynomial.C a₁)),
            D.φ (Polynomial.C (Polynomial.C a₂))]) := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        have h1 : D.φ (Polynomial.C (Polynomial.C u)) * D.φ (Polynomial.C (Polynomial.C a₁)) +
            D.φ (Polynomial.C (Polynomial.C v)) * D.φ (Polynomial.C (Polynomial.C a₂)) = 1 := by
          have h0 := congrArg (D.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) huv
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul, map_one] using h0
        rw [← h1]
        exact Ideal.mem_sup_right (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover
        ![D.φ (Polynomial.C (Polynomial.C a₁)), D.φ (Polynomial.C (Polynomial.C a₂))] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₁))))
          (awayMap (D.φ (Polynomial.C (Polynomial.C a₁))) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C a₁)))
        have hu1 : IsUnit (D'.φ (Polynomial.C (Polynomial.C a₁))) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C a₁)))
        have hprod_D' : D'.φ (Polynomial.C (Polynomial.C a)) =
            D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hprod
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₁)))),
            (∀ k : Fin (m + 2), (finCons (D'.φ (Polynomial.C (Polynomial.C a₂)))
              (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D.φ (Polynomial.C (Polynomial.C a₁))) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            change D'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod_D']; exact p.asIdeal.mul_mem_left _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            have hm : D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by rw [← hprod_D']; exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih a₂.natDegree (hd ▸ hlt₂) D' a₂ ha₂_mon hcop₂ rfl)
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₂))))
          (awayMap (D.φ (Polynomial.C (Polynomial.C a₂))) ∘
            finCons (D.φ (Polynomial.C (Polynomial.C a)))
              (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4
        let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C a₂)))
        have hu2 : IsUnit (D'.φ (Polynomial.C (Polynomial.C a₂))) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C a₂)))
        have hprod_D' : D'.φ (Polynomial.C (Polynomial.C a)) =
            D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) := by
          have h0 := congrArg (D'.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) hprod
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C a₂)))),
            (∀ k : Fin (m + 2), (finCons (D'.φ (Polynomial.C (Polynomial.C a₁)))
              (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (awayMap (D.φ (Polynomial.C (Polynomial.C a₂))) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a)))
                (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            change D'.φ (Polynomial.C (Polynomial.C a)) ∈ p.asIdeal
            rw [hprod_D']; exact p.asIdeal.mul_mem_right _ (h 0)
          · intro h k
            refine Fin.cases ?_ (fun k' => Fin.cases (h 1) (fun i => h i.succ.succ) k') k
            have hm : D'.φ (Polynomial.C (Polynomial.C a₁)) * D'.φ (Polynomial.C (Polynomial.C a₂)) ∈
                p.asIdeal := by rw [← hprod_D']; exact h 0
            exact (p.isPrime.mem_or_mem hm).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih a₁.natDegree (hd ▸ hlt₁) D' a₁ ha₁_mon hcop₁ rfl)

end RamLevel1Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamLevel1Bundle.{u} where
  specSupportVanishes_ramified_level1 := FptCech.specSupportVanishes_ramified_level1
