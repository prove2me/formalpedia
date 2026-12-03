-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel0b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:53:57.419528+00:00
-- url     : https://prove2.me/submissions/84166d3d-eaa9-4ae5-9c4a-ed3c6bb52db5

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
import Theorems.hex_be.hex_20.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel0a

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamLevel0Proof

private lemma ramified_level0_irred {K : Type u} [Field K] [CharZero K]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂] [CharZero K₂]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {b₀ : Poly2 K} (hb₀_mon : b₀.Monic) (hb₀_irr : Irreducible (b₀.map π₁))
    (q₂ : K₁[X] →+* K₂) (hq₂_surj : Function.Surjective q₂)
    (hker_q₂ : RingHom.ker q₂ = Ideal.span {b₀.map π₁})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel0a.{u}).ramified_level0_irred ha₀_mon ha₀_irr π₁ hπ₁_surj hker₁
    hb₀_mon hb₀_irr q₂ hq₂_surj hker_q₂ D fs

variable {K : Type u} [Field K] [CharZero K]

private lemma ramified_level0_aux {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀}) (d : ℕ) :
    ∀ {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      (b : Poly2 K) (q : K₁[X]),
      b.Monic → q.Monic → IsCoprime q q.derivative → b.map π₁ = q → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
          (finCons (D.φ (Polynomial.C b))
            (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ D b q hb_mon hq_mon hq_cop hb_map hdeg m fs
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1mem : (1 - b).map π₁ = 0 := by rw [Polynomial.map_sub, Polynomial.map_one, hb_map, hq1, sub_self]
      have hcoeff : ∀ n : ℕ, ∃ c : Poly1 K, (1 - b).coeff n = a₀ * c := fun n => by
        have hn : ((1 - b).map π₁).coeff n = 0 := by rw [h1mem, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cf hcf using hcoeff
      let W : Poly2 K := ∑ n ∈ (1 - b).support, Polynomial.monomial n (cf n)
      have hdiff : 1 - b = W * Polynomial.C a₀ := by
        refine poly_ext fun n => ?_
        rw [Polynomial.coeff_mul_C]
        have hsum : W.coeff n = ∑ i ∈ (1 - b).support, (Polynomial.monomial i (cf i)).coeff n :=
          Polynomial.finsetSum_coeff _ _ _
        rw [hsum]; simp_rw [Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' (1 - b).support n]
        by_cases hn : n ∈ (1 - b).support
        · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcf n]
        · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
      have h1eq : (1 : Poly2 K) = W * Polynomial.C a₀ + b := by linear_combination hdiff
      refine SpecSupportVanishes.of_one_mem ?_
      have h1R : (1 : R) = D.φ (Polynomial.C W) * D.φ (Polynomial.C (Polynomial.C a₀)) +
          D.φ (Polynomial.C b) := by
        have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) h1eq
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
      rw [h1R]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.subset_span ⟨1, rfl⟩)
    · have hb_irr : Irreducible (b.map π₁) := hb_map.symm ▸ hq_irr
      have : (Ideal.span {b.map π₁}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hb_irr
      let fK₂ : Field (K₁[X] ⧸ Ideal.span {b.map π₁}) := Ideal.Quotient.field (Ideal.span {b.map π₁})
      have hcK₂ : @CharZero (K₁[X] ⧸ Ideal.span {b.map π₁}) fK₂.toAddMonoidWithOne :=
        @charZero_of_ringHom K₁ (K₁[X] ⧸ Ideal.span {b.map π₁}) _ _ fK₂
          ((Ideal.Quotient.mk (Ideal.span {b.map π₁})).comp Polynomial.C)
      exact @ramified_level0_irred K _ _ K₁ (K₁[X] ⧸ Ideal.span {b.map π₁}) _ fK₂ hcK₂ h a₀
        ha₀_mon ha₀_irr π₁ hπ₁_surj hker₁ b hb_mon hb_irr
        (Ideal.Quotient.mk (Ideal.span {b.map π₁})) Ideal.Quotient.mk_surjective Ideal.mk_ker
        R _ _ D m fs
    · obtain ⟨b₁, hb₁_mon, hb₁_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq₁_mon
      obtain ⟨b₂, hb₂_mon, hb₂_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq₂_mon
      have hdiff0 : (b - b₁ * b₂).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hb_map, hb₁_map, hb₂_map, hprod, sub_self]
      have hcoeff_d : ∀ n : ℕ, ∃ c : Poly1 K, (b - b₁ * b₂).coeff n = a₀ * c := fun n => by
        have hn : ((b - b₁ * b₂).map π₁).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cfd hcfd using hcoeff_d
      let Wd : Poly2 K := ∑ n ∈ (b - b₁ * b₂).support, Polynomial.monomial n (cfd n)
      have hb_rel : b = Wd * Polynomial.C a₀ + b₁ * b₂ := by
        have h1 : b - b₁ * b₂ = Wd * Polynomial.C a₀ := by
          refine poly_ext fun n => ?_
          rw [Polynomial.coeff_mul_C]
          have hsum : Wd.coeff n = ∑ i ∈ (b - b₁ * b₂).support, (Polynomial.monomial i (cfd i)).coeff n :=
            Polynomial.finsetSum_coeff _ _ _
          rw [hsum]; simp_rw [Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq' (b - b₁ * b₂).support n]
          by_cases hn : n ∈ (b - b₁ * b₂).support
          · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcfd n]
          · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
        linear_combination h1
      obtain ⟨u, v, huv⟩ := hcop₁₂
      obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ hπ₁_surj u
      obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ hπ₁_surj v
      have hc0 : (1 - (U * b₁ + V * b₂)).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_mul, hU, hV, hb₁_map, hb₂_map, huv, sub_self]
      have hcoeff_c : ∀ n : ℕ, ∃ c : Poly1 K, (1 - (U * b₁ + V * b₂)).coeff n = a₀ * c := fun n => by
        have hn : ((1 - (U * b₁ + V * b₂)).map π₁).coeff n = 0 := by rw [hc0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
        exact hn
      choose cfc hcfc using hcoeff_c
      let Wc : Poly2 K := ∑ n ∈ (1 - (U * b₁ + V * b₂)).support, Polynomial.monomial n (cfc n)
      have h1_rel : (1 : Poly2 K) = Wc * Polynomial.C a₀ + U * b₁ + V * b₂ := by
        have h1 : 1 - (U * b₁ + V * b₂) = Wc * Polynomial.C a₀ := by
          refine poly_ext fun n => ?_
          rw [Polynomial.coeff_mul_C]
          have hsum : Wc.coeff n =
              ∑ i ∈ (1 - (U * b₁ + V * b₂)).support, (Polynomial.monomial i (cfc i)).coeff n :=
            Polynomial.finsetSum_coeff _ _ _
          rw [hsum]; simp_rw [Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq' (1 - (U * b₁ + V * b₂)).support n]
          by_cases hn : n ∈ (1 - (U * b₁ + V * b₂)).support
          · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hcfc n]
          · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
        linear_combination h1
      have hcov : (1 : R) ∈
          Ideal.span (Set.range (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))))) ⊔
          Ideal.span (Set.range ![D.φ (Polynomial.C b₁), D.φ (Polynomial.C b₂)]) := by
        have h1R : (1 : R) = D.φ (Polynomial.C Wc) * D.φ (Polynomial.C (Polynomial.C a₀)) +
            D.φ (Polynomial.C U) * D.φ (Polynomial.C b₁) +
            D.φ (Polynomial.C V) * D.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) h1_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_one, Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        rw [h1R]
        exact Ideal.add_mem _
          (Ideal.add_mem _
            (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      refine SpecSupportVanishes.of_cover ![D.φ (Polynomial.C b₁), D.φ (Polynomial.C b₂)] hcov fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C b₁)))
          (awayMap (D.φ (Polynomial.C b₁)) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
        let D' := D.localization_away (D.φ (Polynomial.C b₁))
        have hu1 : IsUnit (D'.φ (Polynomial.C b₁)) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C b₁))
        have hb_D' : D'.φ (Polynomial.C b) =
            D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
            D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hb_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C b₁))),
            (∀ k : Fin (m + 3), (finCons (D'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D'.φ (Polynomial.C b₂)) (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs)))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 3), (awayMap (D.φ (Polynomial.C b₁)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            change D'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_D']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0))
              (p.asIdeal.mul_mem_left _ (h 1))
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            have hmul : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have hsub : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) =
                  D'.φ (Polynomial.C b) - D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) := by
                linear_combination -hb_D'
              rw [hsub]
              exact p.asIdeal.sub_mem (h 1) (p.asIdeal.mul_mem_left _ (h 0))
            exact (p.isPrime.mem_or_mem hmul).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih q₂.natDegree (hdeg ▸ hlt₂) D' b₂ q₂ hb₂_mon hq₂_mon hcop₂ hb₂_map rfl fs)
      · change SpecSupportVanishes K (Localization.Away (D.φ (Polynomial.C b₂)))
          (awayMap (D.φ (Polynomial.C b₂)) ∘ finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
            (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4
        let D' := D.localization_away (D.φ (Polynomial.C b₂))
        have hu2 : IsUnit (D'.φ (Polynomial.C b₂)) :=
          IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C b₂))
        have hb_D' : D'.φ (Polynomial.C b) =
            D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) +
            D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hb_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C b₂))),
            (∀ k : Fin (m + 3), (finCons (D'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (D'.φ (Polynomial.C b₁)) (finCons (D'.ψ CyclicAffine3.uGen) (D'.φ ∘ fs)))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 3), (awayMap (D.φ (Polynomial.C b₂)) ∘
              finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
          fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            change D'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_D']
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0))
              (p.asIdeal.mul_mem_right _ (h 1))
          · intro h k
            refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_
              (fun k₂ => Fin.cases (h 2) (fun i => h i.succ.succ.succ) k₂) k₁) k
            have hmul : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have hsub : D'.φ (Polynomial.C b₁) * D'.φ (Polynomial.C b₂) =
                  D'.φ (Polynomial.C b) - D'.φ (Polynomial.C Wd) * D'.φ (Polynomial.C (Polynomial.C a₀)) := by
                linear_combination -hb_D'
              rw [hsub]
              exact p.asIdeal.sub_mem (h 1) (p.asIdeal.mul_mem_left _ (h 0))
            exact (p.isPrime.mem_or_mem hmul).resolve_right fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih q₁.natDegree (hdeg ▸ hlt₁) D' b₁ q₁ hb₁_mon hq₁_mon hcop₁ hb₁_map rfl fs)

/-- **Ramified Level 0:** `V(C (C a₀), C b₀, u, fs…)` vanishes below degree 4 whenever `a₀` is
monic irreducible and `b₀.map π₁ ≠ 0` (for any opaque residue field `K₁ ≅ Poly1 K ⧸ (a₀)`). -/
lemma specSupportVanishes_ramified_level0 {K₁ : Type u} [Field K₁] [CharZero K₁]
    {h : Poly3 K} {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker₁ : RingHom.ker π₁ = Ideal.span {a₀})
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {b₀ : Poly2 K} (hb₀ : b₀.map π₁ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) 4 := by
  classical
  obtain ⟨q, N, hq_mon, hq_cop, hq_dvd, hb₀_dvd, _⟩ := exists_sqfreePart (b₀.map π₁) hb₀
  obtain ⟨b, hb_mon, hb_map⟩ := exists_monic_lift_of_surjective π₁ hπ₁_surj hq_mon
  obtain ⟨u, hu⟩ := hq_dvd
  obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ hπ₁_surj u
  have hd1 : (b₀ - b * U).map π₁ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hb_map, hU, hu, sub_self]
  have hc1 : ∀ n : ℕ, ∃ c : Poly1 K, (b₀ - b * U).coeff n = a₀ * c := fun n => by
    have hn : ((b₀ - b * U).map π₁).coeff n = 0 := by rw [hd1, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
    exact hn
  choose c1 hc1 using hc1
  let W1 : Poly2 K := ∑ n ∈ (b₀ - b * U).support, Polynomial.monomial n (c1 n)
  have hb₀_eq : b₀ = W1 * Polynomial.C a₀ + b * U := by
    have h1 : b₀ - b * U = W1 * Polynomial.C a₀ := by
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_mul_C]
      have hsum : W1.coeff n = ∑ i ∈ (b₀ - b * U).support, (Polynomial.monomial i (c1 i)).coeff n :=
        Polynomial.finsetSum_coeff _ _ _
      rw [hsum]; simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (b₀ - b * U).support n]
      by_cases hn : n ∈ (b₀ - b * U).support
      · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hc1 n]
      · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
    linear_combination h1
  obtain ⟨v, hv⟩ := hb₀_dvd
  obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ hπ₁_surj v
  have hd2 : (b ^ N - b₀ * V).map π₁ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hb_map, hV, hv, sub_self]
  have hc2 : ∀ n : ℕ, ∃ c : Poly1 K, (b ^ N - b₀ * V).coeff n = a₀ * c := fun n => by
    have hn : ((b ^ N - b₀ * V).map π₁).coeff n = 0 := by rw [hd2, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker₁, Ideal.mem_span_singleton] at hn
    exact hn
  choose c2 hc2 using hc2
  let W2 : Poly2 K := ∑ n ∈ (b ^ N - b₀ * V).support, Polynomial.monomial n (c2 n)
  have hbN_eq : b ^ N = W2 * Polynomial.C a₀ + b₀ * V := by
    have h1 : b ^ N - b₀ * V = W2 * Polynomial.C a₀ := by
      refine poly_ext fun n => ?_
      rw [Polynomial.coeff_mul_C]
      have hsum : W2.coeff n = ∑ i ∈ (b ^ N - b₀ * V).support, (Polynomial.monomial i (c2 i)).coeff n :=
        Polynomial.finsetSum_coeff _ _ _
      rw [hsum]; simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (b ^ N - b₀ * V).support n]
      by_cases hn : n ∈ (b ^ N - b₀ * V).support
      · simp only [hn, ↓reduceIte, mul_comm _ a₀, ← hc2 n]
      · simp only [hn, ↓reduceIte, zero_mul, Polynomial.notMem_support_iff.mp hn]
    linear_combination h1
  have hb₀_R : D.φ (Polynomial.C b₀) =
      D.φ (Polynomial.C W1) * D.φ (Polynomial.C (Polynomial.C a₀)) +
      D.φ (Polynomial.C b) * D.φ (Polynomial.C U) := by
    have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) hb₀_eq
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
  have hbN_R : (D.φ (Polynomial.C b)) ^ N =
      D.φ (Polynomial.C W2) * D.φ (Polynomial.C (Polynomial.C a₀)) +
      D.φ (Polynomial.C b₀) * D.φ (Polynomial.C V) := by
    have h0 := congrArg (D.φ.toRingHom.comp Polynomial.C) hbN_eq
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_add, map_mul, map_pow] using h0
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 3), (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.φ (Polynomial.C b₀)) (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs)))) k ∈ p.asIdeal) :=
    fun p => by
    constructor
    · intro h k
      refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_ (fun k₂ => h k₂.succ.succ) k₁) k
      change D.φ (Polynomial.C b₀) ∈ p.asIdeal
      rw [hb₀_R]
      exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0)) (p.asIdeal.mul_mem_right _ (h 1))
    · intro h k
      refine Fin.cases (h 0) (fun k₁ => Fin.cases ?_ (fun k₂ => h k₂.succ.succ) k₁) k
      have hpow : (D.φ (Polynomial.C b)) ^ N ∈ p.asIdeal := by
        rw [hbN_R]
        exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 0)) (p.asIdeal.mul_mem_right _ (h 1))
      exact p.isPrime.mem_of_pow_mem N hpow
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (ramified_level0_aux ha₀_mon ha₀_irr π₁ hπ₁_surj hker₁ q.natDegree D b q hb_mon hq_mon hq_cop
      hb_map rfl fs)

end RamLevel0Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamLevel0Bundle.{u} where
  specSupportVanishes_ramified_level0 := FptCech.specSupportVanishes_ramified_level0
