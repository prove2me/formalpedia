-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:43:04.289987+00:00
-- url     : https://prove2.me/submissions/80e358a6-9edb-444e-a464-3dead49ccfa8

import Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI
import Theorems.hex_5a.hex_a7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level0
import Theorems.hex_88.hex_7f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level1
import Theorems.hex_6c.hex_2f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_level2a

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Level2Proof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_etale3_level1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K)
    (hndvd : ∀ r : Poly1 K, Irreducible r → r ∣ a₀ →
      ∃ i : Fin m, ¬(Polynomial.C (Polynomial.C r) ∣ fs i)) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀))) (E.φ ∘ fs)) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level1.{u}).specSupportVanishes_etale3_level1 E ha₀ fs hndvd

omit [CharZero K] in
private lemma isRelPrime_not_dvd_CC {f g : Poly3 K} (hfg : IsRelPrime f g)
    (r : Poly1 K) (hr : Irreducible r) :
    ¬(Polynomial.C (Polynomial.C r) ∣ f ∧ Polynomial.C (Polynomial.C r) ∣ g) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2a.{u}).isRelPrime_not_dvd_CC hfg r hr

private lemma level2_strat_closed {f g : Poly3 K} (hfg : IsRelPrime f g)
    {S : Type u} [CommRing S] [Algebra K S] (ES : EtalePoly3Data K S)
    (P : Poly2 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![ES.φ (Polynomial.C P), ES.φ f, ES.φ g]
        (ES.φ (Polynomial.C (Polynomial.C c)))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2a.{u}).level2_strat_closed hfg ES P c hc

private lemma specSupportVanishes_etale3_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {f g : Poly3 K} (hfg : IsRelPrime f g)
    {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level2a.{u}).specSupportVanishes_etale3_level2_irred hfg E p P c₀ hp_irr hp_cop
    hc₀ hPlc hPmap qP hqP_surj hker_qP

private lemma specSupportVanishes_etale3_level2_aux {f g : Poly3 K} (hfg : IsRelPrime f g) :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
      p.Monic → IsCoprime p p.derivative → p.natDegree = d →
      c₀ ≠ 0 → P.leadingCoeff = c₀ → P.map ι₀ = Polynomial.C (ι₀ c₀) * p →
      IsUnit (E.φ (Polynomial.C (Polynomial.C c₀))) →
      SpecSupportVanishes K R ![E.φ (Polynomial.C P), E.φ f, E.φ g] 4 := by
  classical
  dsimp only
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective Φ₀ := Polynomial.map_injective ι₀ hι₀_inj
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ E p P c₀ hp_mon hp_cop hdeg hc₀ hPlc hPmap hc₀_u
    rcases monic_separable_split hp_mon hp_cop with hdeg0 | hp_irr |
      ⟨p₁, p₂, hp₁_mon, hp₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Case 1: `p.natDegree = 0` (`p = 1`) → `P = C c₀` is a unit → empty locus!
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hdeg0
      have hPeq : P = Polynomial.C c₀ := by
        apply hΦ₀_inj
        change P.map ι₀ = (Polynomial.C c₀).map ι₀
        rw [hPmap, hp1, mul_one, Polynomial.map_C]
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : E.φ (Polynomial.C (Polynomial.C c₀)) ∈
          Ideal.span (Set.range ![E.φ (Polynomial.C P), E.φ f, E.φ g]) := by
        rw [← hPeq]; exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ h0 hc₀_u ▸ Submodule.mem_top
    · -- Case 2: `Irreducible p` → delegated to `level2_irred` with opaque `Field E₁`.
      have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irr
      let fE₁ : Field (F₀[X] ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
      have hcE₁ : @CharZero (F₀[X] ⧸ Ideal.span {p}) fE₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (F₀[X] ⧸ Ideal.span {p}) _ _ fE₁
          ((Ideal.Quotient.mk (Ideal.span {p})).comp (Polynomial.C.comp (ι₀.comp Polynomial.C)))
      exact @specSupportVanishes_etale3_level2_irred K _ _ (F₀[X] ⧸ Ideal.span {p}) fE₁ hcE₁
        f g hfg R _ _ E p P c₀ hp_irr hp_cop hc₀ hPlc hPmap
        (Ideal.Quotient.mk (Ideal.span {p})) Ideal.Quotient.mk_surjective (Ideal.mk_ker)
    · -- Case 3: `p = p₁ * p₂` coprime strictly smaller → split and apply IH to `p₂` and `p₁`.
      obtain ⟨c₁, P₁, hc₁_ne, hP₁_lc, _, hP₁_map⟩ := exists_clear_denom_poly_monic hp₁_mon
      obtain ⟨c₂, P₂, hc₂_ne, hP₂_lc, _, hP₂_map⟩ := exists_clear_denom_poly_monic hp₂_mon
      have hc₁F : ι₀ c₁ ≠ 0 := fun h0 => hc₁_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hc₂F : ι₀ c₂ ≠ 0 := fun h0 => hc₂_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hP_rel : Polynomial.C c₀ * (P₁ * P₂) = Polynomial.C (c₁ * c₂) * P := by
        apply hΦ₀_inj
        change (Polynomial.C c₀ * (P₁ * P₂)).map ι₀ = (Polynomial.C (c₁ * c₂) * P).map ι₀
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_C, hP₁_map, hP₂_map, hPmap, hprod, map_mul, Polynomial.C_mul]
        ring
      have hcop_clear : ∃ c₃ : Poly1 K, c₃ ≠ 0 ∧ Polynomial.C c₃ ∈ Ideal.span {P₁, P₂} := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₁)⁻¹ * u)
        obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₂)⁻¹ * v)
        refine ⟨cu * cv, mul_ne_zero hcu hcv, ?_⟩
        have hEq : Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂ = Polynomial.C (cu * cv) := by
          apply hΦ₀_inj
          change (Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂).map ι₀ =
            (Polynomial.C (cu * cv)).map ι₀
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
            hU, hV, hP₁_map, hP₂_map]
          have h1 : Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ c₁)⁻¹ * u)) *
              (Polynomial.C (ι₀ c₁) * p₁) = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
            calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₁)⁻¹ * ι₀ c₁) * (u * p₁)) := by
                  rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
              _ = Polynomial.C (ι₀ (cu * cv)) * (u * p₁) := by
                  rw [inv_mul_cancel₀ hc₁F, map_one, one_mul]
          have h2 : Polynomial.C (ι₀ cu) * (Polynomial.C (ι₀ cv) * (Polynomial.C (ι₀ c₂)⁻¹ * v)) *
              (Polynomial.C (ι₀ c₂) * p₂) = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
            calc _ = Polynomial.C (ι₀ (cu * cv)) * (Polynomial.C ((ι₀ c₂)⁻¹ * ι₀ c₂) * (v * p₂)) := by
                  rw [map_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
              _ = Polynomial.C (ι₀ (cu * cv)) * (v * p₂) := by
                  rw [inv_mul_cancel₀ hc₂F, map_one, one_mul]
          rw [h1, h2, ← mul_add, huv, mul_one]
        rw [← hEq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      obtain ⟨c₃, hc₃_ne, hc₃_mem⟩ := hcop_clear
      let c_all : Poly1 K := c₁ * c₂ * c₃
      have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne
      refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all)))
        (level2_strat_closed hfg E P c_all hc_all_ne) ?_
      let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
      have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
        IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
      have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₁)) *
          E'.φ (Polynomial.C (Polynomial.C c₂)) * E'.φ (Polynomial.C (Polynomial.C c₃))) := by
        simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
      have hc₁₂_u := isUnit_of_mul_isUnit_left hprod_u
      have hc₁_u := isUnit_of_mul_isUnit_left hc₁₂_u
      have hc₂_u := isUnit_of_mul_isUnit_right hc₁₂_u
      have hc₃_u := isUnit_of_mul_isUnit_right hprod_u
      have hc₀_u' : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₀))) :=
        hc₀_u.map (algebraMap R (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))))
      have hcov : (1 : Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))) ∈
          Ideal.span (Set.range (algebraMap R _ ∘ ![E.φ (Polynomial.C P), E.φ f, E.φ g])) ⊔
          Ideal.span (Set.range ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)]) := by
        have hle : Ideal.map (E'.φ.toRingHom.comp Polynomial.C) (Ideal.span {P₁, P₂}) ≤
            Ideal.span (Set.range ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)]) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨x, (rfl | rfl), rfl⟩
          · exact Ideal.subset_span ⟨0, rfl⟩
          · exact Ideal.subset_span ⟨1, rfl⟩
        have hc₃_in := hle (Ideal.mem_map_of_mem _ hc₃_mem)
        exact Ideal.mem_sup_right (Ideal.eq_top_of_isUnit_mem _ hc₃_in hc₃_u ▸ Submodule.mem_top)
      refine SpecSupportVanishes.of_cover ![E'.φ (Polynomial.C P₁), E'.φ (Polynomial.C P₂)] hcov
        fun j => ?_
      fin_cases j
      · -- On `D(E'.φ (C P₁))`: `V(C P, f, g) = V(C P₂, f, g)` → IH for `p₂`.
        change SpecSupportVanishes K (Localization.Away (E'.φ (Polynomial.C P₁)))
          (awayMap (E'.φ (Polynomial.C P₁)) ∘ awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![E.φ (Polynomial.C P), E.φ f, E.φ g]) 4
        let E'' := E'.localization_away (E'.φ (Polynomial.C P₁))
        have hP₁_u : IsUnit (E''.φ (Polynomial.C P₁)) :=
          IsLocalization.Away.algebraMap_isUnit (E'.φ (Polynomial.C P₁))
        have hc₀_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (E'.φ (Polynomial.C P₁)))
        have hc₁₂_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              E''.φ (Polynomial.C (Polynomial.C c₁)) * E''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (E''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₁)))).mul
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₁))))
        have hrel_E'' : E''.φ (Polynomial.C (Polynomial.C c₀)) *
            (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) =
            E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) := by
          have h0 := congrArg (fun q => E''.φ (Polynomial.C q)) hP_rel
          simpa only [Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ (Polynomial.C P₁))),
            (∀ k : Fin 3, ![E''.φ (Polynomial.C P₂), E''.φ f, E''.φ g] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (E'.φ (Polynomial.C P₁)) ∘
              awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![E.φ (Polynomial.C P), E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_E'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_left _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_E'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₁_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih p₂.natDegree (hdeg ▸ hlt₂) E'' p₂ P₂ c₂ hp₂_mon hcop₂ rfl hc₂_ne hP₂_lc hP₂_map
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₁)))))
      · -- On `D(E'.φ (C P₂))`: `V(C P, f, g) = V(C P₁, f, g)` → IH for `p₁`.
        change SpecSupportVanishes K (Localization.Away (E'.φ (Polynomial.C P₂)))
          (awayMap (E'.φ (Polynomial.C P₂)) ∘ awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![E.φ (Polynomial.C P), E.φ f, E.φ g]) 4
        let E'' := E'.localization_away (E'.φ (Polynomial.C P₂))
        have hP₂_u : IsUnit (E''.φ (Polynomial.C P₂)) :=
          IsLocalization.Away.algebraMap_isUnit (E'.φ (Polynomial.C P₂))
        have hc₀_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (E'.φ (Polynomial.C P₂)))
        have hc₁₂_u'' : IsUnit (E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              E''.φ (Polynomial.C (Polynomial.C c₁)) * E''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (E''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₂)))).mul
            (hc₂_u.map (awayMap (E'.φ (Polynomial.C P₂))))
        have hrel_E'' : E''.φ (Polynomial.C (Polynomial.C c₀)) *
            (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) =
            E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) := by
          have h0 := congrArg (fun q => E''.φ (Polynomial.C q)) hP_rel
          simpa only [Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (E'.φ (Polynomial.C P₂))),
            (∀ k : Fin 3, ![E''.φ (Polynomial.C P₁), E''.φ f, E''.φ g] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (E'.φ (Polynomial.C P₂)) ∘
              awayMap (E.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![E.φ (Polynomial.C P), E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * E''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_E'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : E''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (E''.φ (Polynomial.C P₁) * E''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_E'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₂_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih p₁.natDegree (hdeg ▸ hlt₁) E'' p₁ P₁ c₁ hp₁_mon hcop₁ rfl hc₁_ne hP₁_lc hP₁_map
            (hc₁_u.map (awayMap (E'.φ (Polynomial.C P₂)))))

/-- **Part 1 (3-variable étale codimension-2 purity on `Poly3 K`):**
for any étale `Poly3 K`-algebra `R` (`EtalePoly3Data K R`) and any relatively prime
`f g : Poly3 K`, the supported algebraic de Rham cohomology along `V(φ f, φ g)` vanishes
locally below degree 4. -/
theorem specSupportVanishes_etale3 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : Poly3 K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ f, E.φ g] 4 := by
  classical
  obtain ⟨u, v, r₃, hr₃_ne, huv⟩ := bezout_elim_ufd hfg
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  have : CharZero F₀ := charZero_of_ringHom (ι₀.comp Polynomial.C)
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective (Poly1 K) F₀
  have hΦ₀_inj : Function.Injective (Polynomial.mapRingHom ι₀) :=
    Polynomial.map_injective ι₀ hι₀_inj
  have hr₃F_ne : r₃.map ι₀ ≠ 0 := fun h0 => hr₃_ne (hΦ₀_inj (by simpa using h0))
  obtain ⟨p, N, hp_mon, hp_cop, hp_dvd, hr₃_dvd, _⟩ := exists_sqfreePart (r₃.map ι₀) hr₃F_ne
  obtain ⟨c₀, P, hc₀_ne, hPlc, _, hPmap⟩ := exists_clear_denom_poly_monic hp_mon
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 => hc₀_ne (hι₀_inj (by simpa using h0))
  obtain ⟨q₁, hq₁⟩ := hp_dvd
  obtain ⟨c₁, Q₁, hc₁_ne, hQ₁⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀)⁻¹ * q₁)
  have hr₃_in_P : Polynomial.C c₁ * r₃ = Q₁ * P := by
    apply hΦ₀_inj
    change (Polynomial.C c₁ * r₃).map ι₀ = (Q₁ * P).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hQ₁, hPmap, hq₁]
    calc Polynomial.C (ι₀ c₁) * (p * q₁)
        = Polynomial.C (ι₀ c₁) * (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀) * (p * q₁)) := by
          rw [inv_mul_cancel₀ hc₀F, map_one, one_mul]
      _ = Polynomial.C (ι₀ c₁) * (Polynomial.C (ι₀ c₀)⁻¹ * q₁) * (Polynomial.C (ι₀ c₀) * p) := by
          rw [map_mul]; ring
  obtain ⟨q₂, hq₂⟩ := hr₃_dvd
  obtain ⟨c₂, Q₂, hc₂_ne, hQ₂⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀) ^ N * q₂)
  have hPN_in_r₃ : Polynomial.C c₂ * P ^ N = Q₂ * r₃ := by
    apply hΦ₀_inj
    change (Polynomial.C c₂ * P ^ N).map ι₀ = (Q₂ * r₃).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ₂, hPmap,
      mul_pow, hq₂]
    ring
  let c_all : Poly1 K := c₀ * c₁ * c₂
  have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₀_ne hc₁_ne) hc₂_ne
  refine SpecSupportVanishes.of_strat (E.φ (Polynomial.C (Polynomial.C c_all))) ?_ ?_
  · -- Closed stratum `V(f, g, C (C c_all))` → Level 1!
    have hzl : ∀ p : PrimeSpectrum R,
        (∀ k : Fin 3, (finCons (E.φ (Polynomial.C (Polynomial.C c_all))) (E.φ ∘ ![f, g])) k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![E.φ f, E.φ g] (E.φ (Polynomial.C (Polynomial.C c_all)))) k ∈ p.asIdeal) :=
      fun p => by
      constructor
      · intro h k; fin_cases k
        · exact h 1
        · exact h 2
        · exact h 0
      · intro h k; fin_cases k
        · exact h 2
        · exact h 0
        · exact h 1
    refine SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3_level1 E hc_all_ne ![f, g] fun r hr _ => ?_)
    by_cases hrf : Polynomial.C (Polynomial.C r) ∣ f
    · exact ⟨1, fun hrg => isRelPrime_not_dvd_CC hfg r hr ⟨hrf, hrg⟩⟩
    · exact ⟨0, hrf⟩
  · -- Open stratum `D(E.φ (C (C c_all)))` → `V(f, g) = V(C P, f, g)` → `level2_aux`!
    let E' := E.localization_away (E.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C c₀)) *
        E'.φ (Polynomial.C (Polynomial.C c₁)) * E'.φ (Polynomial.C (Polynomial.C c₂))) := by
      simpa [c_all, Polynomial.C_mul, map_mul] using hc_all_u
    have hc₀₁_u := isUnit_of_mul_isUnit_left hprod_u
    have hc₀_u := isUnit_of_mul_isUnit_left hc₀₁_u
    have hc₂_u := isUnit_of_mul_isUnit_right hprod_u
    have hr₃_eq : E'.φ (Polynomial.C r₃) = E'.φ u * E'.φ f + E'.φ v * E'.φ g := by
      have h0 := congrArg E'.φ huv.symm
      simpa only [map_add, map_mul] using h0
    have hPN_eq : E'.φ (Polynomial.C (Polynomial.C c₂)) * (E'.φ (Polynomial.C P)) ^ N =
        E'.φ (Polynomial.C Q₂) * E'.φ (Polynomial.C r₃) := by
      have h0 := congrArg (fun q => E'.φ (Polynomial.C q)) hPN_in_r₃
      simpa only [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow] using h0
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C (Polynomial.C c_all)))),
        (∀ k : Fin 3, ![E'.φ (Polynomial.C P), E'.φ f, E'.φ g] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (algebraMap R _ ∘ ![E.φ f, E.φ g]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
      · intro h2 k; fin_cases k
        · have hr₃_in : E'.φ (Polynomial.C r₃) ∈ p.asIdeal := by
            rw [hr₃_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h2 0))
              (p.asIdeal.mul_mem_left _ (h2 1))
          have hm : E'.φ (Polynomial.C (Polynomial.C c₂)) * (E'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal := by
            rw [hPN_eq]
            exact p.asIdeal.mul_mem_left _ hr₃_in
          have hpow : (E'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
          exact p.isPrime.mem_of_pow_mem N hpow
        · exact h2 0
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3_level2_aux hfg p.natDegree E' p P c₀ hp_mon hp_cop rfl
        hc₀_ne hPlc hPmap hc₀_u)

/-- Transport of Part 1 (`specSupportVanishes_etale3`) to `MvPolynomial (Fin 3) K` via
`mvPoly3Equiv K`. -/
theorem specSupportVanishes_etale3_mv {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) :
    SpecSupportVanishes K R ![E.φ (mvPoly3Equiv K f), E.φ (mvPoly3Equiv K g)] 4 := by
  have hfg' : IsRelPrime (mvPoly3Equiv K f) (mvPoly3Equiv K g) := by
    intro d hdf hdg
    have hdf' : (mvPoly3Equiv K).symm d ∣ f := by
      obtain ⟨q, hq⟩ := hdf
      exact ⟨(mvPoly3Equiv K).symm q, by
        rw [← map_mul, ← hq, (mvPoly3Equiv K).symm_apply_apply]⟩
    have hdg' : (mvPoly3Equiv K).symm d ∣ g := by
      obtain ⟨q, hq⟩ := hdg
      exact ⟨(mvPoly3Equiv K).symm q, by
        rw [← map_mul, ← hq, (mvPoly3Equiv K).symm_apply_apply]⟩
    have hu := hfg hdf' hdg'
    have hu' : IsUnit (mvPoly3Equiv K ((mvPoly3Equiv K).symm d)) :=
      hu.map (mvPoly3Equiv K).toRingHom
    rwa [(mvPoly3Equiv K).apply_symm_apply] at hu'
  exact specSupportVanishes_etale3 E hfg'

end Level2Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Level2Bundle.{u} where
  specSupportVanishes_etale3 := FptCech.specSupportVanishes_etale3
  specSupportVanishes_etale3_mv := FptCech.specSupportVanishes_etale3_mv
