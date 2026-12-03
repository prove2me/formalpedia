-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel2b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:57:47.060689+00:00
-- url     : https://prove2.me/submissions/49e0eab3-69ff-49ea-a50f-8be612215abb

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
import Theorems.hex_3f.hex_0c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel1
import Theorems.hex_8f.hex_3e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel2a

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamLevel2Proof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_ramified_level1 {h : Poly3 K}
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (D.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ fs))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel1.{u}).specSupportVanishes_ramified_level1 D ha₀ fs

private lemma ramified_level2_strat_closed {h : Poly3 K}
    {S : Type u} [CommRing S] [Algebra K S] (DS : RamifiedPoly3Data K S h)
    (P : Poly2 K) (g : Poly3 K) (c : Poly1 K) (hc : c ≠ 0) :
    SpecSupportVanishes K S
      (finSnoc ![DS.φ (Polynomial.C P), DS.φ g, DS.ψ CyclicAffine3.uGen]
        (DS.φ (Polynomial.C (Polynomial.C c)))) 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel2a.{u}).ramified_level2_strat_closed DS P g c hc

private lemma ramified_level2_irred {E₁ : Type u} [Field E₁] [CharZero E₁]
    {h g : Poly3 K} {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
    (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K)
    (hp_irr : Irreducible p) (hp_cop : IsCoprime p p.derivative)
    (hc₀ : c₀ ≠ 0) (hPlc : P.leadingCoeff = c₀)
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (hc₀_u : IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))))
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p}) :
    SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel2a.{u}).ramified_level2_irred D p P c₀ hp_irr hp_cop hc₀ hPlc hPmap
    hc₀_u qP hqP_surj hker_qP

private lemma ramified_level2_aux {h g : Poly3 K} :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h)
      (p : Polynomial (FractionRing (Poly1 K))) (P : Poly2 K) (c₀ : Poly1 K),
      p.Monic → IsCoprime p p.derivative → p.natDegree = d →
      c₀ ≠ 0 → P.leadingCoeff = c₀ → P.map ι₀ = Polynomial.C (ι₀ c₀) * p →
      IsUnit (D.φ (Polynomial.C (Polynomial.C c₀))) →
      SpecSupportVanishes K R ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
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
    intro R _ _ D p P c₀ hp_mon hp_cop hdeg hc₀ hPlc hPmap hc₀_u
    rcases monic_separable_split hp_mon hp_cop with hdeg0 | hp_irr |
      ⟨p₁, p₂, hp₁_mon, hp₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hdeg0
      have hPeq : P = Polynomial.C c₀ := by
        apply hΦ₀_inj
        change P.map ι₀ = (Polynomial.C c₀).map ι₀
        rw [hPmap, hp1, mul_one, Polynomial.map_C]
      refine SpecSupportVanishes.of_one_mem ?_
      have h0 : D.φ (Polynomial.C (Polynomial.C c₀)) ∈
          Ideal.span (Set.range ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) := by
        rw [← hPeq]; exact Ideal.subset_span ⟨0, rfl⟩
      exact Ideal.eq_top_of_isUnit_mem _ h0 hc₀_u ▸ Submodule.mem_top
    · have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irr
      let fE₁ : Field (F₀[X] ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
      have hcE₁ : @CharZero (F₀[X] ⧸ Ideal.span {p}) fE₁.toAddMonoidWithOne :=
        @charZero_of_ringHom K (F₀[X] ⧸ Ideal.span {p}) _ _ fE₁
          ((Ideal.Quotient.mk (Ideal.span {p})).comp (Polynomial.C.comp (ι₀.comp Polynomial.C)))
      exact @ramified_level2_irred K _ _ (F₀[X] ⧸ Ideal.span {p}) fE₁ hcE₁ h g R _ _ D p P c₀
        hp_irr hp_cop hc₀ hPlc hPmap hc₀_u
        (Ideal.Quotient.mk (Ideal.span {p})) Ideal.Quotient.mk_surjective Ideal.mk_ker
    · obtain ⟨c₁, P₁, hc₁_ne, hP₁_lc, _, hP₁_map⟩ := exists_clear_denom_poly_monic hp₁_mon
      obtain ⟨c₂, P₂, hc₂_ne, hP₂_lc, _, hP₂_map⟩ := exists_clear_denom_poly_monic hp₂_mon
      have hc₁F : ι₀ c₁ ≠ 0 := fun h0 => hc₁_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hc₂F : ι₀ c₂ ≠ 0 := fun h0 => hc₂_ne (hι₀_inj (by rw [← map_zero ι₀] at h0; exact h0))
      have hP_rel : Polynomial.C c₀ * (P₁ * P₂) = Polynomial.C (c₁ * c₂) * P := by
        apply hΦ₀_inj
        change (Polynomial.C c₀ * (P₁ * P₂)).map ι₀ = (Polynomial.C (c₁ * c₂) * P).map ι₀
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_C, hP₁_map, hP₂_map, hPmap, hprod, map_mul, Polynomial.C_mul]; ring
      have hcop_clear : ∃ (c₃ : Poly1 K) (U₃ V₃ : Poly2 K), c₃ ≠ 0 ∧
          Polynomial.C c₃ = U₃ * P₁ + V₃ * P₂ := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨cu, U, hcu, hU⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₁)⁻¹ * u)
        obtain ⟨cv, V, hcv, hV⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₂)⁻¹ * v)
        refine ⟨cu * cv, Polynomial.C cv * U, Polynomial.C cu * V, mul_ne_zero hcu hcv, ?_⟩
        apply hΦ₀_inj
        change (Polynomial.C (cu * cv)).map ι₀ = (Polynomial.C cv * U * P₁ + Polynomial.C cu * V * P₂).map ι₀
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
      obtain ⟨c₃, U₃, V₃, hc₃_ne, hc₃_eq⟩ := hcop_clear
      let c_all : Poly1 K := c₁ * c₂ * c₃
      have hc_all_ne : c_all ≠ 0 := mul_ne_zero (mul_ne_zero hc₁_ne hc₂_ne) hc₃_ne
      refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all)))
        (ramified_level2_strat_closed D P g c_all hc_all_ne) ?_
      let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
      have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
        IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
      have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₁)) *
          D'.φ (Polynomial.C (Polynomial.C c₂)) * D'.φ (Polynomial.C (Polynomial.C c₃))) := by
        have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
            D'.φ (Polynomial.C (Polynomial.C c₁)) * D'.φ (Polynomial.C (Polynomial.C c₂)) *
            D'.φ (Polynomial.C (Polynomial.C c₃)) := by
          dsimp only [c_all]; simp only [map_mul]
        rwa [hmul] at hc_all_u
      have hc₁₂_u := isUnit_of_mul_isUnit_left hprod_u
      have hc₁_u := isUnit_of_mul_isUnit_left hc₁₂_u
      have hc₂_u := isUnit_of_mul_isUnit_right hc₁₂_u
      have hc₃_u := isUnit_of_mul_isUnit_right hprod_u
      have hc₀_u' : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀))) :=
        hc₀_u.map (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))))
      have hcov : (1 : Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))) ∈
          Ideal.span (Set.range (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen])) ⊔
          Ideal.span (Set.range ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)]) := by
        have hc₃_D' : D'.φ (Polynomial.C (Polynomial.C c₃)) =
            D'.φ (Polynomial.C U₃) * D'.φ (Polynomial.C P₁) +
            D'.φ (Polynomial.C V₃) * D'.φ (Polynomial.C P₂) := by
          have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hc₃_eq
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
        have hc₃_in : D'.φ (Polynomial.C (Polynomial.C c₃)) ∈
            Ideal.span (Set.range ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)]) := by
          rw [hc₃_D']
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
        exact Ideal.mem_sup_right (Ideal.eq_top_of_isUnit_mem _ hc₃_in hc₃_u ▸ Submodule.mem_top)
      refine SpecSupportVanishes.of_cover ![D'.φ (Polynomial.C P₁), D'.φ (Polynomial.C P₂)] hcov
        fun j => ?_
      fin_cases j
      · change SpecSupportVanishes K (Localization.Away (D'.φ (Polynomial.C P₁)))
          (awayMap (D'.φ (Polynomial.C P₁)) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
        let D'' := D'.localization_away (D'.φ (Polynomial.C P₁))
        have hP₁_u : IsUnit (D''.φ (Polynomial.C P₁)) :=
          IsLocalization.Away.algebraMap_isUnit (D'.φ (Polynomial.C P₁))
        have hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (D'.φ (Polynomial.C P₁)))
        have hc₁₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              D''.φ (Polynomial.C (Polynomial.C c₁)) * D''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₁)))).mul
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₁))))
        have hrel_D'' : D''.φ (Polynomial.C (Polynomial.C c₀)) *
            (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) =
            D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) := by
          have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl2 : ∀ p : PrimeSpectrum (Localization.Away (D'.φ (Polynomial.C P₁))),
            (∀ k : Fin 3, ![D''.φ (Polynomial.C P₂), D''.φ g, D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (D'.φ (Polynomial.C P₁)) ∘
              awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_D'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_left _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_D'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₁_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl2
          (ih p₂.natDegree (hdeg ▸ hlt₂) D'' p₂ P₂ c₂ hp₂_mon hcop₂ rfl hc₂_ne hP₂_lc hP₂_map
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₁)))))
      · change SpecSupportVanishes K (Localization.Away (D'.φ (Polynomial.C P₂)))
          (awayMap (D'.φ (Polynomial.C P₂)) ∘ awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
            ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) 4
        let D'' := D'.localization_away (D'.φ (Polynomial.C P₂))
        have hP₂_u : IsUnit (D''.φ (Polynomial.C P₂)) :=
          IsLocalization.Away.algebraMap_isUnit (D'.φ (Polynomial.C P₂))
        have hc₀_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C c₀))) :=
          hc₀_u'.map (awayMap (D'.φ (Polynomial.C P₂)))
        have hc₁₂_u'' : IsUnit (D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂)))) := by
          have h1 : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) =
              D''.φ (Polynomial.C (Polynomial.C c₁)) * D''.φ (Polynomial.C (Polynomial.C c₂)) :=
            map_mul (D''.φ.toRingHom.comp (Polynomial.C.comp Polynomial.C)) c₁ c₂
          rw [h1]
          exact (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₂)))).mul
            (hc₂_u.map (awayMap (D'.φ (Polynomial.C P₂))))
        have hrel_D'' : D''.φ (Polynomial.C (Polynomial.C c₀)) *
            (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) =
            D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) := by
          have h0 := congrArg (D''.φ.toRingHom.comp Polynomial.C) hP_rel
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.C_mul, map_mul] using h0
        have hzl1 : ∀ p : PrimeSpectrum (Localization.Away (D'.φ (Polynomial.C P₂))),
            (∀ k : Fin 3, ![D''.φ (Polynomial.C P₁), D''.φ g, D''.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
            (∀ k : Fin 3, (awayMap (D'.φ (Polynomial.C P₂)) ∘
              awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
              ![D.φ (Polynomial.C P), D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C (c₁ * c₂))) * D''.φ (Polynomial.C P) ∈
                  p.asIdeal := by
                rw [← hrel_D'']
                exact p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ (h 0))
              exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₁₂_u'')
            · exact h 1
            · exact h 2
          · intro h k; fin_cases k
            · have hm : D''.φ (Polynomial.C (Polynomial.C c₀)) *
                  (D''.φ (Polynomial.C P₁) * D''.φ (Polynomial.C P₂)) ∈ p.asIdeal := by
                rw [hrel_D'']; exact p.asIdeal.mul_mem_left _ (h 0)
              have hm2 := (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₀_u'')
              exact (p.isPrime.mem_or_mem hm2).resolve_right fun hu =>
                p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hP₂_u)
            · exact h 1
            · exact h 2
        exact SpecSupportVanishes.of_zeroLocus_eq hzl1
          (ih p₁.natDegree (hdeg ▸ hlt₁) D'' p₁ P₁ c₁ hp₁_mon hcop₁ rfl hc₁_ne hP₁_lc hP₁_map
            (hc₁_u.map (awayMap (D'.φ (Polynomial.C P₂)))))

/-- **Ramified Level 2 (`V(g, u)`):** on any localization `R` of `R_2`, if `IsRelPrime h g` then
supported cohomology along `V(g, u)` vanishes locally below degree 4. -/
theorem specSupportVanishes_ramified_vgu {h g : Poly3 K} (hhg : IsRelPrime h g)
    {R : Type u} [CommRing R] [Algebra K R] (D : RamifiedPoly3Data K R h) :
    SpecSupportVanishes K R ![D.φ g, D.ψ CyclicAffine3.uGen] 4 := by
  classical
  obtain ⟨u, v, r₃, hr₃_ne, huv⟩ := bezout_elim_ufd hhg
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
  obtain ⟨q₂, hq₂⟩ := hr₃_dvd
  obtain ⟨c₂, Q₂, hc₂_ne, hQ₂⟩ := exists_clear_denom_poly (Polynomial.C (ι₀ c₀) ^ N * q₂)
  have hPN_in_r₃ : Polynomial.C c₂ * P ^ N = Q₂ * r₃ := by
    apply hΦ₀_inj
    change (Polynomial.C c₂ * P ^ N).map ι₀ = (Q₂ * r₃).map ι₀
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hQ₂, hPmap,
      mul_pow, hq₂]; ring
  let c_all : Poly1 K := c₀ * c₂
  have hc_all_ne : c_all ≠ 0 := mul_ne_zero hc₀_ne hc₂_ne
  refine SpecSupportVanishes.of_strat (D.φ (Polynomial.C (Polynomial.C c_all))) ?_ ?_
  · have hzl : ∀ p : PrimeSpectrum R,
        (∀ k : Fin 3, (finCons (D.φ (Polynomial.C (Polynomial.C c_all)))
          (finCons (D.ψ CyclicAffine3.uGen) (D.φ ∘ ![g]))) k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![D.φ g, D.ψ CyclicAffine3.uGen]
          (D.φ (Polynomial.C (Polynomial.C c_all)))) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h k; fin_cases k
        · exact h 2
        · exact h 1
        · exact h 0
      · intro h k; fin_cases k
        · exact h 2
        · exact h 1
        · exact h 0
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_ramified_level1 D hc_all_ne ![g])
  · let D' := D.localization_away (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hc_all_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c_all))) :=
      IsLocalization.Away.algebraMap_isUnit (D.φ (Polynomial.C (Polynomial.C c_all)))
    have hprod_u : IsUnit (D'.φ (Polynomial.C (Polynomial.C c₀)) *
        D'.φ (Polynomial.C (Polynomial.C c₂))) := by
      have hmul : D'.φ (Polynomial.C (Polynomial.C c_all)) =
          D'.φ (Polynomial.C (Polynomial.C c₀)) * D'.φ (Polynomial.C (Polynomial.C c₂)) := by
        dsimp only [c_all]; simp only [map_mul]
      rwa [hmul] at hc_all_u
    have hc₀_u := isUnit_of_mul_isUnit_left hprod_u
    have hc₂_u := isUnit_of_mul_isUnit_right hprod_u
    have hr₃_eq : D'.φ (Polynomial.C r₃) = D'.φ u * D'.φ h + D'.φ v * D'.φ g := by
      have h0 := congrArg D'.φ huv.symm; simpa only [map_add, map_mul] using h0
    have hPN_eq : D'.φ (Polynomial.C (Polynomial.C c₂)) * (D'.φ (Polynomial.C P)) ^ N =
        D'.φ (Polynomial.C Q₂) * D'.φ (Polynomial.C r₃) := by
      have h0 := congrArg (D'.φ.toRingHom.comp Polynomial.C) hPN_in_r₃
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow] using h0
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (D.φ (Polynomial.C (Polynomial.C c_all)))),
        (∀ k : Fin 3, ![D'.φ (Polynomial.C P), D'.φ g, D'.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (awayMap (D.φ (Polynomial.C (Polynomial.C c_all))) ∘
          ![D.φ g, D.ψ CyclicAffine3.uGen]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
      · intro h2 k; fin_cases k
        · have hh_in : D'.φ h ∈ p.asIdeal := D'.h_mem_of_u_mem (h2 1)
          have hr₃_in : D'.φ (Polynomial.C r₃) ∈ p.asIdeal := by
            rw [hr₃_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hh_in)
              (p.asIdeal.mul_mem_left _ (h2 0))
          have hm : D'.φ (Polynomial.C (Polynomial.C c₂)) * (D'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal := by
            rw [hPN_eq]; exact p.asIdeal.mul_mem_left _ hr₃_in
          have hpow : (D'.φ (Polynomial.C P)) ^ N ∈ p.asIdeal :=
            (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hc₂_u)
          exact p.isPrime.mem_of_pow_mem N hpow
        · exact h2 0
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (ramified_level2_aux p.natDegree D' p P c₀ hp_mon hp_cop rfl hc₀_ne hPlc hPmap hc₀_u)

/-- **Part 2 (Ramified Chart Codim-2 Purity on `R_2 = Localization.Away (ofBase h.derivative)`):**
for any `h f g : Poly3 K` with `IsRelPrime f g` and `IsRelPrime h g`, supported cohomology along
`V(ofBase (h * f), ofBase g)` on `Spec R_2` vanishes locally below degree 4! -/
theorem specSupportVanishes_ramified {h f g : Poly3 K}
    (hfg : IsRelPrime f g) (hhg : IsRelPrime h g) :
    let R₂ := Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)
    SpecSupportVanishes K R₂
      ![awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase (h * f)),
        awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase g)] 4 := by
  dsimp only
  let C := CyclicAffine3 K h
  let h' : C := CyclicAffine3.ofBase h.derivative
  let R₂ := Localization.Away h'
  let D₂ := RamifiedPoly3Data.ofR2 h
  refine SpecSupportVanishes.of_strat (awayMap h' CyclicAffine3.uGen) ?_ ?_
  · -- Closed stratum `V(h*f, g, u) = V(g, u)` → `specSupportVanishes_ramified_vgu`!
    have hzl : ∀ p : PrimeSpectrum R₂,
        (∀ k : Fin 2, ![D₂.φ g, D₂.ψ CyclicAffine3.uGen] k ∈ p.asIdeal) ↔
        (∀ k : Fin 3, (finSnoc ![awayMap h' (CyclicAffine3.ofBase (h * f)),
          awayMap h' (CyclicAffine3.ofBase g)] (awayMap h' CyclicAffine3.uGen)) k ∈ p.asIdeal) :=
      fun p => by
      constructor
      · intro h2 k; fin_cases k
        · change D₂.φ (h * f) ∈ p.asIdeal
          rw [map_mul]
          exact p.asIdeal.mul_mem_right _ (D₂.h_mem_of_u_mem (h2 1))
        · exact h2 0
        · exact h2 1
      · intro h3 k; fin_cases k
        · exact h3 1
        · exact h3 2
    exact SpecSupportVanishes.of_zeroLocus_eq hzl (specSupportVanishes_ramified_vgu hhg D₂)
  · -- Open stratum `D(u)` on `R₂`: isomorphic to `D(h')` on `R_u` → Part 1 (`specSupportVanishes_etale3`)!
    let R_u := Localization.Away (CyclicAffine3.uGen (K := K) (h := h))
    let S₁ := Localization.Away (algebraMap C R_u h')
    let S₂ := Localization.Away (algebraMap C R₂ (CyclicAffine3.uGen (K := K) (h := h)))
    have hloc1' : IsLocalization.Away (h' * CyclicAffine3.uGen) S₁ :=
      IsLocalization.Away.mul (S := R_u) S₁ CyclicAffine3.uGen h'
    have hloc1 : IsLocalization.Away (CyclicAffine3.uGen * h') S₁ := by rwa [mul_comm] at hloc1'
    have hloc2 : IsLocalization.Away (CyclicAffine3.uGen * h') S₂ :=
      IsLocalization.Away.mul (S := R₂) S₂ h' CyclicAffine3.uGen
    let eC : S₁ ≃ₐ[C] S₂ :=
      IsLocalization.algEquiv (Submonoid.powers (CyclicAffine3.uGen * h')) S₁ S₂
    let eK : S₁ ≃ₐ[K] S₂ :=
      { toRingEquiv := eC.toRingEquiv
        commutes' := fun c => by
          change eC (algebraMap K S₁ c) = algebraMap K S₂ c
          rw [IsScalarTower.algebraMap_apply K C S₁, IsScalarTower.algebraMap_apply K C S₂]
          exact eC.commutes _ }
    let Eu := (CyclicAffine3.etaleDataRu h).localization_away (algebraMap C R_u h')
    have hu_S₁ : IsUnit (algebraMap R_u S₁ (algebraMap C R_u CyclicAffine3.uGen)) :=
      (IsLocalization.Away.algebraMap_isUnit (CyclicAffine3.uGen (K := K) (h := h))).map _
    have hh_S₁ : IsUnit (Eu.φ h) := by
      have hcube : -(Eu.φ h) = (algebraMap R_u S₁ (algebraMap C R_u CyclicAffine3.uGen)) ^ 3 := by
        change -(algebraMap R_u S₁ (algebraMap C R_u (CyclicAffine3.ofBase h))) = _
        rw [← map_pow, ← map_pow, CyclicAffine3.uGen_cube, map_neg, map_neg]
      have hneg : IsUnit (-(Eu.φ h)) := hcube ▸ hu_S₁.pow 3
      simpa using hneg.mul isUnit_one.neg
    have hS₁_van : SpecSupportVanishes K S₁ ![Eu.φ (h * f), Eu.φ g] 4 := by
      have hzl : ∀ p : PrimeSpectrum S₁,
          (∀ k : Fin 2, ![Eu.φ f, Eu.φ g] k ∈ p.asIdeal) ↔
          (∀ k : Fin 2, ![Eu.φ (h * f), Eu.φ g] k ∈ p.asIdeal) := fun p => by
        constructor
        · intro h2 k; fin_cases k
          · change Eu.φ (h * f) ∈ p.asIdeal; rw [map_mul]; exact p.asIdeal.mul_mem_left _ (h2 0)
          · exact h2 1
        · intro h2 k; fin_cases k
          · have hm : Eu.φ h * Eu.φ f ∈ p.asIdeal := by rw [← map_mul]; exact h2 0
            exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hh_S₁)
          · exact h2 1
      exact SpecSupportVanishes.of_zeroLocus_eq hzl (specSupportVanishes_etale3 Eu hfg)
    have htrans := SpecSupportVanishes.algEquiv eK hS₁_van
    have hcomp : (⇑eK ∘ ![Eu.φ (h * f), Eu.φ g]) =
        (awayMap (awayMap h' CyclicAffine3.uGen) ∘
          ![awayMap h' (CyclicAffine3.ofBase (h * f)), awayMap h' (CyclicAffine3.ofBase g)]) := by
      funext k
      have hmap : ∀ q : Poly3 K, eK (Eu.φ q) =
          awayMap (awayMap h' CyclicAffine3.uGen) (awayMap h' (CyclicAffine3.ofBase q)) := fun q => by
        change eC (algebraMap R_u S₁ (algebraMap C R_u (CyclicAffine3.ofBase q))) =
          algebraMap R₂ S₂ (algebraMap C R₂ (CyclicAffine3.ofBase q))
        rw [← IsScalarTower.algebraMap_apply C R_u S₁, ← IsScalarTower.algebraMap_apply C R₂ S₂]
        exact eC.commutes (CyclicAffine3.ofBase q)
      fin_cases k
      · exact hmap (h * f)
      · exact hmap g
    rwa [hcomp] at htrans

end RamLevel2Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamLevel2Bundle.{u} where
  specSupportVanishes_ramified_vgu := FptCech.specSupportVanishes_ramified_vgu
  specSupportVanishes_ramified := FptCech.specSupportVanishes_ramified
