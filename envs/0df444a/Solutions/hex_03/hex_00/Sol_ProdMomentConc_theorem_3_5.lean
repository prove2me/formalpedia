-- Prove2me | solution 1 for ProdMomentConc.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:45:45.514841+00:00
-- url     : https://prove2.me/submissions/4f77e3da-2d78-4626-9fab-fb69b4482b6e

import Mathlib
import Definitions.hex_93.hex_a5.Def_OAIQWLLH000
import Definitions.hex_71.hex_40.Def_LimitedPriceChanges_LowerBound_KL
import Definitions.hex_1e.hex_68.Def_LaconicBarrier_KWiseIndep
import Definitions.hex_03.hex_8b.Def_ProdMomentConc_edgeCount
import Definitions.hex_32.hex_1b.Def_ProdMomentConc_auxGraph
import Definitions.hex_8a.hex_db.Def_ProdMomentConc_Lk
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_70.hex_0d.Def_ProdMomentConc_maxInducedDeg


open MeasureTheory ProbabilityTheory

section -- Lemma23Adapted


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc

private lemma integral_uniformOn_finset_real
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Finset α) (_hA : A.Nonempty) (f : α → ℝ) :
    (∫ x, f x ∂(uniformOn (A : Set α))) =
      (∑ x ∈ A, f x) / (A.card : ℝ) := by
  classical
  have hmeasure (x : α) :
      ((uniformOn (A : Set α)) {x}).toReal =
        if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
    rw [show ({x} : Set α) = (({x} : Finset α) : Set α) by
      ext y
      simp]
    rw [uniformOn_apply_finset, Finset.inter_singleton]
    by_cases hx : x ∈ A
    · simp [hx, ENNReal.toReal_natCast, div_eq_mul_inv]
    · simp [hx]
  have : IsProbabilityMeasure (uniformOn (A : Set α)) :=
    isProbabilityMeasure_uniformOn A.finite_toSet _hA
  rw [integral_fintype (f := f) (μ := uniformOn (A : Set α)) Integrable.of_finite]
  simp only [measureReal_def, hmeasure, smul_eq_mul, ite_mul, zero_mul]
  have hsum :
      (∑ x : α, if x ∈ A then (A.card : ℝ)⁻¹ * f x else 0) =
        ∑ x ∈ A, (A.card : ℝ)⁻¹ * f x := by
    let g : α → ℝ := fun x =>
      if x ∈ A then (A.card : ℝ)⁻¹ * f x else 0
    have hsub : (∑ x ∈ A, g x) = ∑ x ∈ Finset.univ, g x := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro x _hx hxA
      simp [g, hxA]
    calc
      _ = ∑ x ∈ Finset.univ, g x := by rfl
      _ = ∑ x ∈ A, g x := hsub.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [g, hx]
  rw [hsum, ← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

private lemma card_filter_powersetCard_succ (n k : ℕ) (i : Fin (n + 1)) :
    (((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1)).filter
      (fun S => i ∈ S)).card = n.choose k := by
  classical
  let U : Finset (Fin (n + 1)) := Finset.univ.erase i
  have hiU : i ∉ U := by
    simp [U]
  have h_avoid {T : Finset (Fin (n + 1))}
      (hT : T ∈ U.powersetCard k) : i ∉ T := by
    intro hiT
    have hsub := (Finset.mem_powersetCard.mp hT).1
    exact hiU (hsub hiT)
  have hfilter :
      ((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1)).filter
          (fun S => i ∈ S) =
        (U.powersetCard k).image (fun T => insert i T) := by
    ext S
    constructor
    · intro hS
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hiS⟩
      have hcardS : S.card = k + 1 :=
        (Finset.mem_powersetCard.mp hSpow).2
      refine Finset.mem_image.mpr ⟨S.erase i, ?_, ?_⟩
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          have hx' := Finset.mem_erase.mp hx
          simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
          exact hx'.1
        · rw [Finset.card_erase_of_mem hiS, hcardS]
          simp
      · exact Finset.insert_erase hiS
    · intro hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      have hT' := Finset.mem_powersetCard.mp hT
      have hiT : i ∉ T := h_avoid hT
      refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hiT, hT'.2]
  have hinj :
      Set.InjOn (fun T : Finset (Fin (n + 1)) => insert i T)
        (U.powersetCard k : Set (Finset (Fin (n + 1)))) := by
    intro T hT V hV hEq
    have hiT : i ∉ T := h_avoid (by simpa using hT)
    have hiV : i ∉ V := h_avoid (by simpa using hV)
    have h := congrArg (fun W : Finset (Fin (n + 1)) => W.erase i) hEq
    simpa [hiT, hiV] using h
  rw [hfilter]
  calc
    ((U.powersetCard k).image (fun T => insert i T)).card =
        (U.powersetCard k).card := Finset.card_image_iff.mpr hinj
    _ = U.card.choose k := by rw [Finset.card_powersetCard]
    _ = n.choose k := by simp [U]

private lemma sum_mem_eq_sum_ite {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → ℝ) :
    (∑ i ∈ S, f i) = ∑ i : Fin n, if i ∈ S then f i else 0 := by
  classical
  let g : Fin n → ℝ := fun i => if i ∈ S then f i else 0
  have hsub : (∑ i ∈ S, g i) = ∑ i ∈ Finset.univ, g i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _hi hiS
    simp [g, hiS]
  calc
    (∑ i ∈ S, f i) = ∑ i ∈ S, g i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, hi]
    _ = ∑ i ∈ Finset.univ, g i := hsub
    _ = _ := by rfl

private lemma exp_average_le {ι : Type*} (A : Finset ι) (hA : A.Nonempty)
    (f : ι → ℝ) :
    Real.exp ((∑ i ∈ A, f i) / (A.card : ℝ)) ≤
      (∑ i ∈ A, Real.exp (f i)) / (A.card : ℝ) := by
  classical
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  let w : ι → ℝ := fun _ => (A.card : ℝ)⁻¹
  have hw : ∀ i ∈ A, 0 ≤ w i := by
    intro i _hi
    dsimp [w]
    positivity
  have hsumw : ∑ i ∈ A, w i = 1 := by
    simp [w, hcard.ne']
  have hJ : Real.exp (∑ i ∈ A, w i * f i) ≤ ∑ i ∈ A, w i * Real.exp (f i) := by
    have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    have hw' : ∀ i ∈ A, 0 ≤ w i := hw
    have hsumw' : ∑ i ∈ A, w i = 1 := hsumw
    have hmem : ∀ i ∈ A, f i ∈ Set.univ := fun i _ => Set.mem_univ _
    have := hconv.map_sum_le hw' hsumw' hmem
    simpa using this
  have hleft :
      (∑ i ∈ A, w i • f i) = (∑ i ∈ A, f i) / (A.card : ℝ) := by
    calc
      (∑ i ∈ A, w i • f i) = (A.card : ℝ)⁻¹ * ∑ i ∈ A, f i := by
        simp only [w, smul_eq_mul, ← Finset.mul_sum]
      _ = _ := by
        rw [div_eq_mul_inv]
        exact mul_comm _ _
  have hright :
      (∑ i ∈ A, w i • Real.exp (f i)) =
        (∑ i ∈ A, Real.exp (f i)) / (A.card : ℝ) := by
    calc
      (∑ i ∈ A, w i • Real.exp (f i)) =
          (A.card : ℝ)⁻¹ * ∑ i ∈ A, Real.exp (f i) := by
        simp only [w, smul_eq_mul, ← Finset.mul_sum]
      _ = _ := by
        rw [div_eq_mul_inv]
        exact mul_comm _ _
  rw [← hleft, ← hright]
  exact hJ

theorem _root_.ProdMomentConc.Regular.community_lemma_2_3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (α : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℝ) (ht : 0 < t) :
    μ {ω | α * (n : ℝ) ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (-(t * α * (k : ℝ)))) *
        ∫⁻ S, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
          ∂μ ∂(kSubsetLaw n k) := by
  classical
  cases k with
  | zero => omega
  | succ k =>
      cases n with
      | zero => omega
      | succ n =>
          let A : Finset (Finset (Fin (n + 1))) :=
            Finset.univ.powersetCard (k + 1)
          have hAcard : A.card = (n + 1).choose (k + 1) := by
            simp [A, Finset.card_powersetCard]
          have hCnat : 0 < (n + 1).choose (k + 1) :=
            Nat.choose_pos hkn
          have hApos : 0 < A.card := by
            simpa [hAcard] using hCnat
          have hA : A.Nonempty := Finset.card_pos.mp hApos
          have hlaw : kSubsetLaw (n + 1) (k + 1) =
              uniformOn (A : Set (Finset (Fin (n + 1)))) := by
            unfold kSubsetLaw
            apply congrArg uniformOn
            ext S
            simp [A, Finset.mem_powersetCard]
          have : IsProbabilityMeasure (kSubsetLaw (n + 1) (k + 1)) := by
            rw [hlaw]
            exact isProbabilityMeasure_uniformOn A.finite_toSet hA
          have hcount (i : Fin (n + 1)) :
              (A.filter (fun S => i ∈ S)).card = n.choose k := by
            simpa [A] using card_filter_powersetCard_succ n k i
          have hdouble (z : Fin (n + 1) → ℝ) :
              (∑ S ∈ A, ∑ i ∈ S, z i) =
                (n.choose k : ℝ) * ∑ i, z i := by
            have hterm (i : Fin (n + 1)) :
                (∑ S ∈ A, if i ∈ S then z i else 0) =
                  (n.choose k : ℝ) * z i := by
              calc
                (∑ S ∈ A, if i ∈ S then z i else 0) =
                    ∑ S ∈ A.filter (fun S => i ∈ S), z i := by
                  rw [Finset.sum_filter]
                _ = (n.choose k : ℝ) * z i := by
                  simp [hcount i, nsmul_eq_mul]
            calc
              (∑ S ∈ A, ∑ i ∈ S, z i) =
                  ∑ S ∈ A, ∑ i : Fin (n + 1),
                    if i ∈ S then z i else 0 := by
                apply Finset.sum_congr rfl
                intro S _hS
                exact sum_mem_eq_sum_ite S z
              _ = ∑ i : Fin (n + 1), ∑ S ∈ A,
                    if i ∈ S then z i else 0 := by
                exact Finset.sum_comm
              _ = ∑ i : Fin (n + 1), (n.choose k : ℝ) * z i := by
                apply Finset.sum_congr rfl
                intro i _hi
                exact hterm i
              _ = (n.choose k : ℝ) * ∑ i : Fin (n + 1), z i := by
                rw [Finset.mul_sum]
          have hsumt (ω : Ω) :
              (∑ S ∈ A, t * ∑ i ∈ S, X i ω) =
                t * (n.choose k : ℝ) * ∑ i, X i ω := by
            rw [← Finset.mul_sum, hdouble]
            ring
          have hC :
              ((((n + 1).choose (k + 1) : ℕ) : ℝ)) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hCnat)
          have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by
            positivity
          have hchoose :
              (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
                ((((n + 1).choose (k + 1) : ℕ) : ℝ) *
                  ((k + 1 : ℕ) : ℝ)) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n k)
          have hratio :
              (n.choose k : ℝ) / (A.card : ℝ) =
                ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [hAcard, div_eq_div_iff hC hN]
            linear_combination hchoose
          have havg (ω : Ω) :
              (∑ S ∈ A, t * ∑ i ∈ S, X i ω) / (A.card : ℝ) =
                t * (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                  ∑ i, X i ω := by
            calc
              (∑ S ∈ A, t * ∑ i ∈ S, X i ω) / (A.card : ℝ) =
                  (t * (n.choose k : ℝ) * ∑ i, X i ω) / (A.card : ℝ) := by
                rw [hsumt]
              _ = t * ((n.choose k : ℝ) / (A.card : ℝ)) * ∑ i, X i ω := by
                ring
              _ = _ := by rw [hratio]
          have hJensen (ω : Ω) :
              Real.exp ((∑ S ∈ A, t * ∑ i ∈ S, X i ω) / (A.card : ℝ)) ≤
                (∑ S ∈ A, Real.exp (t * ∑ i ∈ S, X i ω)) / (A.card : ℝ) :=
            exp_average_le A hA (fun S => t * ∑ i ∈ S, X i ω)
          have hexponent (ω : Ω)
              (hω : α * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, X i ω) :
              t * α * ((k + 1 : ℕ) : ℝ) ≤
                (∑ S ∈ A, t * ∑ i ∈ S, X i ω) / (A.card : ℝ) := by
            rw [havg]
            have hfactor :
                0 ≤ t * (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
              positivity
            calc
              t * α * ((k + 1 : ℕ) : ℝ) =
                  (t * (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) *
                    (α * ((n + 1 : ℕ) : ℝ)) := by
                field_simp [hN]
                <;> ring
              _ ≤ (t * (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) *
                    (∑ i, X i ω) :=
                mul_le_mul_of_nonneg_left hω hfactor
              _ = _ := by ring
          let E : Set Ω :=
            {ω | α * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, X i ω}
          have hreal (ω : Ω) (hω : ω ∈ E) :
              Real.exp (t * α * ((k + 1 : ℕ) : ℝ)) ≤
                ∫ S, Real.exp (t * ∑ i ∈ S, X i ω)
                  ∂(kSubsetLaw (n + 1) (k + 1)) := by
            have hω' : α * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, X i ω := by
              simpa [E] using hω
            rw [hlaw, integral_uniformOn_finset_real A hA
              (fun S => Real.exp (t * ∑ i ∈ S, X i ω))]
            exact (Real.exp_le_exp.mpr (hexponent ω hω')).trans (hJensen ω)
          have hconvert (ω : Ω) :
              ENNReal.ofReal
                  (∫ S, Real.exp (t * ∑ i ∈ S, X i ω)
                    ∂(kSubsetLaw (n + 1) (k + 1))) =
                ∫⁻ S, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                  ∂(kSubsetLaw (n + 1) (k + 1)) := by
            apply ofReal_integral_eq_lintegral_ofReal
            · exact Integrable.of_finite
            · exact Filter.Eventually.of_forall
                (fun S => (Real.exp_pos (t * ∑ i ∈ S, X i ω)).le)
          have hpoint (ω : Ω) :
              E.indicator
                  (fun _ => ENNReal.ofReal
                    (Real.exp (t * α * ((k + 1 : ℕ) : ℝ)))) ω ≤
                ∫⁻ S, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                  ∂(kSubsetLaw (n + 1) (k + 1)) := by
            by_cases hω : ω ∈ E
            · simp only [Set.indicator_of_mem hω]
              calc
                ENNReal.ofReal (Real.exp (t * α * ((k + 1 : ℕ) : ℝ))) ≤
                    ENNReal.ofReal
                      (∫ S, Real.exp (t * ∑ i ∈ S, X i ω)
                        ∂(kSubsetLaw (n + 1) (k + 1))) :=
                  ENNReal.ofReal_le_ofReal (hreal ω hω)
                _ = _ := hconvert ω
            · simp [Set.indicator, hω]
          have hsumΩ : Measurable (fun ω => ∑ i, X i ω) := by
            apply Finset.measurable_sum
            intro i _hi
            exact hX i
          have hE : MeasurableSet E := by
            change MeasurableSet
              {ω | α * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, X i ω}
            exact measurableSet_le measurable_const hsumΩ
          have hInt :
              ENNReal.ofReal (Real.exp (t * α * ((k + 1 : ℕ) : ℝ))) * μ E ≤
                ∫⁻ ω, ∫⁻ S,
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                    ∂(kSubsetLaw (n + 1) (k + 1)) ∂μ := by
            have hmono :
                (∫⁻ ω, E.indicator
                    (fun _ => ENNReal.ofReal
                      (Real.exp (t * α * ((k + 1 : ℕ) : ℝ)))) ω ∂μ) ≤
                  ∫⁻ ω, ∫⁻ S,
                    ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                      ∂(kSubsetLaw (n + 1) (k + 1)) ∂μ :=
              lintegral_mono (fun ω => hpoint ω)
            rw [lintegral_indicator hE, setLIntegral_const] at hmono
            simpa [mul_comm] using hmono
          have hsumjoint : Measurable
              (fun p : Ω × Finset (Fin (n + 1)) =>
                ∑ i ∈ p.2, X i p.1) := by
            have heq :
                (fun p : Ω × Finset (Fin (n + 1)) =>
                  ∑ i ∈ p.2, X i p.1) =
                  (fun p => ∑ i : Fin (n + 1),
                    if i ∈ p.2 then X i p.1 else 0) := by
              funext p
              exact sum_mem_eq_sum_ite p.2 (fun i => X i p.1)
            rw [heq]
            apply Finset.measurable_sum
            intro i _hi
            have hpre : MeasurableSet {S : Finset (Fin (n + 1)) | i ∈ S} :=
              (Set.toFinite _).measurableSet
            have hmem :
                MeasurableSet {p : Ω × Finset (Fin (n + 1)) | i ∈ p.2} := by
              change MeasurableSet
                (Prod.snd ⁻¹' {S : Finset (Fin (n + 1)) | i ∈ S})
              exact measurable_snd hpre
            have hXi :
                Measurable (fun p : Ω × Finset (Fin (n + 1)) => X i p.1) :=
              (hX i).comp measurable_fst
            have hind := hXi.indicator hmem
            convert hind using 1
            ext p
            simp only [Set.mem_ofPred_eq, Set.indicator_apply]
          have hjoint : Measurable (Function.uncurry
              (fun (ω : Ω) (S : Finset (Fin (n + 1))) =>
                ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω)))) := by
            have hrealjoint : Measurable
                (fun p : Ω × Finset (Fin (n + 1)) =>
                  Real.exp (t * ∑ i ∈ p.2, X i p.1)) :=
              Real.measurable_exp.comp (measurable_const.mul hsumjoint)
            exact ENNReal.measurable_ofReal.comp hrealjoint
          have hswap :
              (∫⁻ ω, ∫⁻ S,
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                    ∂(kSubsetLaw (n + 1) (k + 1)) ∂μ) =
                ∫⁻ S, ∫⁻ ω,
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                    ∂μ ∂(kSubsetLaw (n + 1) (k + 1)) :=
            lintegral_lintegral_swap hjoint.aemeasurable
          have hbound :
              ENNReal.ofReal (Real.exp (t * α * ((k + 1 : ℕ) : ℝ))) * μ E ≤
                ∫⁻ S, ∫⁻ ω,
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                    ∂μ ∂(kSubsetLaw (n + 1) (k + 1)) :=
            hInt.trans_eq hswap
          have hcd :
              ENNReal.ofReal (Real.exp (-(t * α * ((k + 1 : ℕ) : ℝ)))) *
                  ENNReal.ofReal (Real.exp (t * α * ((k + 1 : ℕ) : ℝ))) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            rw [← Real.exp_add]
            simp
          change μ E ≤
            ENNReal.ofReal (Real.exp (-(t * α * ((k + 1 : ℕ) : ℝ)))) *
              ∫⁻ S, ∫⁻ ω,
                ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                  ∂μ ∂(kSubsetLaw (n + 1) (k + 1))
          calc
            μ E = 1 * μ E := (one_mul _).symm
            _ = (ENNReal.ofReal
                    (Real.exp (-(t * α * ((k + 1 : ℕ) : ℝ)))) *
                  ENNReal.ofReal
                    (Real.exp (t * α * ((k + 1 : ℕ) : ℝ)))) * μ E := by
              rw [hcd]
            _ = ENNReal.ofReal
                  (Real.exp (-(t * α * ((k + 1 : ℕ) : ℝ)))) *
                (ENNReal.ofReal
                  (Real.exp (t * α * ((k + 1 : ℕ) : ℝ))) * μ E) :=
              mul_assoc _ _ _
            _ ≤ ENNReal.ofReal
                  (Real.exp (-(t * α * ((k + 1 : ℕ) : ℝ)))) *
                (∫⁻ S, ∫⁻ ω,
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, X i ω))
                    ∂μ ∂(kSubsetLaw (n + 1) (k + 1))) :=
              mul_le_mul_of_nonneg_left hbound (by positivity)

end ProdMomentConc

end

section -- BranchParameter


namespace ProdMomentConc.Regular

/-- A single Chernoff parameter evaluates the good term exactly and bounds
a term with read degree d and s retained summands. -/
theorem exists_branch_parameter {p α d₀ k : ℝ} (hp : 0 < p) (hpa : p < α)
    (ha : α < 1) (hd₀ : 0 < d₀) :
    ∃ t : ℝ, 0 < t ∧
    (Real.exp (-(t*α*k)) * (1-p+p*Real.exp (t*d₀)) ^ (k/d₀) =
      Real.exp (-(k/d₀) * LimitedPriceChanges.LowerBound.klBer α p)) ∧
    ∀ d s : ℝ, d₀ ≤ d → 0 ≤ s →
      Real.exp (t*(k-s)) * (1-p+p*Real.exp (t*d)) ^ (s/d) ≤
        (1-p+p*Real.exp (t*d₀)) ^ (k/d₀) *
          Real.exp ((k/d₀-s/d)*Real.log (α/p)) := by
  let q : ℝ := α*(1-p)/(p*(1-α))
  let R : ℝ := (1-p)/(1-α)
  let c : ℝ := Real.log q
  let l : ℝ := Real.log (α/p)
  have p1 : 0 < 1-p := by linarith
  have a1 : 0 < 1-α := by linarith
  have α0 : 0 < α := hp.trans hpa
  have R0 : 0 < R := div_pos p1 a1
  have q1 : 1 < q := by
    dsimp [q]
    apply (lt_div_iff₀ (mul_pos hp a1)).2
    nlinarith
  have q0 := zero_lt_one.trans q1
  let t : ℝ := c / d₀
  have t0 : 0 < t := div_pos (Real.log_pos q1) hd₀
  have td : t*d₀ = c := by dsimp [t]; field_simp
  have base : 1-p+p*q = R := by
    dsimp [q,R]
    field_simp [hp.ne',a1.ne']
    <;> ring
  have qprod : q = (α/p)*R := by
    dsimp [q,R]
    field_simp [hp.ne',a1.ne']
  have logq : c = l + Real.log R := by
    dsimp [c,l]
    rw [qprod,Real.log_mul (div_ne_zero α0.ne' hp.ne') R0.ne']
  have logR : Real.log R = c-l := by linarith
  have logInv : Real.log ((1-α)/(1-p)) = -Real.log R := by
    dsimp [R]
    rw [Real.log_div a1.ne' p1.ne', Real.log_div p1.ne' a1.ne']
    ring
  have expo : Real.exp c = q := Real.exp_log q0
  refine ⟨t,t0,?_,?_⟩
  · rw [td,expo,base,Real.rpow_def_of_pos R0,← Real.exp_add]
    congr 1
    dsimp [t]
    rw [logq,LimitedPriceChanges.LowerBound.klBer,logInv]
    dsimp [l]
    ring
  · intro d s hd hs
    have dpos := hd₀.trans_le hd
    have shNonneg : 0 ≤ t*d-c := by rw [← td]; nlinarith
    have shift : Real.exp (t*d-c) * q = Real.exp (t*d) := by
      rw [← expo,← Real.exp_add]
      congr 1
      ring
    have basepos : 0 ≤ 1-p+p*Real.exp (t*d) := by positivity
    have bnd : 1-p+p*Real.exp (t*d) ≤ Real.exp (t*d-l) := by
      calc
        _ ≤ Real.exp (t*d-c) * (1-p) + p*Real.exp (t*d) := by
          have h : 1 ≤ Real.exp (t*d-c) := Real.one_le_exp_iff.mpr shNonneg
          nlinarith
        _ = Real.exp (t*d-c) * R := by
          rw [← shift,← base]
          ring
        _ = _ := by
          conv_lhs => rhs; rw [← Real.exp_log R0]
          rw [← Real.exp_add,logR]
          congr 1
          ring
    calc
      _ ≤ Real.exp (t*(k-s)) * Real.exp (t*d-l) ^ (s/d) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow basepos bnd (div_nonneg hs dpos.le))
          (Real.exp_nonneg _)
      _ = _ := by
        rw [td,expo,base,Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos R0,
          Real.log_exp,logR,← Real.exp_add,← Real.exp_add]
        congr 1
        have td' : t = c/d₀ := rfl
        rw [td']
        field_simp [hd₀.ne',dpos.ne']
        <;> ring

end ProdMomentConc.Regular

end

section -- ThreeEvents


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

private theorem weighted_bad_mass {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {A : Set S} (hA : MeasurableSet A)
    {B c : ℝ} (hB : 0 ≤ B) (h : ν.real A ≤ Real.exp (-c)) :
    (∫⁻ s, A.indicator (fun _ => ENNReal.ofReal (B * Real.exp c)) s ∂ν) ≤
      ENNReal.ofReal B := by
  have ha : ν A ≤ ENNReal.ofReal (Real.exp (-c)) := by
    have hh := ENNReal.ofReal_le_ofReal h
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top ν A)] at hh
  rw [lintegral_indicator_const hA]
  calc
    _ ≤ ENNReal.ofReal (B * Real.exp c) * ENNReal.ofReal (Real.exp (-c)) :=
      mul_le_mul_of_nonneg_left ha zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_nonneg _)),mul_assoc,← Real.exp_add,
        add_neg_cancel,Real.exp_zero,mul_one]

/-- A uniform envelope plus two separately chargeable bad events. -/
theorem integrate_three_envelopes {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] (F : S → ENNReal)
    (A C : Set S) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (B c₁ c₂ : ℝ) (hB : 0 ≤ B)
    (pA : ν.real A ≤ Real.exp (-c₁)) (pC : ν.real C ≤ Real.exp (-c₂))
    (dom : ∀ᵐ s ∂ν, F s ≤ ENNReal.ofReal B +
        A.indicator (fun _ => ENNReal.ofReal (B * Real.exp c₁)) s +
        C.indicator (fun _ => ENNReal.ofReal (B * Real.exp c₂)) s) :
    (∫⁻ s,F s ∂ν) ≤ ENNReal.ofReal (3*B) := by
  let ia : S → ENNReal := A.indicator (fun _ => ENNReal.ofReal (B * Real.exp c₁))
  let ic : S → ENNReal := C.indicator (fun _ => ENNReal.ofReal (B * Real.exp c₂))
  have mia : Measurable ia := measurable_const.indicator hA
  have h : (∫⁻ s, F s ∂ν) ≤ ∫⁻ s, ENNReal.ofReal B + ia s + ic s ∂ν :=
    lintegral_mono_ae dom
  rw [lintegral_add_left (μ := ν) (f := fun s : S => ENNReal.ofReal B + ia s)
      (measurable_const.add mia) ic,
    lintegral_add_left (μ := ν) (f := fun _ : S => ENNReal.ofReal B) measurable_const ia] at h
  simp only [lintegral_const,measure_univ,mul_one] at h
  refine h.trans ?_
  have b := add_le_add
    (add_le_add (le_refl (ENNReal.ofReal B)) (weighted_bad_mass hA hB pA))
    (weighted_bad_mass hC hB pC)
  refine b.trans_eq ?_
  rw [← ENNReal.ofReal_add hB hB,← ENNReal.ofReal_add (add_nonneg hB hB) hB]
  congr 1
  ring

end ProdMomentConc.Regular

end

section -- MgfReplay


namespace ProdMomentConc.ReadDegreeReplay


section

open Finset

namespace ReadDegree

/-- A probability-weighted product-of-roots inequality for a single coordinate. -/
theorem weighted_roots {ι β : Type*} [Fintype ι] [Fintype β]
    (k : ℕ) (hk : 0 < k) (hc : Fintype.card ι ≤ k)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hw₁ : ∑ b, w b = 1)
    (f : ι → β → ℝ) (hf : ∀ i b, 0 ≤ f i b) :
    (∑ b, w b * ∏ i, f i b ^ (1 / (k : ℝ))) ≤
      ∏ i, (∑ b, w b * f i b) ^ (1 / (k : ℝ)) := by
  classical
  let r : ℝ := 1 / (k : ℝ)
  let A (i : ι) : ℝ := ∑ b, w b * f i b
  change (∑ b, w b * ∏ i, f i b ^ r) ≤ ∏ i, A i ^ r
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < r := one_div_pos.mpr hkr
  have hA i : 0 ≤ A i := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (hf i b)
  by_cases hzero : ∃ i, A i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hB (b : β) : w b * (∏ j, f j b ^ r) = 0 := by
      by_cases hb : w b = 0
      · simp [hb]
      · have hbi : w b * f i b ≤ A i :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hf i j)) (Finset.mem_univ b)
        have hfi : f i b = 0 := by
          rw [hi] at hbi
          exact le_antisymm (nonpos_of_mul_nonpos_right hbi (lt_of_le_of_ne (hw b) (Ne.symm hb))) (hf i b)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show f i b ^ r = 0 by
          rw [hfi, Real.zero_rpow hr.ne'])]
        exact mul_zero _
    simp_rw [hB]
    simp only [Finset.sum_const_zero]
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hA i) _
  · have hApos i : 0 < A i := lt_of_le_of_ne (hA i) (Ne.symm (fun h => hzero ⟨i,h⟩))
    let g (i : ι) (b : β) : ℝ := f i b / A i
    let a : Option ι → ℝ := fun j => j.elim (1 - (Fintype.card ι : ℝ) * r) (fun _ => r)
    let z (b : β) : Option ι → ℝ := fun j => j.elim 1 (fun i => g i b)
    have hcr : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hc
    have hrest : 0 ≤ 1 - (Fintype.card ι : ℝ) * r := by
      apply sub_nonneg.mpr
      calc
        (Fintype.card ι : ℝ) * r ≤ (k : ℝ) * r :=
          mul_le_mul_of_nonneg_right hcr hr.le
        _ = 1 := by dsimp [r]; field_simp
    have hstep (b : β) : (∏ i, g i b ^ r) ≤
        (1 - (Fintype.card ι : ℝ) * r) + ∑ i, r * g i b := by
      have hsum : ∑ j, a j = 1 := by
        rw [Fintype.sum_option]
        simp [a, Finset.sum_const]
      have hgeom := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Option ι)) a (z b)
        (fun j _ => by cases j with | none => exact hrest | some _ => exact hr.le) hsum
        (fun j _ => by cases j with | none => exact zero_le_one | some i => exact div_nonneg (hf i b) (hA i))
      rw [Fintype.prod_option, Fintype.sum_option] at hgeom
      simpa [a, z] using hgeom
    have hmoment (i : ι) : ∑ b, w b * g i b = 1 := by
      simp_rw [g, ← mul_div_assoc, ← Finset.sum_div]
      exact div_self (hApos i).ne'
    have havg : (∑ b, w b * (∑ i, r * g i b)) = (Fintype.card ι : ℝ) * r := by
      calc
        _ = ∑ i, ∑ b, w b * (r * g i b) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ i, r * ∑ b, w b * g i b := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by simp [hmoment, Finset.sum_const]
    have hprod : (∑ b, w b * ∏ i, g i b ^ r) ≤ 1 := by
      calc
        _ ≤ ∑ b, w b * ((1 - (Fintype.card ι : ℝ) * r) + ∑ i, r * g i b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep b) (hw b)
        _ = 1 := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul, havg]
          ring
    have hden : 0 < ∏ i, A i ^ r :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hApos i) _
    have hnorm : (∑ b, w b * ∏ i, f i b ^ r) / (∏ i, A i ^ r) ≤ 1 := by
      simpa only [g, Real.div_rpow (hf _ _) (hA _), Finset.prod_div_distrib,
        ← mul_div_assoc, ← Finset.sum_div] using hprod
    simpa only [one_mul] using (div_le_iff₀ hden).mp hnorm

end ReadDegree

end

section

open Finset

namespace ReadDegree

noncomputable def cubeMean {β : Type*} [Fintype β] {m : ℕ} (w : Fin m → β → ℝ)
    (f : (Fin m → β) → ℝ) : ℝ :=
  ∑ x, (∏ j, w j (x j)) * f x

theorem cube_mean_cons {β : Type*} [Fintype β] {m : ℕ} (w : Fin (m+1) → β → ℝ)
    (f : (Fin (m+1) → β) → ℝ) :
    cubeMean w f = cubeMean (fun j : Fin m => w j.succ)
      (fun x => ∑ b, w 0 b * f (Fin.cons b x)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (m+1) => β)
  unfold cubeMean
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let y : Fin (m + 1) → β := Fin.cons b x
  change ((∏ j, w j (y j)) * f y) =
    (∏ j, w j.succ (x j)) * (w 0 b * f y)
  rw [Fin.prod_univ_succ]
  simp only [y, Fin.cons_zero, Fin.cons_succ]
  ring

theorem cube_mean_mono {β : Type*} [Fintype β] {m : ℕ} (w : Fin m → β → ℝ)
    (hw : ∀ j b, 0 ≤ w j b) {f g : (Fin m → β) → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean w f ≤ cubeMean w g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (Finset.prod_nonneg fun j _ => hw j (x j))

/-- A finite product inequality under a coordinate-wise read bound. -/
theorem cube_roots {ι β : Type*} [Fintype ι] [Fintype β] {m : ℕ}
    (k : ℕ) (hk : 0 < k)
    (w : Fin m → β → ℝ) (hw : ∀ j b, 0 ≤ w j b) (hw₁ : ∀ j, ∑ b, w j b = 1)
    (P : Fin m → Finset ι) (hP : ∀ j, (P j).card ≤ k)
    (f : ι → (Fin m → β) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdep : ∀ i x y, (∀ j, i ∈ P j → x j = y j) → f i x = f i y) :
    cubeMean w (fun x => ∏ i, f i x ^ (1 / (k : ℝ))) ≤
      ∏ i, (cubeMean w (f i)) ^ (1 / (k : ℝ)) := by
  classical
  induction m with
  | zero =>
    let x : Fin 0 → β := fun j => Fin.elim0 j
    have hbase (g : (Fin 0 → β) → ℝ) : cubeMean w g = g x := by
      unfold cubeMean
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        exact (hy (Subsingleton.elim _ _)).elim
      · exact fun hx => (hx (Finset.mem_univ x)).elim
    simp only [hbase, le_refl]
  | succ m ih =>
    let r : ℝ := 1 / (k : ℝ)
    let w' (j : Fin m) := w j.succ
    let G (i : ι) (x : Fin m → β) := ∑ b, w 0 b * f i (Fin.cons b x)
    have hG i x : 0 ≤ G i x := Finset.sum_nonneg fun b _ => mul_nonneg (hw 0 b) (hf i _)
    have hGdep (i : ι) (x y : Fin m → β)
        (hxy : ∀ j : Fin m, i ∈ P j.succ → x j = y j) : G i x = G i y := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply hdep
      intro j
      exact Fin.cases (by simp) (fun u hu => hxy u hu) j
    have hstep (x : Fin m → β) :
        (∑ b, w 0 b * ∏ i, f i (Fin.cons b x) ^ r) ≤ ∏ i, G i x ^ r := by
      let S := P 0
      let T := Finset.univ \ S
      let C := ∏ i ∈ T, G i x ^ r
      have hsplit (u : ι → ℝ) : ∏ i, u i = (∏ i ∈ T, u i) * ∏ i ∈ S, u i :=
        (Finset.prod_sdiff (Finset.subset_univ S)).symm
      have hconst (i : ι) (hi : i ∈ T) (b : β) : f i (Fin.cons b x) = G i x := by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have heq (a : β) : f i (Fin.cons a x) = f i (Fin.cons b x) := by
          apply hdep
          intro j
          exact Fin.cases (fun h => (hnot h).elim) (fun j _ => rfl) j
        unfold G
        simp_rw [heq, ← Finset.sum_mul, hw₁, one_mul]
      have hprod (b : β) : (∏ i, f i (Fin.cons b x) ^ r) = C * ∏ i ∈ S, f i (Fin.cons b x) ^ r := by
        rw [hsplit]
        congr 1
        exact Finset.prod_congr rfl fun i hi => congrArg (fun z : ℝ => z ^ r) (hconst i hi b)
      have hc : Fintype.card ↥S ≤ k := by simpa using hP 0
      have hlocal := weighted_roots (ι := ↥S) k hk hc (w 0) (hw 0) (hw₁ 0)
        (fun i b => f i (Fin.cons b x)) (fun i b => hf i _)
      change (∑ b, w 0 b * ∏ i : ↥S, f i (Fin.cons b x) ^ r) ≤
        (∏ i : ↥S, G i x ^ r) at hlocal
      have hatt (b : β) : (∏ i : ↥S, f i (Fin.cons b x) ^ r) =
          ∏ i ∈ S, f i (Fin.cons b x) ^ r := by
        rw [Finset.univ_eq_attach S]
        exact Finset.prod_attach S (fun i => f i (Fin.cons b x) ^ r)
      have hGtt : (∏ i : ↥S, G i x ^ r) = ∏ i ∈ S, G i x ^ r := by
        rw [Finset.univ_eq_attach S]
        exact Finset.prod_attach S (fun i => G i x ^ r)
      simp_rw [hatt, hGtt] at hlocal
      calc
        _ = C * (∑ b, w 0 b * ∏ i ∈ S, f i (Fin.cons b x) ^ r) := by
          simp_rw [hprod, Finset.mul_sum, mul_left_comm (w 0 _)]
        _ ≤ C * ∏ i ∈ S, G i x ^ r :=
          mul_le_mul_of_nonneg_left hlocal (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hG i x) _)
        _ = _ := (hsplit (fun i => G i x ^ r)).symm
    change cubeMean w (fun x => ∏ i, f i x ^ r) ≤ ∏ i, (cubeMean w (f i)) ^ r
    rw [cube_mean_cons w (fun x => ∏ i, f i x ^ r)]
    have hmeans (i : ι) : cubeMean w (f i) = cubeMean w' (G i) := cube_mean_cons w (f i)
    simp_rw [hmeans]
    exact (cube_mean_mono w' (fun j => hw j.succ) hstep).trans
      (ih w' (fun j => hw j.succ) (fun j => hw₁ j.succ) (fun j => P j.succ)
        (fun j => hP j.succ) G hG hGdep)

end ReadDegree

end

section

open Finset MeasureTheory ProbabilityTheory

namespace ReadDegree

theorem integral_eq_cube_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (X : Fin m → Ω → Bool)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (g : (Fin m → Bool) → ℝ) :
    (∫ ω, g (fun j => X j ω) ∂μ) =
      cubeMean (fun j b => (μ.map (X j)).real {b}) g := by
  let Y (ω : Ω) (j : Fin m) := X j ω
  have hY : Measurable Y := measurable_pi_iff.mpr hXm
  have hg : Measurable g := Measurable.of_discrete
  let ν (j : Fin m) := μ.map (X j)
  have hν (j : Fin m) : IsProbabilityMeasure (ν j) :=
    Measure.isProbabilityMeasure_map (hXm j).aemeasurable
  have hmap : μ.map Y = Measure.pi ν :=
    hX.map_fun_eq_pi_map (fun j => (hXm j).aemeasurable)
  change (∫ ω, g (Y ω) ∂μ) = cubeMean (fun j b => (ν j).real {b}) g
  rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite, cubeMean]
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]

theorem prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Real.mul_rpow (ha i) (Finset.prod_nonneg fun j _ => ha j), ih]

end ReadDegree

/-- The read-degree product moment bound on independent Boolean coordinates. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (P : Fin n → Finset (Fin m)) (F : (i : Fin n) → (P i → Bool) → ℝ)
    (hF : ∀ i b, 0 ≤ F i b) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ Δ) :
    ∫ ω, ∏ i, F i (fun j => X j ω) ∂μ ≤
      (∏ i, ∫ ω, F i (fun j => X j ω) ^ Δ ∂μ) ^ (1 / (Δ : ℝ)) := by
  classical
  let w (j : Fin m) (b : Bool) := (μ.map (X j)).real {b}
  let f (i : Fin n) (x : Fin m → Bool) := F i (fun j => x j)
  let S (j : Fin m) : Finset (Fin n) := Finset.univ.filter (fun i => j ∈ P i)
  let r : ℝ := 1 / (Δ : ℝ)
  have hw (j : Fin m) (b : Bool) : 0 ≤ w j b := ENNReal.toReal_nonneg
  have hw₁ (j : Fin m) : ∑ b, w j b = 1 := by
    have hν : IsProbabilityMeasure (μ.map (X j)) :=
      Measure.isProbabilityMeasure_map (hXm j).aemeasurable
    change ∑ b : Bool, (μ.map (X j)).real {b} = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hS (j : Fin m) : (S j).card ≤ Δ := by
    unfold S
    exact hread j
  have hdep (i : Fin n) (x y : Fin m → Bool)
      (hxy : ∀ j, i ∈ S j → x j = y j) : f i x ^ Δ = f i y ^ Δ := by
    have heq : (fun j : P i => x j) = (fun j : P i => y j) := by
      funext j
      exact hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
    simp only [f, heq]
  have hf (i : Fin n) (x : Fin m → Bool) : 0 ≤ f i x := hF i _
  have hr (i : Fin n) (x : Fin m → Bool) : (f i x ^ Δ) ^ r = f i x := by
    rw [← Real.rpow_natCast_mul (hf i x)]
    have hpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    rw [show (Δ : ℝ) * r = 1 by dsimp [r]; field_simp, Real.rpow_one]
  have hmean (i : Fin n) : 0 ≤ ReadDegree.cubeMean w (fun x => f i x ^ Δ) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hw j (x j)) (pow_nonneg (hf i x) _)
  have hbound := ReadDegree.cube_roots Δ hΔ w hw hw₁ S hS (fun i x => f i x ^ Δ)
    (fun i x => pow_nonneg (hf i x) _) hdep
  change ReadDegree.cubeMean w (fun x => ∏ i, (f i x ^ Δ) ^ r) ≤
    ∏ i, (ReadDegree.cubeMean w (fun x => f i x ^ Δ)) ^ r at hbound
  simp_rw [hr] at hbound
  change (∫ ω, ∏ i, f i (fun j => X j ω) ∂μ) ≤
    (∏ i, ∫ ω, f i (fun j => X j ω) ^ Δ ∂μ) ^ r
  rw [ReadDegree.integral_eq_cube_mean μ X hXm hX (fun x => ∏ i, f i x)]
  have hrewrite (i : Fin n) : (∫ ω, f i (fun j => X j ω) ^ Δ ∂μ) =
    ReadDegree.cubeMean w (fun x => f i x ^ Δ) :=
    ReadDegree.integral_eq_cube_mean μ X hXm hX (fun x => f i x ^ Δ)
  simp_rw [hrewrite]
  rw [ReadDegree.prod_rpow Finset.univ _ hmean]
  exact hbound

end

end ProdMomentConc.ReadDegreeReplay

open MeasureTheory ProbabilityTheory

theorem _root_.ProdMomentConc.Regular.replay_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m k : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (P : Fin k → Finset (Fin m)) (f : (i : Fin k) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (d : ℕ) (hd : 1 ≤ d) (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ d)
    (t : ℝ) (ht : 0 < t) :
    ∫ ω, Real.exp (t * ∑ i, f i (fun j => X j ω)) ∂μ ≤
        (∏ i, ∫ ω, Real.exp (t * (d : ℝ) * f i (fun j => X j ω)) ∂μ) ^ (1 / (d : ℝ)) ∧
      (∏ i, ∫ ω, Real.exp (t * (d : ℝ) * f i (fun j => X j ω)) ∂μ) ^ (1 / (d : ℝ)) ≤
        (1 - p + p * Real.exp (t * (d : ℝ))) ^ ((k : ℝ) / (d : ℝ)) := by
  classical
  let Y (i : Fin k) (ω : Ω) : ℝ := f i (fun j => X j ω)
  let c : ℝ := t * (d : ℝ)
  have dn : (0 : ℝ) < d := by exact_mod_cast hd
  have cn : 0 ≤ c := mul_nonneg ht.le dn.le
  change (∫ ω, Real.exp (t * ∑ i, Y i ω) ∂μ) ≤
      (∏ i, ∫ ω, Real.exp (c * Y i ω) ∂μ) ^ (1 / (d : ℝ)) ∧
    (∏ i, ∫ ω, Real.exp (c * Y i ω) ∂μ) ^ (1 / (d : ℝ)) ≤
      (1-p+p*Real.exp c) ^ ((k : ℝ) / (d : ℝ))
  constructor
  · have h := ProdMomentConc.ReadDegreeReplay.solution μ X hXm hX P
      (fun i b => Real.exp (t * f i b)) (fun _ _ => Real.exp_nonneg _) d hd hread
    change (∫ ω, ∏ i, Real.exp (t * Y i ω) ∂μ) ≤
      (∏ i, ∫ ω, (Real.exp (t * Y i ω)) ^ d ∂μ) ^ (1 / (d : ℝ)) at h
    have left (ω : Ω) : (∏ i, Real.exp (t * Y i ω)) =
        Real.exp (t * ∑ i, Y i ω) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    have right (i : Fin k) (ω : Ω) :
        (Real.exp (t * Y i ω)) ^ d = Real.exp (c * Y i ω) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [c]
      ring
    simp_rw [left,right] at h
    exact h
  · by_cases k0 : k = 0
    · subst k
      simp
    have Ymeas (i : Fin k) : Measurable (Y i) :=
      (Measurable.of_discrete : Measurable (f i)).comp (measurable_pi_iff.mpr fun j => hXm j)
    have intY (i : Fin k) : Integrable (Y i) μ :=
      (integrable_const (1 : ℝ)).mono' (Ymeas i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf i _).1]
          exact (hf i _).2)
    have intExp (i : Fin k) : Integrable (fun ω => Real.exp (c * Y i ω)) μ :=
      (integrable_const (Real.exp c)).mono'
        (Real.measurable_exp.comp (measurable_const.mul (Ymeas i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          apply Real.exp_le_exp.mpr
          simpa using mul_le_mul_of_nonneg_left (hf i _).2 cn)
    let A (i : Fin k) : ℝ := ∫ ω, Real.exp (c * Y i ω) ∂μ
    let B : ℝ := 1 - p + p * Real.exp c
    have nonneg (i : Fin k) : 0 ≤ A i :=
      integral_nonneg fun _ => Real.exp_nonneg _
    have bounded (i : Fin k) : A i ≤ B := by
      have subInt : Integrable (fun ω => 1 - Y i ω) μ := (integrable_const (1 : ℝ)).sub (intY i)
      have mulInt : Integrable (fun ω => Y i ω * Real.exp c) μ := (intY i).mul_const _
      calc
        A i ≤ ∫ ω, (1 - Y i ω) + Y i ω * Real.exp c ∂μ := by
          apply integral_mono (intExp i) (subInt.add mulInt)
          intro ω
          obtain ⟨_,convex⟩ := (show ConvexOn ℝ (Set.univ : Set ℝ) Real.exp from convexOn_exp)
          have h := @convex (0 : ℝ) (Set.mem_univ _) c (Set.mem_univ _) (1-Y i ω) (Y i ω)
            (sub_nonneg.mpr (hf i _).2) (hf i _).1 (by ring)
          simpa [smul_eq_mul, mul_comm (Y i ω) c] using h
        _ = B := by
          rw [integral_add subInt mulInt, integral_sub (integrable_const (1 : ℝ)) (intY i),
            integral_mul_const]
          have h : (∫ ω, Y i ω ∂μ) = p := hmean i
          simp [h,B]
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero k0⟩
    have b0 : 0 ≤ B := (nonneg i).trans (bounded i)
    have hp : (∏ i, A i) ≤ B ^ k := by
      calc
        (∏ i, A i) ≤ ∏ _i : Fin k, B :=
          Finset.prod_le_prod (fun i _ => nonneg i) (fun i _ => bounded i)
        _ = B ^ k := by simp
    calc
      (∏ i, A i) ^ (1 / (d : ℝ)) ≤ (B ^ k) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => nonneg i) hp
          (div_nonneg zero_le_one dn.le)
      _ = B ^ ((k : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast_mul b0, one_div, div_eq_mul_inv]

end

section -- RestrictedMGF


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem restrict_indep_bits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m r : ℕ}
    (X : Fin m → Ω → Bool)
    (hX : LaconicBarrier.KWiseIndep μ (fun j ω => if X j ω then (1 : ℝ) else 0) r)
    (U : Finset (Fin m)) (hU : U.card ≤ r) :
    iIndepFun (fun j : U => X j) μ := by
  classical
  let decode (x : ℝ) : Bool := if x ∈ ({1} : Set ℝ) then true else false
  have meas : Measurable decode :=
    measurable_const.piecewise (measurableSet_singleton _) measurable_const
  have recover (x : Bool) : decode (if x then (1 : ℝ) else 0) = x := by
    cases x <;> simp [decode]
  have h := (hX U hU).comp (fun _ => decode) (fun _ => meas)
  have eq : (fun i : U => decode ∘ fun ω => if X i ω then (1 : ℝ) else 0) =
      (fun i : U => X i) := by
    funext i ω
    exact recover (X i ω)
  rw [eq] at h
  exact h

/-- A set of outputs whose variables fit inside the independence budget has
the same moment bound as a fully independent read-family. -/
theorem induced_subset_mgf_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n r : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j))
    (hX : LaconicBarrier.KWiseIndep μ (fun j ω => if X j ω then (1 : ℝ) else 0) r)
    (P : Fin n → Finset (Fin m)) (f : (i : Fin n) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (ht : 0 < t) (S : Finset (Fin n))
    (hread : ∀ j, (S.filter (fun i => j ∈ P i)).card ≤ d)
    (hU : (S.biUnion P).card ≤ r) :
    ∫ ω, Real.exp (t * ∑ i ∈ S, f i (fun j => X j ω)) ∂μ ≤
      (1-p+p*Real.exp (t*(d : ℝ))) ^ ((S.card : ℝ) / (d : ℝ)) := by
  classical
  let U := S.biUnion P
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let idx (i : Fin S.card) : Fin n := (eS i).val
  have idxInj : Function.Injective idx := fun _ _ h => eS.injective (Subtype.ext h)
  let X' (j : Fin U.card) := X (eU j).val
  have hX' : iIndepFun X' μ :=
    iIndepFun.precomp eU.injective (restrict_indep_bits X hX U hU)
  let intoU (i : Fin S.card) (j : P (idx i)) : U :=
    ⟨j.val,Finset.mem_biUnion.mpr ⟨idx i,(eS i).property,j.property⟩⟩
  let slot (i : Fin S.card) : (P (idx i)) ↪ Fin U.card :=
    ⟨fun j => eU.symm (intoU i j),by
      intro j k h
      have same := eU.symm.injective h
      exact Subtype.ext (congrArg (fun u : U => u.val) same)⟩
  let Q (i : Fin S.card) : Finset (Fin U.card) :=
    (P (idx i)).attach.map (slot i)
  have var (i : Fin S.card) (j : P (idx i)) : (eU (slot i j)).val = j.val := by
    change (eU (eU.symm (intoU i j))).val = j.val
    rw [Equiv.apply_symm_apply]
  have memQ (i : Fin S.card) (j : Fin U.card) : j ∈ Q i ↔ (eU j).val ∈ P (idx i) := by
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp h
      rw [var]
      exact q.property
    · intro h
      let q : P (idx i) := ⟨(eU j).val,h⟩
      refine Finset.mem_map.mpr ⟨q,Finset.mem_attach _ _,eU.injective ?_⟩
      exact Subtype.ext (var i q)
  let intoQ (i : Fin S.card) (j : P (idx i)) : Q i :=
    ⟨slot i j,Finset.mem_map.mpr ⟨j,Finset.mem_attach _ _,rfl⟩⟩
  let F (i : Fin S.card) (b : Q i → Bool) := f (idx i) (fun j => b (intoQ i j))
  have evaluate (i : Fin S.card) (ω : Ω) :
      F i (fun j => X' j ω) = f (idx i) (fun j => X j ω) := by
    dsimp [F,X',intoQ]
    congr 1
    funext j
    rw [var]
  have read (j : Fin U.card) : (Finset.univ.filter (fun i => j ∈ Q i)).card ≤ d := by
    calc
      _ ≤ (S.filter (fun i => (eU j).val ∈ P i)).card := by
        refine Finset.card_le_card_of_injOn idx ?_ idxInj.injOn
        intro i hi
        exact Finset.mem_filter.mpr ⟨(eS i).property,(memQ i j).mp (Finset.mem_filter.mp hi).2⟩
      _ ≤ d := hread (eU j).val
  have mean (i : Fin S.card) : ∫ ω, F i (fun j => X' j ω) ∂μ = p := by
    simp_rw [evaluate]
    exact hmean (idx i)
  have h := _root_.ProdMomentConc.Regular.replay_mgf μ X' (fun j => hXm (eU j).val) hX' Q F
    (fun i b => hf (idx i) (fun j => b (intoQ i j))) p mean d hd read t ht
  have bnd := h.1.trans h.2
  have sumEq (ω : Ω) :
      (∑ i : Fin S.card, f (idx i) (fun j => X j ω)) =
      ∑ i ∈ S, f i (fun j => X j ω) := by
    calc
      _ = ∑ i : S, f i (fun j => X j ω) :=
        Equiv.sum_comp eS (fun i : S => f i (fun j => X j ω))
      _ = _ := Finset.sum_attach S (fun i => f i (fun j => X j ω))
  simpa only [evaluate,sumEq] using bnd

end ProdMomentConc.Regular

end

section -- GraphTailSupport


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem exp_on_subset_integrable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (unit : ∀ i ω, Y i ω ≤ 1) (t : ℝ) (ht : 0 ≤ t) (S : Finset ι) :
    Integrable (fun ω => Real.exp (t * ∑ i ∈ S, Y i ω)) μ := by
  have hm : Measurable (fun ω => ∑ i ∈ S, Y i ω) :=
    Finset.measurable_sum _ (fun i _ => hY i)
  refine (integrable_const (Real.exp (t * (S.card : ℝ)))).mono'
    (Real.measurable_exp.comp (measurable_const.mul hm)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  calc
    _ ≤ ∑ _i ∈ S,(1 : ℝ) := Finset.sum_le_sum fun i _ => unit i ω
    _ = _ := by simp

theorem exp_on_subset_with_remainder {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (unit : ∀ i ω, Y i ω ≤ 1) (t : ℝ) (ht : 0 ≤ t)
    {T S : Finset ι} (hTS : T ⊆ S) :
    (∫ ω, Real.exp (t * ∑ i ∈ S, Y i ω) ∂μ) ≤
      Real.exp (t * ((S.card : ℝ) - (T.card : ℝ))) *
        ∫ ω, Real.exp (t * ∑ i ∈ T, Y i ω) ∂μ := by
  classical
  have Tcard := Finset.card_le_card hTS
  rw [← integral_const_mul]
  apply integral_mono (exp_on_subset_integrable μ Y hY unit t ht S)
    ((exp_on_subset_integrable μ Y hY unit t ht T).const_mul _)
  intro ω
  change Real.exp (t * ∑ i ∈ S, Y i ω) ≤
    Real.exp (t * ((S.card : ℝ) - (T.card : ℝ))) * Real.exp (t * ∑ i ∈ T, Y i ω)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have missing : (∑ i ∈ S \ T, Y i ω) ≤ ((S.card : ℝ)-(T.card : ℝ)) := by
    calc
      _ ≤ ∑ _i ∈ S \ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => unit i ω
      _ = _ := by simp [Finset.card_sdiff_of_subset hTS,Nat.cast_sub Tcard]
  have sums : (∑ i ∈ S, Y i ω) = (∑ i ∈ S \ T,Y i ω) + ∑ i ∈ T,Y i ω :=
    (Finset.sum_sdiff hTS).symm
  rw [sums,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left missing ht) le_rfl

theorem neighborhood_le_card_mul {m n : ℕ} (P : Fin n → Finset (Fin m))
    (ΔR : ℕ) (hΔR : ∀ i,(P i).card ≤ ΔR) (S : Finset (Fin n)) :
    Lk P S ≤ S.card*ΔR := by
  classical
  unfold Lk
  calc
    _ ≤ ∑ i ∈ S,(P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S,ΔR := Finset.sum_le_sum fun i _ => hΔR i
    _ = _ := by simp [Nat.mul_comm]

theorem retained_subset {m n : ℕ} {P : Fin n → Finset (Fin m)}
    {ΔR r : ℕ} (hΔR : ∀ i,(P i).card ≤ ΔR) {S : Finset (Fin n)}
    (bad : r < Lk P S) :
    ∃ T ⊆ S, T.card = r/ΔR ∧ Lk P T ≤ r := by
  have r_lt := bad.trans_le (neighborhood_le_card_mul P ΔR hΔR S)
  have div := Nat.div_mul_le_self r ΔR
  have card : r/ΔR ≤ S.card := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.mul_le_mul_right ΔR hh.le).trans div)) r_lt
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq card
  exact ⟨T,sub,size,(neighborhood_le_card_mul P ΔR hΔR T).trans (size.symm ▸ div)⟩

end ProdMomentConc.Regular

end

section -- BadEventTail


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem bad_event_tail_checked {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j))
    (r : ℕ)
    (hX : LaconicBarrier.KWiseIndep μ (fun j ω => if X j ω then (1 : ℝ) else 0) r)
    (P : Fin n → Finset (Fin m)) (f : (i : Fin n) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (ΔL ΔR : ℕ) (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrΔR : ΔR ≤ r)
    (α : ℝ) (hp : 0 < p) (hpα : p < α) (hα1 : α < 1)
    (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hd₀ΔL : d₀ ≤ ΔL) (hkn : k ≤ n)
    (hΛ : (kSubsetLaw n k).real {S | d₀ < maxInducedDeg P S} ≤
      Real.exp (-((k : ℝ) * (1 / (d₀ : ℝ) - 1 / (ΔL : ℝ)) * Real.log (α / p))))
    (hL : (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(max 0 (((k : ℝ) / (d₀ : ℝ) - ((r / ΔR : ℕ) : ℝ) / (ΔL : ℝ)) *
        Real.log (α / p))))) :
    μ.real {ω | α * (n : ℝ) ≤ ∑ i, f i (fun j => X j ω)} ≤
      3 * Real.exp (-((k : ℝ) / (d₀ : ℝ)) * LimitedPriceChanges.LowerBound.klBer α p) := by
  classical
  let Y (i : Fin n) (ω : Ω) : ℝ := f i (fun j => X j ω)
  have Ymeas (i : Fin n) : Measurable (Y i) :=
    (Measurable.of_discrete : Measurable (f i)).comp (measurable_pi_iff.mpr fun j => hXm j)
  have unit (i : Fin n) (ω : Ω) : Y i ω ≤ 1 := (hf i _).2
  have dpos : (0 : ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
  have dn : 1 ≤ ΔL := hd₀.trans hd₀ΔL
  have dd : (d₀ : ℝ) ≤ ΔL := by exact_mod_cast hd₀ΔL
  obtain ⟨t,tpos,hopt,branches⟩ := exists_branch_parameter (k := (k : ℝ)) hp hpα hα1 dpos

  let ν := kSubsetLaw n k
  let domain : Set (Finset (Fin n)) := {S | S.card = k}
  have domainNZ : domain.Nonempty := by
    have h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hkn)
    obtain ⟨S,hS⟩ := h
    exact ⟨S,(Finset.mem_powersetCard.mp hS).2⟩
  let : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn (Set.toFinite domain) domainNZ
  have aeDomain : ∀ᵐ S ∂ν, S ∈ domain := by
    rw [ae_iff]
    change uniformOn domain domainᶜ = 0
    rw [uniformOn,cond_apply (MeasurableSet.of_discrete : MeasurableSet domain)]
    simp

  let A : Set (Finset (Fin n)) := {S | d₀ < maxInducedDeg P S}
  let C : Set (Finset (Fin n)) := {S | r < Lk P S}
  let B : ℝ := (1-p+p*Real.exp (t*(d₀ : ℝ))) ^ ((k : ℝ)/(d₀ : ℝ))
  let c₁ : ℝ := ((k : ℝ)/(d₀ : ℝ) - (k : ℝ)/(ΔL : ℝ)) * Real.log (α/p)
  let s : ℕ := r/ΔR
  let c₂ : ℝ := max 0 (((k : ℝ)/(d₀ : ℝ) - (s : ℝ)/(ΔL : ℝ)) * Real.log (α/p))
  have hB : 0 ≤ B := Real.rpow_nonneg (by nlinarith [Real.exp_pos (t*(d₀ : ℝ))]) _
  have pA : ν.real A ≤ Real.exp (-c₁) := by
    have e : (k : ℝ)*(1/(d₀ : ℝ)-1/(ΔL : ℝ))*Real.log (α/p) = c₁ := by
      dsimp [c₁]
      ring
    rw [e] at hΛ
    exact hΛ
  have pC : ν.real C ≤ Real.exp (-c₂) := hL
  have global (T : Finset (Fin n)) (j : Fin m) : (T.filter fun i => j ∈ P i).card ≤ ΔL :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))).trans (hΔL j)
  have local_read (S : Finset (Fin n)) (hs : S ∉ A) (j : Fin m) :
      (S.filter fun i => j ∈ P i).card ≤ d₀ := by
    have no : maxInducedDeg P S ≤ d₀ := Nat.le_of_not_gt hs
    exact (Finset.le_sup (f := fun l => (S.filter fun i => l ∈ P i).card)
      (Finset.mem_univ j)).trans no
  let F (S : Finset (Fin n)) : ENNReal :=
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S,Y i ω)) ∂μ
  have exact_F (S : Finset (Fin n)) :
      F S = ENNReal.ofReal (∫ ω, Real.exp (t * ∑ i ∈ S,Y i ω) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (exp_on_subset_integrable μ Y Ymeas unit t tpos.le S)
      (Filter.Eventually.of_forall fun ω => Real.exp_nonneg _)).symm

  have boundF : ∀ᵐ S ∂ν, F S ≤ ENNReal.ofReal B +
      A.indicator (fun _ => ENNReal.ofReal (B*Real.exp c₁)) S +
      C.indicator (fun _ => ENNReal.ofReal (B*Real.exp c₂)) S := by
    filter_upwards [aeDomain] with S hS
    have size : S.card = k := hS
    by_cases badBudget : S ∈ C
    · obtain ⟨T, hTS, sizeT, fit⟩ := retained_subset (P := P) hΔR badBudget
      have mgf := induced_subset_mgf_le μ X hXm hX P f hf p hmean ΔL dn t tpos T
        (global T) fit
      have hmgf :
          (∫ ω, Real.exp (t * ∑ i ∈ T,Y i ω) ∂μ) ≤
            (1-p+p*Real.exp (t*(ΔL : ℝ))) ^ ((s : ℝ)/(ΔL : ℝ)) := by
        simpa only [Y,s,sizeT] using mgf
      have step :=
        exp_on_subset_with_remainder μ Y Ymeas unit t tpos.le hTS
      rw [size,sizeT] at step
      have main :
          (∫ ω, Real.exp (t * ∑ i ∈ S,Y i ω) ∂μ) ≤ B*Real.exp c₂ := by
        calc
          _ ≤ Real.exp (t * ((k : ℝ)-(s : ℝ))) *
                (1-p+p*Real.exp (t*(ΔL : ℝ))) ^ ((s : ℝ)/(ΔL : ℝ)) :=
            step.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _))
          _ ≤ B * Real.exp (((k : ℝ)/(d₀ : ℝ)-(s : ℝ)/(ΔL : ℝ))*Real.log (α/p)) :=
            branches ΔL s dd (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right _ _)) hB
      rw [exact_F,Set.indicator_of_mem badBudget]
      exact (ENNReal.ofReal_le_ofReal main).trans (le_add_of_nonneg_left zero_le)
    · have fit : Lk P S ≤ r := Nat.le_of_not_gt badBudget
      rw [exact_F,Set.indicator_of_notMem badBudget,add_zero]
      by_cases badDegree : S ∈ A
      · have mgf := induced_subset_mgf_le μ X hXm hX P f hf p hmean ΔL dn t tpos S
          (global S) fit
        have main : (∫ ω, Real.exp (t * ∑ i ∈ S,Y i ω) ∂μ) ≤ B*Real.exp c₁ := by
          have branch := branches ΔL (k : ℝ) dd (by positivity)
          simp only [sub_self,mul_zero,Real.exp_zero,one_mul] at branch
          exact (by simpa only [Y,size] using mgf :
            (∫ ω, Real.exp (t * ∑ i ∈ S,Y i ω) ∂μ) ≤
              (1-p+p*Real.exp (t*(ΔL : ℝ))) ^ ((k : ℝ)/(ΔL : ℝ))).trans branch
        rw [Set.indicator_of_mem badDegree]
        exact (ENNReal.ofReal_le_ofReal main).trans (le_add_of_nonneg_left zero_le)
      · have mgf := induced_subset_mgf_le μ X hXm hX P f hf p hmean d₀ hd₀ t tpos S
          (local_read S badDegree) fit
        rw [Set.indicator_of_notMem badDegree,add_zero]
        apply ENNReal.ofReal_le_ofReal
        simpa only [Y,B,size] using mgf

  have avg := integrate_three_envelopes F A C MeasurableSet.of_discrete
    MeasurableSet.of_discrete B c₁ c₂ hB pA pC boundF
  have lead := community_lemma_2_3 μ Y Ymeas α k hk hkn t tpos
  have final := lead.trans (mul_le_mul_of_nonneg_left avg zero_le)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)] at final
  have product : Real.exp (-(t*α*(k : ℝ))) * (3*B) =
      3 * Real.exp (-((k : ℝ)/(d₀ : ℝ)) * LimitedPriceChanges.LowerBound.klBer α p) := by
    calc
      _ = 3*(Real.exp (-(t*α*(k : ℝ)))*B) := by ring
      _ = _ := by rw [hopt]
  rw [product] at final
  have ans := ENNReal.toReal_mono ENNReal.ofReal_ne_top final
  simpa only [Measure.real,Y,ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.exp
    (-((k : ℝ)/(d₀ : ℝ)) * LimitedPriceChanges.LowerBound.klBer α p))] using ans

end ProdMomentConc.Regular

end

section -- SubsetInclusion


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem desc_factorial_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    (k.descFactorial a : ℝ) / (n.descFactorial a : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have kv : a < k := by omega
    have nv : a < n := kv.trans_le kn
    have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have dp : (0 : ℝ) < ((n-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-a by omega)
    have shrink : ((k-a : ℕ) : ℝ)/((n-a : ℕ) : ℝ) ≤ (k : ℝ)/(n : ℝ) := by
      apply (div_le_div_iff₀ dp np).2
      rw [Nat.cast_sub kv.le,Nat.cast_sub nv.le]
      have h : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast kn
      nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
    simp only [Nat.descFactorial_succ,Nat.cast_mul]
    rw [mul_div_mul_comm,pow_succ']
    exact mul_le_mul shrink (ih (by omega)) (by positivity) (by positivity)

theorem choose_remainder_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  have na : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (ak.trans kn)).ne'
  have nk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos kn).ne'
  have fac : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have divs : ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) =
      (k.choose a : ℝ) / (n.choose a : ℝ) := by
    apply (div_eq_div_iff nk na).2
    exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.choose_mul (n := n) ak).symm.trans (Nat.mul_comm _ _))
  rw [divs]
  have h := desc_factorial_ratio_le_pow n k a ak kn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ fac] at h
  exact h

/-- Containing a prescribed t-subset under uniform sampling is no likelier
than the product of the t marginal inclusion probabilities. -/
theorem subset_inclusion_probability_le (n k : ℕ) (kn : k ≤ n) (T : Finset (Fin n)) :
    (kSubsetLaw n k).real {S | T ⊆ S} ≤ ((k : ℝ)/(n : ℝ))^T.card := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  let A := U.powersetCard k
  let E := Finset.univ.filter fun S : Finset (Fin n) => T ⊆ S
  have coeA : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,U,Finset.mem_powersetCard]
  have coeE : {S : Finset (Fin n) | T ⊆ S} = (E : Set (Finset (Fin n))) := by
    ext S
    simp [E]
  have inter : A ∩ E = A.filter (T ⊆ ·) := by
    ext S
    simp [E]
  rw [kSubsetLaw,coeA,coeE,Measure.real,uniformOn_apply_finset,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,inter]
  by_cases ct : T.card ≤ k
  · have eq := Finset.card_filter_powersetCard_subset T U k (Finset.subset_univ T) ct
    change (↑(A.filter (T ⊆ ·)).card : ℝ) / (A.card : ℝ) ≤ _
    rw [eq]
    simpa only [A,U,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      using choose_remainder_ratio_le_pow n k T.card ct kn
  · have none : A.filter (T ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨inA,sub⟩ := Finset.mem_filter.mp hS
      have size := (Finset.mem_powersetCard.mp inA).2
      exact ct (size ▸ Finset.card_le_card sub)
    rw [none]
    simpa only [Finset.card_empty,Nat.cast_zero,zero_div] using
      (show (0 : ℝ) ≤ ((k : ℝ)/(n : ℝ))^T.card by positivity)

end ProdMomentConc.Regular

end

section -- DegreeUnion


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem edge_count_by_left {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    (∑ j : Fin m, (Finset.univ.filter (fun i => j ∈ P i)).card) = edgeCount P := by
  classical
  have total (i : Fin n) : (∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0) = (P i).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n, if j ∈ P i then (1 : ℕ) else 0 := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [total,edgeCount]

theorem degree_union_bound {m n : ℕ} (P : Fin n → Finset (Fin m))
    (k d : ℕ) (kn : k ≤ n) :
    (kSubsetLaw n k).real {S | d < maxInducedDeg P S} ≤
      ∑ j : Fin m, (((Finset.univ.filter (fun i => j ∈ P i)).card.choose (d+1) : ℕ) : ℝ) *
        ((k : ℝ)/(n : ℝ))^(d+1) := by
  classical
  let U : Set (Finset (Fin n)) := {S | S.card = k}
  have domainNZ : U.Nonempty := by
    have h : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using kn)
    obtain ⟨S,hS⟩ := h
    exact ⟨S,(Finset.mem_powersetCard.mp hS).2⟩
  let ν := kSubsetLaw n k
  let : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn (Set.toFinite U) domainNZ
  let N (j : Fin m) := Finset.univ.filter (fun i => j ∈ P i)
  let A (T : Finset (Fin n)) : Set (Finset (Fin n)) := {S | T ⊆ S}
  let B (j : Fin m) : Set (Finset (Fin n)) := ⋃ T ∈ (N j).powersetCard (d+1), A T
  have exhibit : {S : Finset (Fin n) | d < maxInducedDeg P S} ⊆ ⋃ j, B j := by
    intro S bad
    change d < Finset.univ.sup (fun j : Fin m => (S.filter fun i => j ∈ P i).card) at bad
    obtain ⟨j,_,hj⟩ := Finset.lt_sup_iff.mp bad
    obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hj)
    have inN : T ⊆ N j := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (sub hi)).2⟩
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨T,?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨inN,sz⟩,?_⟩
    exact sub.trans (Finset.filter_subset _ _)
  have one (j : Fin m) :
      ν.real (B j) ≤ ((N j).card.choose (d+1) : ℝ) * ((k : ℝ)/(n : ℝ))^(d+1) := by
    calc
      _ ≤ ∑ T ∈ (N j).powersetCard (d+1), ν.real (A T) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ (N j).powersetCard (d+1), ((k : ℝ)/(n : ℝ))^(d+1) := by
        apply Finset.sum_le_sum
        intro T hT
        have h := subset_inclusion_probability_le n k kn T
        rw [(Finset.mem_powersetCard.mp hT).2] at h
        exact h
      _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul]
  calc
    _ ≤ ν.real (⋃ j, B j) := measureReal_mono exhibit
    _ ≤ ∑ j,ν.real (B j) := measureReal_iUnion_fintype_le B
    _ ≤ _ := Finset.sum_le_sum fun j _ => one j

theorem degree_exponential_bound {n k d E ΔL : ℕ}
    (np : 0 < n) (kp : 0 < k) (Δpos : 0 < ΔL) (ep : 0 < E) :
    (((ΔL : ℝ)^d / ((d+1).factorial : ℝ)) * (E : ℝ)) *
        ((k : ℝ)/(n : ℝ))^(d+1) =
      Real.exp (-(((d : ℝ)+1) * Real.log ((n : ℝ)/((k : ℝ)*(ΔL : ℝ)))
        + Real.log ((d+1).factorial : ℝ) - Real.log ((E : ℝ)/(ΔL : ℝ)))) := by
  let x : ℝ := (n : ℝ)/((k : ℝ)*(ΔL : ℝ))
  let b : ℝ := (E : ℝ)/(ΔL : ℝ)
  have npos : (0 : ℝ) < n := by exact_mod_cast np
  have kpos : (0 : ℝ) < k := by exact_mod_cast kp
  have dpos : (0 : ℝ) < ΔL := by exact_mod_cast Δpos
  have facpos : (0 : ℝ) < ((d+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d+1)
  have xpos : 0 < x := by dsimp [x]; positivity
  have bpos : 0 < b := div_pos (by exact_mod_cast ep) dpos
  have hcast : ((d : ℝ)+1) = ((d+1 : ℕ) : ℝ) := by push_cast; rfl
  change _ = Real.exp (-(((d : ℝ)+1) * Real.log x +
    Real.log ((d+1).factorial : ℝ) - Real.log b))
  rw [hcast,neg_sub,Real.exp_sub,Real.exp_log bpos,Real.exp_add,Real.exp_nat_mul,
      Real.exp_log xpos,Real.exp_log facpos]
  dsimp [b,x]
  simp only [div_pow,mul_pow]
  rw [pow_succ (ΔL : ℝ)]
  field_simp [npos.ne',kpos.ne',dpos.ne',facpos.ne']
  <;> ring

theorem degree_tail_checked {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔL : ℕ)
    (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hused : ∀ j, ∃ i, j ∈ P i) (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (kSubsetLaw n k).real {S | d₀ < maxInducedDeg P S} ≤
      Real.exp (-(((d₀ : ℝ) + 1) * Real.log ((n : ℝ) / ((k : ℝ) * (ΔL : ℝ)))
        + Real.log ((d₀ + 1).factorial : ℝ) - Real.log (dL P * (m : ℝ) / (ΔL : ℝ)))) := by
  classical
  by_cases mm : m = 0
  · subst m
    have empty : {S : Finset (Fin n) | d₀ < maxInducedDeg P S} = ∅ := by
      ext S
      simp [maxInducedDeg]
    rw [empty]
    simpa using (Real.exp_nonneg (-(((d₀ : ℝ)+1) * Real.log
      ((n : ℝ)/((k : ℝ)*(ΔL : ℝ))) + Real.log ((d₀+1).factorial : ℝ) -
        Real.log (dL P*(0 : ℝ)/(ΔL : ℝ)))))
  let j₀ : Fin m := ⟨0,Nat.pos_of_ne_zero mm⟩
  obtain ⟨i₀,hij⟩ := hused j₀
  have np : 0 < n := by omega
  have kp : 0 < k := by omega
  have Δpos : 0 < ΔL :=
    (Finset.card_pos.mpr ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩).trans_le (hΔL j₀)
  have ep : 0 < edgeCount P := by
    exact (Finset.card_pos.mpr ⟨j₀,hij⟩).trans_le
      (Finset.single_le_sum (f := fun i => (P i).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i₀))
  let N (j : Fin m) := (Finset.univ.filter (fun i => j ∈ P i)).card
  let z : ℝ := ((k : ℝ)/(n : ℝ))^(d₀+1)
  let c : ℝ := (ΔL : ℝ)^d₀ / ((d₀+1).factorial : ℝ)
  have b (j : Fin m) : (N j).choose (d₀+1) ≤ c*(N j : ℝ) := by
    have power : (N j : ℝ)^d₀ ≤ (ΔL : ℝ)^d₀ := by
      exact_mod_cast Nat.pow_le_pow_left (hΔL j) d₀
    calc
      _ ≤ (N j : ℝ)^(d₀+1) / ((d₀+1).factorial : ℝ) := Nat.choose_le_pow_div _ _
      _ = ((N j : ℝ)^d₀ / ((d₀+1).factorial : ℝ)) * (N j : ℝ) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right power (by positivity))
        (by positivity)
  have counts : (∑ j : Fin m, (N j : ℝ)) = (edgeCount P : ℝ) := by
    exact_mod_cast edge_count_by_left P
  have dLP : dL P * (m : ℝ) = (edgeCount P : ℝ) := by
    simpa only [dL] using div_mul_cancel₀ (edgeCount P : ℝ) (by exact_mod_cast mm)
  rw [dLP]
  calc
    _ ≤ ∑ j : Fin m, ((N j).choose (d₀+1) : ℝ) * z := degree_union_bound P k d₀ hkn
    _ ≤ ∑ j : Fin m, c*(N j : ℝ)*z :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (b j) (by positivity)
    _ = c*(edgeCount P : ℝ)*z := by rw [← Finset.sum_mul,← Finset.mul_sum,counts]
    _ = _ := degree_exponential_bound np kp Δpos ep

end ProdMomentConc.Regular

end

section -- RootBridge


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

def NeighborhoodEstimate : Prop :=
  ∀ {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i) (r k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)),
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P)))))

theorem theorem_3_5_from_neighborhood (estimate : NeighborhoodEstimate) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j))
    (r : ℕ)
    (hX : LaconicBarrier.KWiseIndep μ (fun j ω => if X j ω then (1 : ℝ) else 0) r)
    (P : Fin n → Finset (Fin m)) (f : (i : Fin n) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (ΔL ΔR : ℕ) (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrΔR : ΔR ≤ r)
    (α : ℝ) (hp : 0 < p) (hpα : p < α) (hα1 : α < 1)
    (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hd₀ΔL : d₀ ≤ ΔL) (hkn : k ≤ n)
    (hdRk : dR P * (k : ℝ) < (r : ℝ))
    (h8 : d₀ < ΔL →
      (k : ℝ) * (1 / (d₀ : ℝ) - 1 / (ΔL : ℝ)) * Real.log (α / p) ≤
        ((d₀ : ℝ) + 1) * Real.log ((n : ℝ) / ((k : ℝ) * (ΔL : ℝ)))
          + Real.log ((d₀ + 1).factorial : ℝ) - Real.log (dL P * (m : ℝ) / (ΔL : ℝ)))
    (h9 : ((k : ℝ) / (d₀ : ℝ) - ((r / ΔR : ℕ) : ℝ) / (ΔL : ℝ)) * Real.log (α / p) ≤
      ((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P)))) :
    μ.real {ω | α * (n : ℝ) ≤ ∑ i, f i (fun j => X j ω)} ≤
      3 * Real.exp (-((k : ℝ) / (d₀ : ℝ)) * LimitedPriceChanges.LowerBound.klBer α p) := by
  classical
  have enoughDegree :
      (kSubsetLaw n k).real {S | d₀ < maxInducedDeg P S} ≤
        Real.exp (-((k : ℝ)*(1/(d₀ : ℝ)-1/(ΔL : ℝ))*Real.log (α/p))) := by
    by_cases lt : d₀ < ΔL
    · exact (degree_tail_checked P ΔL hΔL hused d₀ k hd₀ hk hkn).trans
        (Real.exp_le_exp.mpr (neg_le_neg (h8 lt)))
    · have same : d₀ = ΔL := le_antisymm hd₀ΔL (Nat.le_of_not_gt lt)
      have max_bound (S : Finset (Fin n)) : maxInducedDeg P S ≤ ΔL := by
        unfold maxInducedDeg
        apply Finset.sup_le
        intro j _
        exact (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (hΔL j)
      have empty : {S : Finset (Fin n) | d₀ < maxInducedDeg P S} = ∅ := by
        ext S
        simp [same,not_lt_of_ge (max_bound S)]
      rw [empty]
      simp [same]
  have nonnegative :
      0 ≤ ((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P))) := by
    apply mul_nonneg (sq_nonneg _)
    exact (show (0 : ℝ) ≤ 1 / (2 * (k : ℝ) * (ΔR : ℝ)^2) by positivity).trans (le_max_left _ _)
  have enoughLength :
      (kSubsetLaw n k).real {S | r < Lk P S} ≤
        Real.exp (-(max 0 (((k : ℝ)/(d₀ : ℝ)-((r/ΔR : ℕ) : ℝ)/(ΔL : ℝ)) *
          Real.log (α/p)))) :=
    (estimate P ΔR hΔR hused r k hk hkn hdRk).trans
      (Real.exp_le_exp.mpr (neg_le_neg (max_le nonnegative h9)))
  exact bad_event_tail_checked μ X hXm r hX P f hf p hmean ΔL ΔR hΔL hΔR hused
    hr1 hrm hrΔR α hp hpα hα1 d₀ k hd₀ hk hd₀ΔL hkn enoughDegree enoughLength

end ProdMomentConc.Regular

end

section -- TailAlgebra


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem poisson_parameter {a b K : ℝ} (hb : 0 < b) (hba : b < a) (haK : a ≤ K) :
    ∃ x : ℝ, 0 ≤ x ∧ b * (Real.exp x - 1) - x*a ≤ -((a-b)^2/(2*K)) := by
  have ha : 0 < a := hb.trans hba
  have hsum : 0 < a+b := by positivity
  have hK : 0 < K := ha.trans_le haK
  let x := 2*(a-b)/(a+b)
  have hxn : 0 ≤ x := div_nonneg (by linarith) hsum.le
  have hxt : x < 2 := (div_lt_iff₀ hsum).2 (by linarith)
  have ration : (2+x)/(2-x) = a/b := by
    have h : 2-x ≠ 0 := by linarith
    apply (div_eq_div_iff h hb.ne').2
    dsimp [x]
    field_simp
    <;> ring
  refine ⟨x,hxn,?_⟩
  calc
    _ ≤ b*(a/b-1)-x*a := by
      have h := Real.exp_le_two_add_div_two_sub hxn hxt
      rw [ration] at h
      linarith [mul_le_mul_of_nonneg_left h hb.le]
    _ = -((a-b)^2/(a+b)) := by
      dsimp [x]
      field_simp
      <;> ring
    _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hsum (by linarith))

theorem poisson_scaled {r mean K D : ℝ} (hmean : 0 < mean) (hr : mean < r)
    (hD : 0 < D) (hrK : r ≤ K*D) :
    ∃ t : ℝ, 0 ≤ t ∧ mean/D*(Real.exp (t*D)-1)-t*r ≤
      -((r-mean)^2/(2*K*D^2)) := by
  obtain ⟨x,hx,h⟩ := poisson_parameter (div_pos hmean hD)
    (div_lt_div_of_pos_right hr hD) ((div_le_iff₀ hD).2 hrK)
  refine ⟨x/D, div_nonneg hx hD.le,?_⟩
  rw [div_mul_cancel₀ x hD.ne',show x/D*r=x*(r/D) by ring]
  have eq : ((r/D-mean/D)^2/(2*K)) = (r-mean)^2/(2*K*D^2) := by
    have hK : 0 < K := by
      apply pos_of_mul_pos_left (hmean.trans (hr.trans_le hrK)) hD.le
    field_simp
    <;> ring
  rwa [eq] at h

theorem analytic_bernoulli (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : ℝ) :
    1+p*(Real.exp x-1) ≤ Real.exp (x*p+x^2/8) := by
  let q : Set.Icc (0:ℝ) 1 := ⟨p,p0,p1⟩
  let ν := bernoulliMeasure (1:ℝ) 0 q
  have b : ∀ᵐ w ∂ν, w ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by norm_num) (by norm_num)
  have mean : (∫ w : ℝ, w ∂ν) = p := by
    simp [ν,q,integral_bernoulliMeasure]
  have hh := (hasSubgaussianMGF_of_mem_Icc (μ:=ν) (X:=fun w : ℝ => w)
    measurable_id.aemeasurable b).mgf_le x
  change (∫ w : ℝ, Real.exp (x*(w-(∫ z : ℝ, z ∂ν))) ∂ν) ≤ _ at hh
  rw [mean] at hh
  have hmain : p*Real.exp (x*(1-p))+(1-p)*Real.exp (x*(0-p)) ≤ Real.exp (x^2/8) := by
    change (∫ w : ℝ, Real.exp (x*(w-p)) ∂(bernoulliMeasure (1:ℝ) 0 q)) ≤ _ at hh
    rw [integral_bernoulliMeasure] at hh
    convert hh using 1 <;> simp [q, NNReal.smul_def, smul_eq_mul] <;> ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-x*p))
  rw [← Real.exp_add]
  have e1 : Real.exp (x*(1-p)) = Real.exp (-x*p)*Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e0 : Real.exp (x*(0-p)) = Real.exp (-x*p) := by congr 1; ring
  have er : -x*p+(x*p+x^2/8)=x^2/8 := by ring
  rw [er]
  rw [e1,e0] at hmain
  calc
    _ = p*(Real.exp (-x*p)*Real.exp x)+(1-p)*Real.exp (-x*p) := by ring
    _ ≤ _ := hmain

theorem subset_law_probability (n k : ℕ) (kn : k ≤ n) :
    IsProbabilityMeasure (kSubsetLaw n k) := by
  classical
  unfold kSubsetLaw
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have eq : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  rw [eq]
  apply isProbabilityMeasure_uniformOn A.finite_toSet
  apply Finset.card_pos.mp
  simpa [A,Finset.card_powersetCard] using Nat.choose_pos kn

theorem neighborhood_degree_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) (S : Finset (Fin n)) :
    Lk P S ≤ ∑ i ∈ S, (P i).card := by
  classical
  unfold Lk
  exact Finset.card_biUnion_le

theorem neighborhood_event_zero {m n k r D : ℕ} (P : Fin n → Finset (Fin m))
    (hD : ∀ i, (P i).card ≤ D) (hr : k*D ≤ r) :
    (kSubsetLaw n k).real {S | r < Lk P S} = 0 := by
  classical
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let event : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => r < Lk P S)
  have law : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  have event_eq : {S : Finset (Fin n) | r < Lk P S} = (event : Set (Finset (Fin n))) := by
    ext S
    simp [event]
  have empty : A ∩ event = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hA,hevent⟩ := Finset.mem_inter.mp hs
    have hsize := (Finset.mem_powersetCard.mp hA).2
    have he := (Finset.mem_filter.mp hevent).2
    have width : (∑ i ∈ S,(P i).card) ≤ k*D := by
      calc
        _ ≤ ∑ _i ∈ S,D := Finset.sum_le_sum (fun i _ => hD i)
        _ = _ := by simp [hsize,Nat.mul_comm]
    exact (not_lt_of_ge (((neighborhood_degree_sum P S).trans width).trans hr)) he
  rw [kSubsetLaw,law,event_eq,Measure.real,uniformOn_apply_finset,empty]
  simp

end ProdMomentConc.Regular

end

section -- FractionalGraphPrep


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

def dependencyNeighbors {m n : ℕ} (P : Fin n → Finset (Fin m)) (j : Fin m) :
    Finset (Fin n) := Finset.univ.filter (fun i => j ∈ P i)

noncomputable def neighborHit {m n : ℕ} (P : Fin n → Finset (Fin m))
    (j : Fin m) (S : Finset (Fin n)) : ℝ := by
  classical
  exact if ∃ i ∈ dependencyNeighbors P j, i ∈ S then 1 else 0

noncomputable def neighborCenter {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ)
    (j : Fin m) : ℝ := min 1 (((k:ℝ)/n)*(dependencyNeighbors P j).card)

theorem neighborhood_stable_disjoint {m n : ℕ} (P : Fin n → Finset (Fin m))
    {J : Finset (Fin m)} (stable : Fractional.Stable (auxGraph P) J) :
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (dependencyNeighbors P j) (dependencyNeighbors P l) := by
  classical
  intro j hj l hl different
  apply Finset.disjoint_left.mpr
  intro i hij hil
  exact stable j hj l hl
    ⟨different, i, (Finset.mem_filter.mp hij).2, (Finset.mem_filter.mp hil).2⟩

theorem sum_hits_eq_neighborhood {m n : ℕ} (P : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) : (∑ j, neighborHit P j S) = (Lk P S:ℝ) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (fun j => ∃ i ∈ dependencyNeighbors P j, i ∈ S)
  have hF : F = S.biUnion P := by
    ext j
    simp only [F,dependencyNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,his⟩
      exact ⟨i,his,hi⟩
    · rintro ⟨i,his,hi⟩
      exact ⟨i,hi,his⟩
  have hx : (∑ j, neighborHit P j S) = ∑ _j ∈ F, (1:ℝ) := by
    rw [show F = Finset.univ.filter _ from rfl, Finset.sum_filter]
    rfl
  rw [hx,hF,Lk]
  simp

private theorem incident_card_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    (∑ j, (dependencyNeighbors P j).card) = edgeCount P := by
  classical
  have total (i : Fin n) : (∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0) = (P i).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n, if j ∈ P i then (1 : ℕ) else 0 := by
      simp only [dependencyNeighbors,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [total,edgeCount]

theorem sum_clipped_centers_le {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ) :
    (∑ j, neighborCenter P k j) ≤ dR P*(k:ℝ) := by
  calc
    _ ≤ ∑ j, ((k:ℝ)/n)*((dependencyNeighbors P j).card:ℝ) :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = ((k:ℝ)/n)*((edgeCount P:ℕ):ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, incident_card_sum]
    _ = _ := by unfold dR; ring

end ProdMomentConc.Regular

end

section -- FractionalMoment


open scoped BigOperators
open MeasureTheory
open OAI.LinearListHadwiger

namespace ProdMomentConc

private theorem fractionalCover_cost_one_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {w : Finset V → ℝ} (hw : Fractional.Cover G w) :
    1 ≤ Fractional.cost w := by
  let x : V := Classical.choice inferInstance
  apply (hw.2.2 x).trans
  apply Finset.sum_le_sum
  intro C _
  split <;> simp [hw.1]

private theorem fractionalCover_singletons {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fractional.Cover G Fractional.singletonWeights := by
  classical
  have hw (C : Finset V) : 0 ≤ Fractional.singletonWeights C := by
    unfold Fractional.singletonWeights
    apply Finset.sum_nonneg
    intro x _
    split <;> norm_num
  refine ⟨hw, ?_, ?_⟩
  · intro C hC
    unfold Fractional.singletonWeights
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    intro h
    exact hC (h ▸ Fractional.stable_singleton G x)
  · intro x
    have hs : Fractional.singletonWeights ({x} : Finset V) = 1 := by
      simp [Fractional.singletonWeights, Finset.singleton_inj]
    calc
      1 = (if x ∈ ({x} : Finset V) then Fractional.singletonWeights {x} else 0) := by simp [hs]
      _ ≤ ∑ C : Finset V, if x ∈ C then Fractional.singletonWeights C else 0 := by
        apply Finset.single_le_sum (f := fun C : Finset V =>
          if x ∈ C then Fractional.singletonWeights C else 0) _ (Finset.mem_univ {x})
        intro C _
        split <;> simp [hw]

private theorem tail_of_cover {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) (w : Finset V → ℝ) (hw : Fractional.Cover G w) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.cost w * (Fintype.card V : ℝ)))) := by
  classical
  let W := Fractional.cost w
  let M : ℝ := Fintype.card V
  let Q := W * M
  have hW : 0 < W := zero_lt_one.trans_le (fractionalCover_cost_one_le hw)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : 0 < Q := mul_pos hW hM
  let tilt := 4 * t / Q
  have htilt : 0 < tilt := div_pos (mul_pos (by norm_num) ht) hQ
  let D := tilt^2 * Q / 8
  let d (x : V) := ∑ C : Finset V, if x ∈ C then w C else 0
  have hd (x : V) : 1 ≤ d x := hw.2.2 x
  have hdpos (x : V) : 0 < d x := zero_lt_one.trans_le (hd x)
  let p (C : Finset V) := w C / W
  have hp (C : Finset V) : 0 ≤ p C := div_nonneg (hw.1 C) hW.le
  have hpSum : ∑ C, p C = 1 := by
    rw [show (∑ C, p C) = W / W by simp [p, ← Finset.sum_div, W, Fractional.cost],
      div_self hW.ne']
  let q (x : V) := tilt * W / d x
  have hq (x : V) : 0 ≤ q x := div_nonneg (mul_nonneg htilt.le hW.le) (hdpos x).le
  have hdq (x : V) : d x * q x = tilt * W := by
    rw [mul_comm, div_mul_cancel₀ _ (hdpos x).ne']
  let X (ω : Ω) := ∑ x, (Z x ω - a x)
  let A (C : Finset V) (ω : Ω) := ∑ x ∈ C, q x * (Z x ω - a x)
  let B (C : Finset V) := ∑ x ∈ C, (q x)^2
  let F (C : Finset V) (ω : Ω) := A C ω - B C / 8
  have hswap (u : V → ℝ) :
      (∑ C : Finset V, p C * ∑ x ∈ C, u x) = (∑ x, d x * u x) / W := by
    simp only [p, div_mul_eq_mul_div₀, ← Finset.sum_div]
    congr 1
    calc
      _ = ∑ C : Finset V, ∑ x : V, if x ∈ C then w C * u x else 0 := by
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp only [d, Finset.sum_mul, ite_mul, zero_mul]
  have hA (ω : Ω) : (∑ C, p C * A C ω) = tilt * X ω := by
    rw [hswap]
    simp only [← mul_assoc, hdq, ← Finset.mul_sum]
    change tilt * W * X ω / W = tilt * X ω
    rw [show tilt * W * X ω = (tilt * X ω) * W by ring, mul_div_cancel_right₀ _ hW.ne']
  have hB : (∑ C, p C * B C) ≤ tilt^2 * Q := by
    rw [hswap, div_le_iff₀ hW]
    calc
      _ ≤ ∑ _x : V, (tilt * W)^2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [pow_two, ← mul_assoc, hdq, pow_two]
        exact mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg htilt.le hW.le) (hd x))
          (mul_nonneg htilt.le hW.le)
      _ = _ := by simp [nsmul_eq_mul, Q, M]; ring
  have hJensen (ω : Ω) :
      Real.exp (tilt * X ω - D) ≤ ∑ C, p C * Real.exp (F C ω) := by
    have hle : tilt * X ω - D ≤ ∑ C, p C * F C ω := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, hA]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hB (by norm_num)) _
    refine (Real.exp_le_exp.mpr hle).trans ?_
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (w := p) (p := fun C => F C ω) (fun C _ => hp C) hpSum
      (fun _ _ => Set.mem_univ _)
  have hnorm (C : Finset V) (hC : Fractional.Stable G C) :
      (∫ ω, Real.exp (F C ω) ∂μ) ≤ 1 := by
    calc
      _ = Real.exp (-(B C / 8)) * ∫ ω, Real.exp (A C ω) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        change Real.exp (F C ω) = Real.exp (-(B C / 8)) * Real.exp (A C ω)
        rw [← Real.exp_add]
        simp [F, sub_eq_add_neg, add_comm]
      _ ≤ Real.exp (-(B C / 8)) * Real.exp (B C / 8) :=
        mul_le_mul_of_nonneg_left (hClass C hC q hq) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hI : (∫ ω, Real.exp (tilt * X ω - D) ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ ω, ∑ C, p C * Real.exp (F C ω) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hJensen
      _ = ∑ C, p C * ∫ ω, Real.exp (F C ω) ∂μ := by
        rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
        simp only [integral_const_mul]
      _ ≤ ∑ C, p C := by
        apply Finset.sum_le_sum
        intro C _
        by_cases hC : Fractional.Stable G C
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm C hC) (hp C)
        · simp [p, hw.2.1 C hC]
      _ = 1 := hpSum
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hevent : event = {ω | Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)} := by
    ext ω
    change (∑ x, a x) + t ≤ (∑ x, Z x ω) ↔
      Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)
    rw [Real.exp_le_exp, sub_le_sub_iff_right, mul_le_mul_iff_right₀ htilt]
    dsimp only [X]
    rw [Finset.sum_sub_distrib, le_sub_iff_add_le, add_comm t]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => Real.exp (tilt * X ω - D))
    (ae_of_all _ fun _ => (Real.exp_pos _).le) Integrable.of_finite (Real.exp (tilt * t - D))
  rw [← hevent] at hMarkov
  change μ.real event ≤ Real.exp (-(2 * t^2 / Q))
  calc
    _ ≤ 1 / Real.exp (tilt * t - D) := (le_div_iff₀ (Real.exp_pos _)).mpr (by
      simpa only [mul_comm] using hMarkov.trans hI)
    _ = Real.exp (-(2 * t^2 / Q)) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [D, tilt]
      field_simp [hQ.ne']
      ring

/-- A fractional stable cover turns one-sided class moment bounds into a global tail estimate. -/
theorem fractionalMoment_tail {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.number G * (Fintype.card V : ℝ)))) := by
  let costs : Set ℝ := {c | ∃ w, Fractional.Cover G w ∧ Fractional.cost w = c}
  have hne : costs.Nonempty :=
    ⟨_, Fractional.singletonWeights, fractionalCover_singletons G, rfl⟩
  have hlower : ∀ c ∈ costs, 1 ≤ c := by
    rintro c ⟨w, hw, rfl⟩
    exact fractionalCover_cost_one_le hw
  have hχ : 1 ≤ Fractional.number G := le_csInf hne hlower
  have hdenom : Fractional.number G * (Fintype.card V : ℝ) ≠ 0 :=
    (mul_pos (zero_lt_one.trans_le hχ) (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  let f (c : ℝ) := Real.exp (-(2 * t^2 / (c * (Fintype.card V : ℝ))))
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hclosed : f '' costs ⊆ Set.Ici (μ.real event) := by
    rintro _ ⟨c, ⟨w, hw, rfl⟩, rfl⟩
    exact tail_of_cover μ G Z a hClass t ht w hw
  have hcont : ContinuousAt f (Fractional.number G) :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div (continuousAt_id.mul continuousAt_const) hdenom).neg)
  exact closure_minimal hclosed isClosed_Ici (mem_closure_image hcont
    (csInf_mem_closure hne ⟨1, hlower⟩))

#print axioms fractionalMoment_tail
end ProdMomentConc

end

section -- JointHits


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Regular

theorem kSubsetLaw_isProbabilityMeasure (n k : ℕ) (kn : k ≤ n) :
    IsProbabilityMeasure (kSubsetLaw n k) := by
  classical
  unfold kSubsetLaw
  apply isProbabilityMeasure_uniformOn (Set.toFinite _)
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using kn)
  exact ⟨S, (Finset.mem_powersetCard.mp hS).2⟩

/-- For disjoint neighborhoods, every joint hit supplies a tuple of distinct
witnesses in the sample. Sum the fixed-set inclusion bound over these tuples. -/
theorem joint_hit_probability_le_raw (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l)) :
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
      ∏ j ∈ J, ((k : ℝ) / (n : ℝ)) * (N j).card := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let Witness := (j : J) → N j.val
  have distinct (f : Witness) : Function.Injective (fun j : J => (f j).val) := by
    intro j l eq
    change (f j).val = (f l).val at eq
    by_contra hne
    have hne' : j.val ≠ l.val := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj j.val j.property l.val l.property hne')
      (f j).property (by rw [eq]; exact (f l).property)
  let T (f : Witness) : Finset (Fin n) :=
    Finset.univ.map ⟨fun j : J => (f j).val, distinct f⟩
  have cards (f : Witness) : (T f).card = J.card := by
    simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  let E (f : Witness) : Set (Finset (Fin n)) := {S | T f ⊆ S}
  have cover : {S : Finset (Fin n) | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ⊆ ⋃ f, E f := by
    intro S hS
    have h' (j : J) : ∃ i ∈ N j.val, i ∈ S := hS j.val j.property
    choose w hwN hwS using h'
    let f : Witness := fun j => ⟨w j, hwN j⟩
    apply Set.mem_iUnion.mpr
    refine ⟨f, ?_⟩
    change T f ⊆ S
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hwS j
  calc
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
        (kSubsetLaw n k).real (⋃ f, E f) := measureReal_mono cover
    _ ≤ ∑ f, (kSubsetLaw n k).real (E f) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Witness, ((k : ℝ) / (n : ℝ)) ^ J.card := by
      apply Finset.sum_le_sum
      intro f _
      change (kSubsetLaw n k).real {S | T f ⊆ S} ≤ _
      rw [← cards f]
      exact subset_inclusion_probability_le n k kn (T f)
    _ = (∏ j ∈ J, ((N j).card : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ J.card := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      change (Fintype.card ((j : J) → N j.val) : ℝ) * _ = _
      simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
      rw [Finset.prod_coe_sort J (fun j => ((N j).card : ℝ))]
    _ = ∏ j ∈ J, ((k : ℝ) / (n : ℝ)) * (N j).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- Saturated marginal bounds contribute a factor of one, so their hit
conditions can be dropped before the witness count. -/
theorem joint_hit_probability_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l)) :
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
      ∏ j ∈ J, min 1 (((k : ℝ) / (n : ℝ)) * (N j).card) := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let q (j : ι) : ℝ := ((k : ℝ) / (n : ℝ)) * (N j).card
  let J' := J.filter (fun j => q j < 1)
  have sub : J' ⊆ J := Finset.filter_subset _ _
  have cap : (∏ j ∈ J', q j) = ∏ j ∈ J, min 1 (q j) := by
    calc
      (∏ j ∈ J', q j) = ∏ j ∈ J', min 1 (q j) := by
        apply Finset.prod_congr rfl
        intro j hj
        exact (min_eq_right (Finset.mem_filter.mp hj).2.le).symm
      _ = _ := by
        apply Finset.prod_subset sub
        intro j hj hnot
        exact min_eq_left (le_of_not_gt fun hlt => hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩))
  calc
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
        (kSubsetLaw n k).real {S | ∀ j ∈ J', ∃ i ∈ N j, i ∈ S} := by
      exact measureReal_mono (by
        intro S hS j hj
        exact hS j (sub hj)) (measure_ne_top _ _)
    _ ≤ ∏ j ∈ J', q j :=
      joint_hit_probability_le_raw n k kn J' N
        (fun j hj l hl hne => hdisj j (sub hj) l (sub hl) hne)
    _ = _ := cap

#print axioms joint_hit_probability_le

end ProdMomentConc.Regular

end

section -- ClassMoment


open MeasureTheory
open scoped BigOperators

namespace ProdMomentConc.Regular

private def hit {ι : Type*} {n : ℕ}
    (N : ι → Finset (Fin n)) (j : ι) (S : Finset (Fin n)) : ℝ :=
  if ∃ i ∈ N j, i ∈ S then 1 else 0

/-- Expand the class moment over subsets of hit vertices. Disjointness bounds
each joint hit by the corresponding product of capped marginal bounds. -/
private theorem uncentered_class_moment_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l))
    (t : ι → ℝ) (ht : ∀ j ∈ J, 0 ≤ t j) :
    (∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k)) ≤
      ∏ j ∈ J, (1 + min 1 (((k : ℝ) / (n : ℝ)) * (N j).card) * (Real.exp (t j) - 1)) := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let a (j : ι) : ℝ := min 1 (((k : ℝ) / (n : ℝ)) * (N j).card)
  let g (j : ι) : ℝ := Real.exp (t j) - 1
  let A (T : Finset ι) : Set (Finset (Fin n)) := {S | ∀ j ∈ T, ∃ i ∈ N j, i ∈ S}
  let c (T : Finset ι) : ℝ := ∏ j ∈ T, g j
  let F (T : Finset ι) : Finset (Fin n) → ℝ :=
    (A T).indicator fun _ => c T
  have expand (S : Finset (Fin n)) :
      Real.exp (∑ j ∈ J, t j * hit N j S) = ∑ T ∈ J.powerset, F T S := by
    calc
      _ = ∏ j ∈ J, (1 + if ∃ i ∈ N j, i ∈ S then g j else 0) := by
        rw [Real.exp_sum]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : ∃ i ∈ N j, i ∈ S
        · simp [hit, g, hj]
        · simp [hit, hj]
      _ = ∑ T ∈ J.powerset, ∏ j ∈ T, if ∃ i ∈ N j, i ∈ S then g j else 0 :=
        Finset.prod_one_add _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hA : S ∈ A T
        · rw [show F T S = c T from Set.indicator_of_mem hA _]
          apply Finset.prod_congr rfl
          intro j hj
          exact if_pos (hA j hj)
        · rw [show F T S = 0 from Set.indicator_of_notMem hA _]
          have misses : ∃ j ∈ T, ¬ (∃ i ∈ N j, i ∈ S) := by
            by_contra! all
            exact hA all
          obtain ⟨j, hj, miss⟩ := misses
          exact Finset.prod_eq_zero hj (if_neg miss)
  calc
    (∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k)) =
        ∫ S, ∑ T ∈ J.powerset, F T S ∂(kSubsetLaw n k) :=
      integral_congr_ae (Filter.Eventually.of_forall expand)
    _ = ∑ T ∈ J.powerset, ∫ S, F T S ∂(kSubsetLaw n k) :=
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ ≤ ∑ T ∈ J.powerset, (∏ j ∈ T, a j) * c T := by
      apply Finset.sum_le_sum
      intro T hT
      have sub := Finset.mem_powerset.mp hT
      change (∫ S, (A T).indicator (fun _ => c T) S ∂(kSubsetLaw n k)) ≤ _
      rw [integral_indicator_const (c T) ((Set.toFinite (A T)).measurableSet), smul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact joint_hit_probability_le n k kn T N
          (fun j hj l hl hne => hdisj j (sub hj) l (sub hl) hne)
      · exact Finset.prod_nonneg fun j hj =>
          sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht j (sub hj)))
    _ = ∏ j ∈ J, (1 + a j * g j) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib]

/-- Center a stable class at the capped marginal bounds. The scalar
Bernoulli inequality supplies the bound on each factor. -/
theorem centered_class_moment_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l))
    (t : ι → ℝ) (ht : ∀ j ∈ J, 0 ≤ t j)
    (hBer : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ x : ℝ,
      1 + p * (Real.exp x - 1) ≤ Real.exp (x * p + x ^ 2 / 8)) :
    (∫ S, Real.exp (∑ j ∈ J, t j *
        ((if ∃ i ∈ N j, i ∈ S then (1 : ℝ) else 0) -
          min 1 (((k : ℝ) / (n : ℝ)) * (N j).card))) ∂(kSubsetLaw n k)) ≤
      Real.exp ((∑ j ∈ J, (t j) ^ 2) / 8) := by
  let a (j : ι) : ℝ := min 1 (((k : ℝ) / (n : ℝ)) * (N j).card)
  let center : ℝ := ∑ j ∈ J, t j * a j
  change (∫ S, Real.exp (∑ j ∈ J, t j * (hit N j S - a j)) ∂(kSubsetLaw n k)) ≤ _
  have hsplit (S : Finset (Fin n)) :
      (∑ j ∈ J, t j * (hit N j S - a j)) =
        -center + (∑ j ∈ J, t j * hit N j S) := by
    dsimp [center]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have ha₀ (j : ι) : 0 ≤ a j := by
    dsimp [a]
    exact le_min (by norm_num) (by positivity)
  have ha₁ (j : ι) : a j ≤ 1 := min_le_left _ _
  calc
    (∫ S, Real.exp (∑ j ∈ J, t j * (hit N j S - a j)) ∂(kSubsetLaw n k)) =
        Real.exp (-center) * ∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k) := by
      simp_rw [hsplit, Real.exp_add]
      rw [integral_const_mul]
    _ ≤ Real.exp (-center) * ∏ j ∈ J, (1 + a j * (Real.exp (t j) - 1)) :=
      mul_le_mul_of_nonneg_left (uncentered_class_moment_le n k kn J N hdisj t ht)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-center) * ∏ j ∈ J, Real.exp (t j * a j + (t j) ^ 2 / 8) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.prod_le_prod
      · intro j hj
        have hg := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht j hj))
        exact add_nonneg zero_le_one (mul_nonneg (ha₀ j) hg)
      · exact fun j _ => hBer (a j) (ha₀ j) (ha₁ j) (t j)
    _ = Real.exp ((∑ j ∈ J, (t j) ^ 2) / 8) := by
      rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib, ← Finset.sum_div]
      dsimp [center]
      congr 1
      ring

#print axioms centered_class_moment_le

end ProdMomentConc.Regular

end

section -- DegreeMoment


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

/-- Expansion over included subsets compares the exponential moment of a
nonnegative weighted sample without replacement to independent inclusions. -/
theorem degree_moment_le_prod {n k : ℕ} (hkn : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ S, Real.exp (t * ∑ i ∈ S, w i) ∂(kSubsetLaw n k)) ≤
      ∏ i, (1 + ((k : ℝ) / n) * (Real.exp (t * w i) - 1)) := by
  classical
  let ν := kSubsetLaw n k
  let : IsFiniteMeasure ν := by
    change IsFiniteMeasure (uniformOn {S : Finset (Fin n) | S.card = k})
    infer_instance
  let U := (Finset.univ : Finset (Fin n))
  let p : ℝ := (k : ℝ) / n
  let g (i : Fin n) := Real.exp (t * w i) - 1
  let A (T : Finset (Fin n)) : Set (Finset (Fin n)) := {S | T ⊆ S}
  let c (T : Finset (Fin n)) : ℝ := ∏ i ∈ T, g i
  let F (T : Finset (Fin n)) : Finset (Fin n) → ℝ :=
    (A T).indicator (fun _ => c T)
  have hg (i : Fin n) : 0 ≤ g i :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (hw i)))
  have expand (S : Finset (Fin n)) :
      Real.exp (t * ∑ i ∈ S, w i) = ∑ T ∈ U.powerset, F T S := by
    calc
      _ = ∏ i ∈ S, (1 + g i) := by
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [g]
        ring
      _ = ∑ T ∈ S.powerset, c T := Finset.prod_one_add S
      _ = ∑ T ∈ S.powerset, F T S := by
        apply Finset.sum_congr rfl
        intro T hT
        have hST : S ∈ A T := Finset.mem_powerset.mp hT
        change c T = (A T).indicator (fun _ => c T) S
        rw [Set.indicator_of_mem hST]
      _ = ∑ T ∈ U.powerset, F T S := by
        apply Finset.sum_subset
        · intro T _
          exact Finset.mem_powerset.mpr (Finset.subset_univ T)
        · intro T _ hT
          exact Set.indicator_of_notMem
            (fun h : S ∈ A T => hT (Finset.mem_powerset.mpr h)) _
  calc
    _ = ∫ S, ∑ T ∈ U.powerset, F T S ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall expand)
    _ = ∑ T ∈ U.powerset, ∫ S, F T S ∂ν :=
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ ≤ ∑ T ∈ U.powerset, p ^ T.card * c T := by
      apply Finset.sum_le_sum
      intro T _
      change (∫ S, (A T).indicator (fun _ => c T) S ∂ν) ≤ _
      rw [integral_indicator_const (c T) ((Set.toFinite (A T)).measurableSet), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (subset_inclusion_probability_le n k hkn T)
        (Finset.prod_nonneg fun i _ => hg i)
    _ = ∏ i, (1 + p * g i) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Bounding each score by a common cap gives a Poisson exponential moment
bound for the degree sum. -/
theorem degree_moment_le_exp {n k : ℕ} (hkn : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : ℝ) (hD : 0 < D) (hcap : ∀ i, w i ≤ D)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ S, Real.exp (t * ∑ i ∈ S, w i) ∂(kSubsetLaw n k)) ≤
      Real.exp ((((k : ℝ) / n) * (∑ i, w i) / D) * (Real.exp (t * D) - 1)) := by
  let p : ℝ := (k : ℝ) / n
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hg (i : Fin n) : 0 ≤ Real.exp (t * w i) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (hw i)))
  have chord (i : Fin n) : Real.exp (t * w i) - 1 ≤
      (w i / D) * (Real.exp (t * D) - 1) := by
    have hz : 0 ≤ w i / D := div_nonneg (hw i) hD.le
    have hzo : w i / D ≤ 1 := (div_le_one hD).mpr (hcap i)
    have hsum : (1 - w i / D) + w i / D = 1 := by ring
    have expConv : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
    obtain ⟨_, hconv⟩ := expConv
    have h := hconv (x := 0) (y := t * D) (a := 1 - w i / D) (b := w i / D)
      (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hzo) hz hsum
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have harg : (w i / D) * (t * D) = t * w i := by
      field_simp
    rw [harg] at h
    linarith
  calc
    _ ≤ ∏ i, (1 + p * (Real.exp (t * w i) - 1)) :=
      degree_moment_le_prod hkn w hw t ht
    _ ≤ Real.exp (∑ i, p * (Real.exp (t * w i) - 1)) :=
      Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg hp (hg i))
    _ ≤ Real.exp (∑ i, p * ((w i / D) * (Real.exp (t * D) - 1))) := by
      apply Real.exp_le_exp.mpr
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord i) hp
    _ = _ := by
      congr 1
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      dsimp only [p]
      ring

end ProdMomentConc.Regular

#print axioms ProdMomentConc.Regular.degree_moment_le_prod
#print axioms ProdMomentConc.Regular.degree_moment_le_exp

end

section -- DegreeTail


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem neighborhood_degree_tail {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i,(P i).card ≤ ΔR) (hused : ∀ j,∃ i,j ∈ P i)
    (r k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hrk : dR P*(k:ℝ) < (r:ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r:ℝ)-dR P*(k:ℝ))^2*(1/(2*(k:ℝ)*(ΔR:ℝ)^2)))) := by
  classical
  by_cases hlarge : k*ΔR ≤ r
  · rw [neighborhood_event_zero P hΔR hlarge]
    exact Real.exp_nonneg _
  by_cases hempty : m = 0
  · subst m
    have zero (i : Fin n) : (P i).card ≤ 0 := by
      rw [Finset.eq_empty_of_isEmpty (P i)]
      simp
    rw [neighborhood_event_zero P zero (by simp)]
    exact Real.exp_nonneg _
  let X : Finset (Fin n) → ℝ := fun S => ∑ i ∈ S, ((P i).card:ℝ)
  letI := subset_law_probability n k hkn
  have np : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have kp : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i,hi⟩ := hused ⟨0,Nat.pos_of_ne_zero hempty⟩
  have degree_pos : 0 < (P i).card := Finset.card_pos.mpr ⟨_,hi⟩
  have cap_pos : (0:ℝ) < (ΔR:ℝ) := by exact_mod_cast degree_pos.trans_le (hΔR i)
  have edges_pos : 0 < edgeCount P := by
    unfold edgeCount
    exact degree_pos.trans_le (Finset.single_le_sum (f:=fun j => (P j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have mu_pos : 0 < dR P*(k:ℝ) := by
    unfold dR
    exact mul_pos (div_pos (by exact_mod_cast edges_pos) np) kp
  have bound : (r:ℝ) ≤ (k:ℝ)*(ΔR:ℝ) := by
    exact_mod_cast (lt_of_not_ge hlarge).le
  obtain ⟨t,ht,htexp⟩ := poisson_scaled mu_pos hrk cap_pos bound
  have hmean : ((k:ℝ)/n)*(∑ i,((P i).card:ℝ)) = dR P*(k:ℝ) := by
    unfold dR edgeCount
    push_cast
    ring
  have hm := degree_moment_le_exp hkn (fun i => ((P i).card:ℝ))
    (fun _ => Nat.cast_nonneg _) (ΔR:ℝ) cap_pos
    (fun i => by exact_mod_cast hΔR i) t ht
  rw [hmean] at hm
  calc
    _ ≤ (kSubsetLaw n k).real {S | (r:ℝ) ≤ X S} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S hs
      have h := ((show r < Lk P S from hs).trans_le (neighborhood_degree_sum P S)).le
      simpa only [Set.mem_setOf_eq,X,Nat.cast_le,Nat.cast_sum] using
        (show (r:ℝ) ≤ ((∑ i ∈ S,(P i).card : ℕ):ℝ) by exact_mod_cast h)
    _ ≤ Real.exp (-t*(r:ℝ)) * mgf X (kSubsetLaw n k) t :=
      measure_ge_le_exp_mul_mgf (X:=X) (r:ℝ) ht Integrable.of_finite
    _ ≤ Real.exp (-t*(r:ℝ)) *
        Real.exp (dR P*(k:ℝ)/(ΔR:ℝ)*(Real.exp (t*(ΔR:ℝ))-1)) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = Real.exp (dR P*(k:ℝ)/(ΔR:ℝ)*(Real.exp (t*(ΔR:ℝ))-1)-t*(r:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simpa [div_eq_mul_inv] using htexp

end ProdMomentConc.Regular

end

section -- Neighborhood


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

theorem neighborhood_chromatic_tail {m n : ℕ} (P : Fin n → Finset (Fin m))
    (r k : ℕ) (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ))^2 *
        (2 / ((m : ℝ) * Fractional.number (auxGraph P))))) := by
  classical
  by_cases hempty : m = 0
  · subst m
    have zero (i : Fin n) : (P i).card ≤ 0 := by
      rw [Finset.eq_empty_of_isEmpty (P i)]
      simp
    rw [neighborhood_event_zero P zero (by simp)]
    exact Real.exp_nonneg _
  letI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hempty⟩⟩
  letI := subset_law_probability n k hkn
  let t : ℝ := (r:ℝ)-dR P*(k:ℝ)
  have tp : 0 < t := sub_pos.mpr hrk
  have hclass (J : Finset (Fin m)) (stable : Fractional.Stable (auxGraph P) J)
      (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
      (∫ S, Real.exp (∑ j ∈ J, w j*(neighborHit P j S - neighborCenter P k j))
        ∂(kSubsetLaw n k)) ≤ Real.exp ((∑ j ∈ J,(w j)^2)/8) := by
    simpa only [neighborHit, neighborCenter] using
      (centered_class_moment_le n k hkn J (dependencyNeighbors P)
        (neighborhood_stable_disjoint P stable) w (fun j _ => hw j) analytic_bernoulli)
  have bound := fractionalMoment_tail (kSubsetLaw n k) (auxGraph P)
    (neighborHit P) (neighborCenter P k) hclass t tp
  have threshold : (∑ j, neighborCenter P k j) + t ≤ (r:ℝ) := by
    dsimp [t]
    linarith [sum_clipped_centers_le P k]
  calc
    _ ≤ (kSubsetLaw n k).real {S | (∑ j, neighborCenter P k j) + t ≤
        ∑ j, neighborHit P j S} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S hs
      change (∑ j, neighborCenter P k j) + t ≤ ∑ j, neighborHit P j S
      rw [sum_hits_eq_neighborhood]
      exact threshold.trans (by exact_mod_cast (show r < Lk P S from hs).le)
    _ ≤ _ := by
      simpa only [Fintype.card_fin,t,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using bound

theorem neighborhood_tail_checked {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i) (r k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P))))) := by
  rcases le_total (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
      (2 / ((m : ℝ) * Fractional.number (auxGraph P))) with h | h
  · rw [max_eq_right h]
    exact neighborhood_chromatic_tail P r k hkn hrk
  · rw [max_eq_left h]
    exact neighborhood_degree_tail P ΔR hΔR hused r k hk hkn hrk

end ProdMomentConc.Regular

end

namespace ProdMomentConc

/-- **Theorem 3.5 (read-Δ families over r-wise independent bits, general degrees).**
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), Theorem 3.5, p.16 (restated p.33).

Setup of Theorem 3.4 (p.15): bits `X₁, …, Xₘ ∈ {0,1}` that are `r`-wise independent; outputs
`Yᵢ = fᵢ(X_{Pᵢ}) ∈ [0, 1]` with `E[Yᵢ] = p` for all `i`; every underlying variable is read by at
most `ΔL` outputs and every output reads at most `ΔR` underlying variables; every underlying
variable is read by some output; `1 ≤ r ≤ m`, `r ≥ ΔR`. Let `χ` be the fractional chromatic number
of the auxiliary graph (`auxGraph P`), `0 < p < α < 1`, and `d₀, k` positive integers with
`d₀ ≤ ΔL`, `k ≤ n`, `d_R k < r`. If (8) holds when `d₀ < ΔL`, and (9) holds, then
`Pr[∑ Yᵢ ≥ αn] ≤ 3 exp(−(k/d₀) D(α‖p))`.

**Formalization Note.**
* The bits are `Bool`-valued; output `i` is `f i` applied to the restriction of the bit vector to
  `P i`, and `f i` takes values in `[0, 1]`.
* r-wise independence is the published `LaconicBarrier.KWiseIndep` (`iIndepFun` on every set of
  at most `r` variables) applied to the bits read as reals in `{0, 1}` (`true ↦ 1`, `false ↦ 0`);
  this is the same as mutual independence of every `r` of the `Bool`-valued bits.
* `D(α‖p)` is the published `LimitedPriceChanges.LowerBound.klBer α p`
  `= α ln(α/p) + (1 − α) ln((1 − α)/(1 − p))` (natural logarithm), as defined on p.4.
* `ΔL`, `ΔR` are degree bounds ("maximum left degree at most ΔL"), not the exact maxima.
* "We discard underlying variables that appear in no output" is the hypothesis `hused`.
* `d_L = E/m`, `d_R = E/n` with `E = ∑ᵢ |Pᵢ|` the number of edges (`dL`, `dR`).
* `χ` is `OAI.LinearListHadwiger.Fractional.number`: the infimum of the total weight of fractional
  covers of the vertices by stable sets.
* `⌊r/ΔR⌋` is natural-number division `r / ΔR`, cast to `ℝ`; (8) is an implication from `d₀ < ΔL`
  ("When d0 = ∆L this condition is omitted"). -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n : ℕ} (X : Fin m → Ω → Bool) (hXm : ∀ j, Measurable (X j))
    (r : ℕ)
    (hX : LaconicBarrier.KWiseIndep μ (fun j ω => if X j ω then (1 : ℝ) else 0) r)
    (P : Fin n → Finset (Fin m)) (f : (i : Fin n) → (P i → Bool) → ℝ)
    (hf : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1) (p : ℝ)
    (hmean : ∀ i, ∫ ω, f i (fun j => X j ω) ∂μ = p)
    (ΔL ΔR : ℕ) (hΔL : ∀ j, (Finset.univ.filter (fun i => j ∈ P i)).card ≤ ΔL)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrΔR : ΔR ≤ r)
    (α : ℝ) (hp : 0 < p) (hpα : p < α) (hα1 : α < 1)
    (d₀ k : ℕ) (hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) (hd₀ΔL : d₀ ≤ ΔL) (hkn : k ≤ n)
    (hdRk : dR P * (k : ℝ) < (r : ℝ))
    (h8 : d₀ < ΔL →
      (k : ℝ) * (1 / (d₀ : ℝ) - 1 / (ΔL : ℝ)) * Real.log (α / p) ≤
        ((d₀ : ℝ) + 1) * Real.log ((n : ℝ) / ((k : ℝ) * (ΔL : ℝ)))
          + Real.log ((d₀ + 1).factorial : ℝ) - Real.log (dL P * (m : ℝ) / (ΔL : ℝ)))
    (h9 : ((k : ℝ) / (d₀ : ℝ) - ((r / ΔR : ℕ) : ℝ) / (ΔL : ℝ)) * Real.log (α / p) ≤
      ((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P)))) :
    μ.real {ω | α * (n : ℝ) ≤ ∑ i, f i (fun j => X j ω)} ≤
      3 * Real.exp (-((k : ℝ) / (d₀ : ℝ)) * LimitedPriceChanges.LowerBound.klBer α p) := @ProdMomentConc.Regular.theorem_3_5_from_neighborhood ProdMomentConc.Regular.neighborhood_tail_checked Ω _ μ _ m n X hXm r hX P f hf p hmean ΔL ΔR hΔL hΔR hused hr1 hrm hrΔR α hp hpα hα1 d₀ k hd₀ hk hd₀ΔL hkn hdRk h8 h9

end ProdMomentConc

#print axioms solution
