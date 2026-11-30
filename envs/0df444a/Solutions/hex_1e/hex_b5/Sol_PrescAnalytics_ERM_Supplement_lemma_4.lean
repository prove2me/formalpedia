-- Prove2me | solution 1 for PrescAnalytics.ERM.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:59.565905+00:00
-- url     : https://prove2.me/submissions/80583670-b578-4979-8d96-862e70a32711

import Mathlib
import Definitions.hex_b2.hex_f7.Def_PrescAnalytics_ERM_Supplement_Mixing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics
open PrescAnalytics.ERM
open PrescAnalytics.ERM.Supplement

/-- Lemma 4, p. 44: stationarity and all three coefficients, for every lag. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS : ∀ i, Measurable (S i))
    (hstationary : MarkovChainCLT.IsStrictlyStationary P S)
    (f : EuclideanSpace ℝ (Fin dy) → ℝ) (hf : Measurable f) :
    MarkovChainCLT.IsStrictlyStationary P (fun i ω => ((S i ω).1, f (S i ω).2)) ∧
      ∀ k : ℕ,
        MarkovChainCLT.alphaMixingCoef P (fun i ω => ((S i ω).1, f (S i ω).2)) k ≤
          MarkovChainCLT.alphaMixingCoef P S k ∧
        betaMixingCoef P (fun i ω => ((S i ω).1, f (S i ω).2)) k ≤ betaMixingCoef P S k ∧
        MarkovChainCLT.rhoMixingCoef P (fun i ω => ((S i ω).1, f (S i ω).2)) k ≤
          MarkovChainCLT.rhoMixingCoef P S k := by
            set g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) →
                EuclideanSpace ℝ (Fin dx) × ℝ := fun p => (p.1, f p.2) with hg_def
            have hg : Measurable g := measurable_fst.prodMk (hf.comp measurable_snd)
            have hT : (fun i ω => ((S i ω).1, f (S i ω).2)) = fun i => g ∘ S i := rfl
            rw [hT]
            have hσ : ∀ s : Set ℕ, MarkovChainCLT.processSigma (fun i => g ∘ S i) s ≤
                MarkovChainCLT.processSigma S s := by
              intro s
              apply iSup₂_mono
              intro i _
              rw [← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono hg.comap_le
            have hle1 : ∀ (A : Set Ω), (P A).toReal ≤ 1 := fun A => measureReal_le_one
            -- total variation facts
            have tv_le : ∀ {X : Type} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
                [IsProbabilityMeasure ν], totalVariationDistance μ ν ≤ 1 := by
              intro X _ μ ν _ _
              apply Real.sSup_le _ zero_le_one
              rintro r ⟨A, hA, rfl⟩
              have h1 : (μ A).toReal ≤ 1 := measureReal_le_one
              have h2 : (ν A).toReal ≤ 1 := measureReal_le_one
              have h3 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
              have h4 : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
              rw [abs_le]; constructor <;> linarith
            have tv_map : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure X)
                [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (H : X → Y), Measurable H →
                totalVariationDistance (μ.map H) (ν.map H) ≤ totalVariationDistance μ ν := by
              intro X Y _ _ μ ν _ _ H hH
              apply csSup_le_csSup
              · refine ⟨1, ?_⟩
                rintro r ⟨A, hA, rfl⟩
                have h1 : (μ A).toReal ≤ 1 := measureReal_le_one
                have h2 : (ν A).toReal ≤ 1 := measureReal_le_one
                have h3 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
                have h4 : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
                rw [abs_le]; constructor <;> linarith
              · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
              · rintro r ⟨A, hA, rfl⟩
                exact ⟨H ⁻¹' A, hH hA, by rw [Measure.map_apply hH hA, Measure.map_apply hH hA]⟩
            -- Cauchy-Schwarz for covariance
            have cs : ∀ U V : Ω → ℝ, MemLp U 2 P → MemLp V 2 P →
                |cov[U, V; P]| ≤ Real.sqrt (Var[U; P]) * Real.sqrt (Var[V; P]) := by
              intro U V hU hV
              have hU' : MemLp (fun ω => |U ω - P[U]|) 2 P := (hU.sub (memLp_const _)).abs
              have hV' : MemLp (fun ω => |V ω - P[V]|) 2 P := (hV.sub (memLp_const _)).abs
              have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
                (f := fun ω => |U ω - P[U]|) (g := fun ω => |V ω - P[V]|)
                (Eventually.of_forall fun ω => abs_nonneg _) (Eventually.of_forall fun ω => abs_nonneg _)
                (by simpa using hU') (by simpa using hV')
              rw [variance_eq_integral hU.aemeasurable, variance_eq_integral hV.aemeasurable,
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
              have e1 : ∀ x : ℝ, |x| ^ (2:ℝ) = x ^ 2 := fun x => by
                rw [Real.rpow_two, sq_abs]
              simp only [e1] at hH
              calc |cov[U, V; P]| = |∫ ω, (U ω - P[U]) * (V ω - P[V]) ∂P| := rfl
                _ ≤ ∫ ω, |(U ω - P[U]) * (V ω - P[V])| ∂P := abs_integral_le_integral_abs
                _ = ∫ ω, |U ω - P[U]| * |V ω - P[V]| ∂P := by simp_rw [abs_mul]
                _ ≤ _ := hH
            refine ⟨?_, fun k => ⟨?_, ?_, ?_⟩⟩
            · -- stationarity
              intro k
              have hG : Measurable (fun (s : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
                  (n : ℕ) => g (s n)) := measurable_pi_lambda _ (fun n => hg.comp (measurable_pi_apply n))
              have h1 : (fun ω (n : ℕ) => (g ∘ S (n + k)) ω) =
                  (fun s (n : ℕ) => g (s n)) ∘ (fun ω n => S (n + k) ω) := rfl
              have h2 : (fun ω (n : ℕ) => (g ∘ S n) ω) =
                  (fun s (n : ℕ) => g (s n)) ∘ (fun ω n => S n ω) := rfl
              rw [h1, h2, ← Measure.map_map hG (measurable_pi_lambda _ (fun n => hS _)),
                ← Measure.map_map hG (measurable_pi_lambda _ (fun n => hS _)), hstationary k]
            · -- alpha
              apply csSup_le_csSup
              · refine ⟨1, ?_⟩
                rintro r ⟨k', A, B, -, -, rfl⟩
                have h1 := hle1 (A ∩ B)
                have h2 := hle1 A
                have h3 := hle1 B
                have h4 : 0 ≤ (P (A ∩ B)).toReal := ENNReal.toReal_nonneg
                have h5 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
                have h6 : 0 ≤ (P B).toReal := ENNReal.toReal_nonneg
                have h7 : (P A).toReal * (P B).toReal ≤ 1 := by nlinarith
                have h8 : 0 ≤ (P A).toReal * (P B).toReal := mul_nonneg h5 h6
                rw [abs_le]; constructor <;> linarith
              · exact ⟨_, 0, ∅, ∅, MeasurableSpace.measurableSet_empty _, MeasurableSpace.measurableSet_empty _, rfl⟩
              · rintro r ⟨k', A, B, hA, hB, rfl⟩
                exact ⟨k', A, B, hσ _ _ hA, hσ _ _ hB, rfl⟩
            · -- beta
              apply ciSup_mono
              · refine ⟨1, ?_⟩
                rintro _ ⟨t, rfl⟩
                have hF1 : Measurable (fun ω (i : Fin (t+1)) => S i.val ω) :=
                  measurable_pi_lambda _ (fun i => hS _)
                have hF2 : Measurable (fun ω (n : ℕ) => S (t+k+n) ω) :=
                  measurable_pi_lambda _ (fun n => hS _)
                have := Measure.isProbabilityMeasure_map (μ := P) (hF1.prodMk hF2).aemeasurable
                have := Measure.isProbabilityMeasure_map (μ := P) hF1.aemeasurable
                have := Measure.isProbabilityMeasure_map (μ := P) hF2.aemeasurable
                exact tv_le _ _
              · intro t
                set F1 : Ω → (Fin (t+1) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
                  fun ω i => S i.val ω with hF1_def
                set F2 : Ω → (ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
                  fun ω n => S (t+k+n) ω with hF2_def
                have hF1 : Measurable F1 := measurable_pi_lambda _ (fun i => hS _)
                have hF2 : Measurable F2 := measurable_pi_lambda _ (fun n => hS _)
                set G1 : (Fin (t+1) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
                    (Fin (t+1) → EuclideanSpace ℝ (Fin dx) × ℝ) := fun s i => g (s i) with hG1_def
                set G2 : (ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
                    (ℕ → EuclideanSpace ℝ (Fin dx) × ℝ) := fun s n => g (s n) with hG2_def
                have hG1 : Measurable G1 :=
                  measurable_pi_lambda _ (fun i => hg.comp (measurable_pi_apply i))
                have hG2 : Measurable G2 :=
                  measurable_pi_lambda _ (fun n => hg.comp (measurable_pi_apply n))
                show totalVariationDistance (P.map (fun ω => (G1 (F1 ω), G2 (F2 ω))))
                    ((P.map (fun ω => G1 (F1 ω))).prod (P.map (fun ω => G2 (F2 ω)))) ≤
                  totalVariationDistance (P.map (fun ω => (F1 ω, F2 ω))) ((P.map F1).prod (P.map F2))
                have := Measure.isProbabilityMeasure_map (μ := P) (hF1.prodMk hF2).aemeasurable
                have := Measure.isProbabilityMeasure_map (μ := P) hF1.aemeasurable
                have := Measure.isProbabilityMeasure_map (μ := P) hF2.aemeasurable
                have e1 : P.map (fun ω => (G1 (F1 ω), G2 (F2 ω))) =
                    (P.map (fun ω => (F1 ω, F2 ω))).map (Prod.map G1 G2) := by
                  rw [Measure.map_map (hG1.prodMap hG2) (hF1.prodMk hF2)]; rfl
                have e2 : (P.map (fun ω => G1 (F1 ω))).prod (P.map (fun ω => G2 (F2 ω))) =
                    ((P.map F1).prod (P.map F2)).map (Prod.map G1 G2) := by
                  rw [← Measure.map_prod_map _ _ hG1 hG2, Measure.map_map hG1 hF1,
                    Measure.map_map hG2 hF2]; rfl
                rw [e1, e2]
                exact tv_map _ _ _ (hG1.prodMap hG2)
            · -- rho
              apply csSup_le_csSup
              · refine ⟨1, ?_⟩
                rintro r ⟨k', U, V, -, -, hU, hV, rfl⟩
                exact div_le_one_of_le₀ (cs U V hU hV)
                  (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              · exact ⟨_, 0, fun _ => 0, fun _ => 0, measurable_const, measurable_const,
                  memLp_const _, memLp_const _, rfl⟩
              · rintro r ⟨k', U, V, hU, hV, hU2, hV2, rfl⟩
                exact ⟨k', U, V, hU.mono (hσ _) le_rfl, hV.mono (hσ _) le_rfl, hU2, hV2, rfl⟩
