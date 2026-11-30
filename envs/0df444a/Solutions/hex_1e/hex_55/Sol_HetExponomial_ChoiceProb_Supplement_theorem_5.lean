-- Prove2me | solution 1 for HetExponomial.ChoiceProb.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:03.672937+00:00
-- url     : https://prove2.me/submissions/a04db1fd-32cf-4680-828d-ca461a721976

import Mathlib
import Definitions.hex_ad.hex_da.Def_HetExponomial_ChoiceProb_Model
import Definitions.hex_56.hex_18.Def_LogConcaveOn

open HetExponomial
open HetExponomial.ChoiceProb

open HetExponomial.ChoiceProb

theorem solution {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) (hlam : ∀ j, 0 < lam j)
    (i : Fin n) :
    ConvexOptimization.LogConcaveOn Set.univ (fun u : Fin n → ℝ => choiceProb u lam i) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨φ, hφ⟩ : ∃ φ : (Fin (m+1) → ℝ) → ℝ → ℝ,
          ∀ u t, φ u t = ∑ j, lam j * max (t + (u j - u i)) 0 := ⟨_, fun _ _ => rfl⟩
      obtain ⟨E, hE⟩ : ∃ E : (Fin (m+1) → ℝ) → ℝ → ℝ → ℝ,
          ∀ u K t, E u K t = if 0 ≤ t then Real.exp (-(φ u t - K)) else 0 := ⟨_, fun _ _ _ => rfl⟩
      have hA : ∀ u : Fin (m+1) → ℝ,
          errorLaw lam {z | ∀ j, j ≠ i → u j - z j ≤ u i - z i} = ENNReal.ofReal (lam i) *
            ∫⁻ t, ENNReal.ofReal (E u 0 t) := by
        intro u
        have surv : ∀ r : ℝ, 0 < r → ∀ c : ℝ,
            ProbabilityTheory.expMeasure r (Set.Ici c) = ENNReal.ofReal (Real.exp (-(r * max c 0))) := by
          intro r hr c
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
          have h1 : (Set.Ici c) = (Set.Iio c)ᶜ := by ext; simp
          have hsing : ProbabilityTheory.expMeasure r {c} = 0 := by
            rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
              MeasureTheory.withDensity_apply _ (measurableSet_singleton c)]
            simp
          rw [h1, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iio,
            MeasureTheory.measure_congr (MeasureTheory.Iio_ae_eq_Iic' hsing),
            ← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq hr]
          split_ifs with hc
          · rw [max_eq_left hc, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith)))]
            congr 1; ring
          · rw [max_eq_right (by linarith)]; simp
        have hprob : ∀ j, MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam j)) :=
          fun j => ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam j)
        have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun j => ProbabilityTheory.expMeasure (lam j)) i
        set T : Set (ℝ × (Fin m → ℝ)) := {p | ∀ k, p.1 + (u (i.succAbove k) - u i) ≤ p.2 k} with hTdef
        have hTm : MeasurableSet T := by
          have : T = ⋂ k, {p : ℝ × (Fin m → ℝ) | p.1 + (u (i.succAbove k) - u i) ≤ p.2 k} := by
            ext p; simp [T]
          rw [this]
          exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) (by fun_prop)
        have hS : {z : Fin (m+1) → ℝ | ∀ j, j ≠ i → u j - z j ≤ u i - z i} =
            (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' T := by
          ext z
          have hz : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) z =
            (z i, fun k => z (i.succAbove k)) := rfl
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, hz, T]
          constructor
          · intro h k
            have := h (i.succAbove k) (Fin.succAbove_ne i k)
            linarith
          · intro h j hj
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            have := h k
            linarith
        have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' T =
            Set.univ.pi (fun k => Set.Ici (t + (u (i.succAbove k) - u i))) := by
          intro t; ext w; simp [T, Pi.le_def]
        rw [hS, errorLaw, hmp.measure_preimage hTm.nullMeasurableSet,
          MeasureTheory.Measure.prod_apply hTm]
        simp_rw [hslice, MeasureTheory.Measure.pi_pi, surv _ (hlam _)]
        rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
          MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ (f := ProbabilityTheory.gammaPDF 1 (lam i))
            (ProbabilityTheory.measurable_exponentialPDFReal (lam i)).ennreal_ofReal (by fun_prop)]
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_congr fun t => ?_
        simp only [Pi.mul_apply]
        change ProbabilityTheory.exponentialPDF (lam i) t * _ = _
        rw [ProbabilityTheory.exponentialPDF_eq, hE, hφ]
        split_ifs with ht
        · rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (hlam i).le,
            ← ENNReal.ofReal_mul (by nlinarith [Real.exp_pos (-(lam i * t)), hlam i])]
          congr 1
          rw [← Real.exp_sum, mul_assoc, ← Real.exp_add, Fin.sum_univ_succAbove _ i]
          simp only [sub_self, add_zero, max_eq_left ht, sub_zero]
          congr 2
          rw [neg_add, ← Finset.sum_neg_distrib]
        · simp
      -- properties of φ
      have hφmono : ∀ u τ σ, τ ≤ σ → φ u τ ≤ φ u σ := by
        intro u τ σ h
        rw [hφ, hφ]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hlam j).le
      have hφlow : ∀ u t, 0 ≤ t → φ u 0 + lam i * t ≤ φ u t := by
        intro u t ht
        have h1 : ∀ j ∈ Finset.univ.erase i, lam j * max (0 + (u j - u i)) 0 ≤
            lam j * max (t + (u j - u i)) 0 := fun j _ =>
          mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hlam j).le
        have h2 := Finset.sum_le_sum h1
        rw [hφ, hφ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h3 : lam i * max (0 + (u i - u i)) 0 = 0 := by simp
        have h4 : lam i * max (t + (u i - u i)) 0 = lam i * t := by simp [max_eq_left ht]
        linarith
      have hφjoint : ∀ (x y : Fin (m+1) → ℝ) (a b s t : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          φ (a • x + b • y) (a * s + b * t) ≤ a * φ x s + b * φ y t := by
        intro x y a b s t ha hb hab
        rw [hφ, hφ, hφ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have m1 := le_max_left (s + (x j - x i)) 0
        have m2 := le_max_left (t + (y j - y i)) 0
        have m3 := le_max_right (s + (x j - x i)) 0
        have m4 := le_max_right (t + (y j - y i)) 0
        have key : max (a * s + b * t + (a * x j + b * y j - (a * x i + b * y i))) 0 ≤
            a * max (s + (x j - x i)) 0 + b * max (t + (y j - y i)) 0 :=
          max_le (by nlinarith) (by positivity)
        have := mul_le_mul_of_nonneg_left key (hlam j).le
        linarith
      -- properties of E
      have hEmeas : ∀ u K, Measurable (E u K) := by
        intro u K
        have : E u K = fun t => if 0 ≤ t then Real.exp (-(φ u t - K)) else 0 := funext (hE u K)
        rw [this]
        refine Measurable.ite measurableSet_Ici ?_ measurable_const
        have hm : Monotone (φ u) := fun a b h => hφmono u a b h
        exact Real.measurable_exp.comp ((hm.measurable.sub measurable_const).neg)
      have hEnn : ∀ u K t, 0 ≤ E u K t := by
        intro u K t; rw [hE]; split_ifs <;> positivity
      have hEle1 : ∀ u t, E u (φ u 0) t ≤ 1 := by
        intro u t; rw [hE]; split_ifs with h
        · exact Real.exp_le_one_iff.2 (by linarith [hφmono u 0 t h])
        · norm_num
      have hanti : ∀ u K τ σ, 0 ≤ τ → τ ≤ σ → E u K σ ≤ E u K τ := by
        intro u K τ σ h0 h
        rw [hE, hE, if_pos h0, if_pos (h0.trans h)]
        exact Real.exp_le_exp.2 (by linarith [hφmono u τ σ h])
      have hjointE : ∀ (x y : Fin (m+1) → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ s t : ℝ,
          0 ≤ s → 0 ≤ t → E x (φ x 0) s ^ a * E y (φ y 0) t ^ b ≤
            E (a • x + b • y) (a * φ x 0 + b * φ y 0) (a * s + b * t) := by
        intro x y a b ha hb hab s t hs ht
        rw [hE, hE, hE, if_pos hs, if_pos ht, if_pos (by positivity), ← Real.exp_mul, ← Real.exp_mul,
          ← Real.exp_add, Real.exp_le_exp]
        have := hφjoint x y a b s t ha hb hab
        linarith
      have info : ∀ u (r : ℝ), 0 < r → r < 1 → 0 ∈ {t | r < E u (φ u 0) t} ∧
          BddAbove {t | r < E u (φ u 0) t} ∧ ∀ t ∈ {t | r < E u (φ u 0) t}, 0 ≤ t := by
        intro u r hr hr1
        have hnn : ∀ t ∈ {t | r < E u (φ u 0) t}, 0 ≤ t := by
          intro t ht
          by_contra hneg
          push Not at hneg
          have h0 : E u (φ u 0) t = 0 := by rw [hE, if_neg (not_le.2 hneg)]
          simp only [Set.mem_ofPred_eq, h0] at ht
          linarith
        refine ⟨?_, ⟨-Real.log r / lam i, fun t ht => ?_⟩, hnn⟩
        · show r < E u (φ u 0) 0
          rw [hE, if_pos le_rfl, sub_self, neg_zero, Real.exp_zero]; exact hr1
        · have ht0 := hnn t ht
          have ht' : r < E u (φ u 0) t := ht
          rw [hE, if_pos ht0] at ht'
          have hle : Real.exp (-(φ u t - φ u 0)) ≤ Real.exp (-(lam i * t)) :=
            Real.exp_le_exp.2 (by linarith [hφlow u t ht0])
          have hl := Real.log_lt_log hr (ht'.trans_le hle)
          rw [Real.log_exp] at hl
          rw [le_div_iff₀ (hlam i)]
          nlinarith
      have core : ∀ (x y : Fin (m+1) → ℝ) (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
          ENNReal.ofReal a * (∫⁻ t, ENNReal.ofReal (E x (φ x 0) t)) +
            ENNReal.ofReal b * (∫⁻ t, ENNReal.ofReal (E y (φ y 0) t)) ≤
          ∫⁻ t, ENNReal.ofReal (E (a • x + b • y) (a * φ x 0 + b * φ y 0) t) := by
        intro x y a b ha hb hab
        have lc : ∀ u K', ∫⁻ t, ENNReal.ofReal (E u K' t) =
            ∫⁻ r in Set.Ioi 0, MeasureTheory.volume {t | r < E u K' t} := fun u K' =>
          MeasureTheory.lintegral_eq_lintegral_meas_lt _
            (Filter.Eventually.of_forall (hEnn u K')) (hEmeas u K').aemeasurable
        rw [lc x, lc y, lc (a • x + b • y)]
        have pw : ∀ r ∈ Set.Ioi (0:ℝ),
            ENNReal.ofReal a * MeasureTheory.volume {t | r < E x (φ x 0) t} +
              ENNReal.ofReal b * MeasureTheory.volume {t | r < E y (φ y 0) t} ≤
            MeasureTheory.volume {t | r < E (a • x + b • y) (a * φ x 0 + b * φ y 0) t} := by
          intro r hr
          rw [Set.mem_Ioi] at hr
          by_cases hr1 : 1 ≤ r
          · have e1 : {t | r < E x (φ x 0) t} = ∅ := by
              ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              linarith [hEle1 x t]
            have e2 : {t | r < E y (φ y 0) t} = ∅ := by
              ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              linarith [hEle1 y t]
            rw [e1, e2]; simp
          · push Not at hr1
            obtain ⟨hx0, hxb, hxn⟩ := info x r hr hr1
            obtain ⟨hy0, hyb, hyn⟩ := info y r hr hr1
            set A := {t | r < E x (φ x 0) t} with hAdef
            set B := {t | r < E y (φ y 0) t} with hBdef
            have hvA : MeasureTheory.volume A ≤ ENNReal.ofReal (sSup A) := by
              calc MeasureTheory.volume A ≤ MeasureTheory.volume (Set.Icc 0 (sSup A)) :=
                    MeasureTheory.measure_mono (fun t ht => ⟨hxn t ht, le_csSup hxb ht⟩)
                _ = ENNReal.ofReal (sSup A) := by simp [Real.volume_Icc]
            have hvB : MeasureTheory.volume B ≤ ENNReal.ofReal (sSup B) := by
              calc MeasureTheory.volume B ≤ MeasureTheory.volume (Set.Icc 0 (sSup B)) :=
                    MeasureTheory.measure_mono (fun t ht => ⟨hyn t ht, le_csSup hyb ht⟩)
                _ = ENNReal.ofReal (sSup B) := by simp [Real.volume_Icc]
            have hSA : 0 ≤ sSup A := le_csSup hxb hx0
            have hSB : 0 ≤ sSup B := le_csSup hyb hy0
            have sub : Set.Ico 0 (a * sSup A + b * sSup B) ⊆
                {t | r < E (a • x + b • y) (a * φ x 0 + b * φ y 0) t} := by
              rintro τ ⟨hτ0, hτ⟩
              obtain ⟨s, hsA, hs⟩ := exists_lt_of_lt_csSup ⟨0, hx0⟩
                (show sSup A - (a * sSup A + b * sSup B - τ) < sSup A by linarith)
              obtain ⟨t, htB, ht⟩ := exists_lt_of_lt_csSup ⟨0, hy0⟩
                (show sSup B - (a * sSup A + b * sSup B - τ) < sSup B by linarith)
              have hs0 := hxn s hsA
              have ht0 := hyn t htB
              have hlt : τ ≤ a * s + b * t := by nlinarith
              have j := hjointE x y a b ha.le hb.le hab s t hs0 ht0
              have an := hanti (a • x + b • y) (a * φ x 0 + b * φ y 0) τ (a * s + b * t) hτ0 hlt
              have hsA' : r < E x (φ x 0) s := hsA
              have htB' : r < E y (φ y 0) t := htB
              have hlt2 : r ^ a * r ^ b < E x (φ x 0) s ^ a * E y (φ y 0) t ^ b :=
                mul_lt_mul'' (Real.rpow_lt_rpow hr.le hsA' ha) (Real.rpow_lt_rpow hr.le htB' hb)
                  (by positivity) (by positivity)
              have hrr : r ^ a * r ^ b = r := by rw [← Real.rpow_add hr, hab, Real.rpow_one]
              show r < E (a • x + b • y) (a * φ x 0 + b * φ y 0) τ
              linarith
            calc ENNReal.ofReal a * MeasureTheory.volume A + ENNReal.ofReal b * MeasureTheory.volume B
                ≤ ENNReal.ofReal a * ENNReal.ofReal (sSup A) + ENNReal.ofReal b * ENNReal.ofReal (sSup B) :=
                  by gcongr
              _ = ENNReal.ofReal (a * sSup A + b * sSup B) := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha.le,
                    ENNReal.ofReal_mul hb.le]
              _ = MeasureTheory.volume (Set.Ico 0 (a * sSup A + b * sSup B)) := by
                  simp [Real.volume_Ico]
              _ ≤ _ := MeasureTheory.measure_mono sub
        calc _ ≤ (∫⁻ r in Set.Ioi 0, ENNReal.ofReal a * MeasureTheory.volume {t | r < E x (φ x 0) t}) +
              ∫⁻ r in Set.Ioi 0, ENNReal.ofReal b * MeasureTheory.volume {t | r < E y (φ y 0) t} :=
              add_le_add (MeasureTheory.lintegral_const_mul_le _ _)
                (MeasureTheory.lintegral_const_mul_le _ _)
          _ ≤ ∫⁻ r in Set.Ioi 0, (ENNReal.ofReal a * MeasureTheory.volume {t | r < E x (φ x 0) t} +
              ENNReal.ofReal b * MeasureTheory.volume {t | r < E y (φ y 0) t}) :=
              MeasureTheory.le_lintegral_add _ _
          _ ≤ _ := MeasureTheory.setLIntegral_mono' measurableSet_Ioi pw
      have hEK : ∀ u K, ∫⁻ t, ENNReal.ofReal (E u K t) =
          ENNReal.ofReal (Real.exp K) * ∫⁻ t, ENNReal.ofReal (E u 0 t) := by
        intro u K
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_congr fun t => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos K).le, hE, hE]
        split_ifs
        · congr 1; rw [← Real.exp_add]; congr 1; ring
        · simp
      have hfin0 : ∀ u, ∫⁻ t, ENNReal.ofReal (E u 0 t) ≠ ⊤ := by
        intro u htop
        have h1 := hA u
        have h2 : errorLaw lam {z | ∀ j, j ≠ i → u j - z j ≤ u i - z i} ≤ 1 := by
          have : ∀ j, MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam j)) :=
            fun j => ProbabilityTheory.isProbabilityMeasure_expMeasure (hlam j)
          unfold errorLaw
          exact MeasureTheory.prob_le_one
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hlam i)).ne'] at h1
        rw [h1] at h2
        simp at h2
      have hQ : ∀ u, choiceProb u lam i = lam i * (∫⁻ t, ENNReal.ofReal (E u 0 t)).toReal := by
        intro u
        unfold choiceProb
        rw [hA u, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam i).le]
      refine ⟨fun u _ => ENNReal.toReal_nonneg, ?_⟩
      intro x _ y _ a b ha hb hab
      show choiceProb x lam i ^ a * choiceProb y lam i ^ b ≤ choiceProb (a • x + b • y) lam i
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simp
      rcases hb.eq_or_lt with rfl | hb'
      · have : a = 1 := by linarith
        subst this; simp
      set w := a • x + b • y with hw
      set Px := (∫⁻ t, ENNReal.ofReal (E x 0 t)).toReal with hPx
      set Py := (∫⁻ t, ENNReal.ofReal (E y 0 t)).toReal with hPy
      set Pw := (∫⁻ t, ENNReal.ofReal (E w 0 t)).toReal with hPw
      have hPx0 : 0 ≤ Px := ENNReal.toReal_nonneg
      have hPy0 : 0 ≤ Py := ENNReal.toReal_nonneg
      have hc := core x y a b ha' hb' hab
      rw [hEK x (φ x 0), hEK y (φ y 0), hEK w (a * φ x 0 + b * φ y 0)] at hc
      have hc2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin0 w)) hc
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin0 x)))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin0 y)))] at hc2
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha'.le, ENNReal.toReal_ofReal hb'.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at hc2
      rw [← hPx, ← hPy, ← hPw] at hc2
      have amgm := Real.geom_mean_le_arith_mean2_weighted ha hb
        (mul_nonneg (Real.exp_pos (φ x 0)).le hPx0) (mul_nonneg (Real.exp_pos (φ y 0)).le hPy0) hab
      rw [Real.mul_rpow (Real.exp_pos _).le hPx0, Real.mul_rpow (Real.exp_pos _).le hPy0,
        ← Real.exp_mul, ← Real.exp_mul] at amgm
      have hkey : Px ^ a * Py ^ b ≤ Pw := by
        have e : Real.exp (a * φ x 0 + b * φ y 0) = Real.exp (φ x 0 * a) * Real.exp (φ y 0 * b) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e] at hc2
        have hpos : 0 < Real.exp (φ x 0 * a) * Real.exp (φ y 0 * b) := by positivity
        have : Real.exp (φ x 0 * a) * Real.exp (φ y 0 * b) * (Px ^ a * Py ^ b) ≤
            Real.exp (φ x 0 * a) * Real.exp (φ y 0 * b) * Pw := by
          calc _ = Real.exp (φ x 0 * a) * Px ^ a * (Real.exp (φ y 0 * b) * Py ^ b) := by ring
            _ ≤ _ := amgm.trans hc2
        exact le_of_mul_le_mul_left this hpos
      rw [hQ, hQ, hQ, Real.mul_rpow (hlam i).le hPx0, Real.mul_rpow (hlam i).le hPy0]
      have hl : lam i ^ a * lam i ^ b = lam i := by
        rw [← Real.rpow_add (hlam i), hab, Real.rpow_one]
      calc lam i ^ a * Px ^ a * (lam i ^ b * Py ^ b) = (lam i ^ a * lam i ^ b) * (Px ^ a * Py ^ b) := by ring
        _ ≤ lam i * Pw := by rw [hl]; exact mul_le_mul_of_nonneg_left hkey (hlam i).le
