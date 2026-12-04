-- Prove2me | solution 1 for ExactModKL.proposition_3_9_leftDeriv_ge
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:07:43.179675+00:00
-- url     : https://prove2.me/submissions/40f01b6f-db68-41ea-b765-5974f90b1019

import Mathlib
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_e3.hex_e7.Def_ExactModKL_Ieta
import Definitions.hex_e8.hex_53.Def_ExactModKL_leftDeriv
import Definitions.hex_0f.hex_ae.Def_ExactModKL_PhiClass
import Definitions.hex_3c.hex_b3.Def_ExactModKL_KLIneq
import Definitions.hex_c3.hex_f5.Def_ExactModKL_dist0
import Definitions.hex_dd.hex_38.Def_ExactModKL_hfun
import Definitions.hex_7f.hex_7d.Def_ExactModKL_exactModulus
import Theorems.hex_90.hex_f0.Thm_ExactModKL_lemma_3_1_ii
import Theorems.hex_3b.hex_2b.Thm_ExactModKL_proposition_3_9_h_le_leftDeriv
import Theorems.hex_94.hex_e6.Thm_ExactModKL_lemma_3_1_i
import Theorems.hex_a6.hex_6d.Thm_ExactModKL_proposition_3_9_h_antitone
import Theorems.hex_70.hex_e4.Thm_ExactModKL_lemma_3_8

open scoped ENNReal
open MeasureTheory Filter Topology
open ExactModKL NonconvexSplitting.Shared

private lemma aestronglyMeasurable_of_antitoneOn_Ioc {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hanti : AntitoneOn g (Set.Ioc 0 t)) :
    AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) := by
  let u : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
  have hu_pos : ∀ n, 0 < u n := fun n => div_pos ht (by positivity)
  have hu_lt : ∀ n, u n < t := fun n => by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  have hIoc_eq : Set.Ioc 0 t = ⋃ n : ℕ, Set.Ioc (u n) t := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨hs0, hst⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (t / s)
      refine ⟨N, ?_, hst⟩
      dsimp [u]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      have h1 : t < (N : ℝ) * s := by rwa [div_lt_iff₀ hs0] at hN
      nlinarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨(hu_pos n).trans h1, h2⟩
  rw [hIoc_eq, aestronglyMeasurable_iUnion_iff]
  intro n
  have hsub : Set.uIcc (u n) t ⊆ Set.Ioc 0 t := by
    rw [Set.uIcc_of_le (hu_lt n).le]
    intro s hs
    exact ⟨(hu_pos n).trans_le hs.1, hs.2⟩
  have hi : IntervalIntegrable g volume (u n) t := (hanti.mono hsub).intervalIntegrable
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_lt n).le).mp hi).aestronglyMeasurable

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hf : IsProperFn f)
    (hlsc : LowerSemicontinuous f) (xbar : EuclideanSpace ℝ (Fin n))
    (hxbar : (LimitingSubdiff f xbar).Nonempty) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : U ∈ 𝓝 xbar) (η : ℝ≥0∞) (hη : 0 < η)
    (ϕ : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ieta η) ϕ) (hϕ : PhiClass η ϕ)
    (hKL : KLIneq f xbar U η ϕ) :
    ∀ x ∈ U, 0 < f x - f xbar → f x - f xbar < (η : EReal) →
      hfun f xbar U η (f x - f xbar).toReal ≤
          ENNReal.ofReal (leftDeriv (exactModulus f xbar U η) (f x - f xbar).toReal) ∧
        (dist0 f x)⁻¹ ≤ hfun f xbar U η (f x - f xbar).toReal := by
  have hM1 := ExactModKL.lemma_3_1_ii η hη ϕ hconc hϕ
  have hh_le : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η →
      hfun f xbar U η s ≤ ENNReal.ofReal (leftDeriv ϕ s) :=
    ExactModKL.proposition_3_9_h_le_leftDeriv f hf hlsc xbar hxbar U hU η hη ϕ hconc hϕ hKL
  have hh_anti : AntitoneOn (hfun f xbar U η) {s | 0 < s ∧ ENNReal.ofReal s < η} :=
    (ExactModKL.proposition_3_9_h_antitone f hf hlsc xbar hxbar U hU η hη).1
  have hh_ne_top : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → hfun f xbar U η s ≠ ⊤ := fun s hs hsη =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hh_le s hs hsη)
  let hR : ℝ → ℝ := fun s => (hfun f xbar U η s).toReal
  have hhR_nn : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 ≤ hR s := fun _ _ _ =>
    ENNReal.toReal_nonneg
  have hhR_anti : AntitoneOn hR {s | 0 < s ∧ ENNReal.ofReal s < η} := by
    intro a ha b hb hab
    exact ENNReal.toReal_mono (hh_ne_top a ha.1 ha.2) (hh_anti ha hb hab)
  have hhR_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < η → IntegrableOn hR (Set.Ioc 0 t) := by
    intro t ht htη
    have hint_phi : IntegrableOn (leftDeriv ϕ) (Set.Ioc 0 t) :=
      (ExactModKL.lemma_3_1_i η hη ϕ hconc hϕ t ht htη).1
    have hsub : Set.Ioc 0 t ⊆ {s | 0 < s ∧ ENNReal.ofReal s < η} := fun s hs =>
      ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htη⟩
    have haesm : AEStronglyMeasurable hR (volume.restrict (Set.Ioc 0 t)) :=
      aestronglyMeasurable_of_antitoneOn_Ioc ht (hhR_anti.mono hsub)
    refine hint_phi.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem := hsub hs
    rw [Real.norm_of_nonneg (hhR_nn s hs_mem.1 hs_mem.2)]
    have hld_pos : 0 ≤ leftDeriv ϕ s := (hM1.2 s hs_mem.1 hs_mem.2).le
    have hle_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh_le s hs_mem.1 hs_mem.2)
    rwa [ENNReal.toReal_ofReal hld_pos] at hle_toReal
  have h38 := ExactModKL.lemma_3_8 η hη hR hhR_nn hhR_anti hhR_int
  have hEq_mod : ∀ r : ℝ, ENNReal.ofReal r < η →
      exactModulus f xbar U η r = ∫ s in Set.Ioc 0 r, hR s := by
    intro r hrη
    rcases le_or_gt r 0 with hr0 | hrpos
    · have hemp : Set.Ioc 0 r = ∅ := Set.Ioc_eq_empty_of_le hr0
      simp [exactModulus, hemp]
    · have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 r)] hR := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact ENNReal.toReal_nonneg
      have hlint : ∫⁻ s in Set.Ioc 0 r, hfun f xbar U η s =
          ∫⁻ s in Set.Ioc 0 r, ENNReal.ofReal (hR s) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hsη : ENNReal.ofReal s < η := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hrη
        exact (ENNReal.ofReal_toReal (hh_ne_top s hs.1 hsη)).symm
      rw [exactModulus, hlint, ← ofReal_integral_eq_lintegral_ofReal (hhR_int r hrpos hrη) hnn]
      exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)
  intro x hxU hpos hlt
  set d := f x - f xbar
  set t := d.toReal
  have hd_ne_bot : d ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hpos)
  have hd_ne_top : d ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
  have hdt : (t : EReal) = d := EReal.coe_toReal hd_ne_top hd_ne_bot
  have ht_pos : 0 < t := by
    have : (0 : EReal) < (t : EReal) := hdt.symm ▸ hpos
    exact_mod_cast this
  have htη : ENNReal.ofReal t < η := by
    have h1 : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ht_pos.le]
    have h2 : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) < (η : EReal) := by
      rwa [h1, hdt]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp h2
  constructor
  · have hld_ge : hR t ≤ leftDeriv (fun r => ∫ s in Set.Ioc 0 r, hR s) t :=
      h38.2.2.2.1 t ht_pos htη
    have hld_eq : leftDeriv (exactModulus f xbar U η) t =
        leftDeriv (fun r => ∫ s in Set.Ioc 0 r, hR s) t := by
      refine derivWithin_congr ?_ (hEq_mod t htη)
      intro r hr
      exact hEq_mod r (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.le) htη)
    rw [hld_eq]
    calc hfun f xbar U η t = ENNReal.ofReal (hR t) := (ENNReal.ofReal_toReal (hh_ne_top t ht_pos htη)).symm
      _ ≤ ENNReal.ofReal (leftDeriv (fun r => ∫ s in Set.Ioc 0 r, hR s) t) :=
          ENNReal.ofReal_le_ofReal hld_ge
  · refine le_iSup₂_of_le x ⟨hxU, hpos, hlt, ?_⟩ le_rfl
    rw [hdt]
