-- Prove2me | solution 1 for SelectionBiasReg.theorem_4_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:52:22.355588+00:00
-- url     : https://prove2.me/submissions/54d5db5d-540c-40c0-a392-a74c8f28a281

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SBR43C

open SelectionBiasReg

/-! ## Step densities -/

/-- `stepDens c J t = c` if `⌊t⌋ ∈ J`, else `0`. -/
noncomputable def stepDens (c : ℝ) (J : Finset ℤ) (t : ℝ) : ℝ := if ⌊t⌋ ∈ J then c else 0

lemma measurableSet_cells (J : Set ℤ) : MeasurableSet {t : ℝ | ⌊t⌋ ∈ J} :=
  Int.measurable_floor (Set.to_countable J).measurableSet

lemma measurable_stepDens (c : ℝ) (J : Finset ℤ) : Measurable (stepDens c J) := by
  unfold stepDens
  exact Measurable.ite (measurableSet_cells (J : Set ℤ)) measurable_const measurable_const

lemma stepDens_nonneg {c : ℝ} (hc : 0 ≤ c) (J : Finset ℤ) (t : ℝ) : 0 ≤ stepDens c J t := by
  unfold stepDens; split_ifs <;> linarith

lemma cells_eq (J : Finset ℤ) :
    {t : ℝ | ⌊t⌋ ∈ J} = ⋃ j ∈ J, Set.Ico (j : ℝ) (j + 1) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Ico, exists_prop]
  constructor
  · intro h
    exact ⟨⌊t⌋, h, Int.floor_le t, Int.lt_floor_add_one t⟩
  · rintro ⟨j, hj, h1, h2⟩
    have : ⌊t⌋ = j := Int.floor_eq_iff.2 ⟨h1, h2⟩
    rw [this]; exact hj

lemma volume_cells (J : Finset ℤ) : volume {t : ℝ | ⌊t⌋ ∈ J} = J.card := by
  rw [cells_eq, measure_biUnion_finset]
  · simp [Real.volume_Ico]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t hi hj
    apply hij
    rw [← Int.floor_eq_iff.2 ⟨hi.1, hi.2⟩, ← Int.floor_eq_iff.2 ⟨hj.1, hj.2⟩]
  · intro j _; exact measurableSet_Ico

lemma ofReal_stepDens (c : ℝ) (J : Finset ℤ) :
    (fun t => ENNReal.ofReal (stepDens c J t)) =
      {t : ℝ | ⌊t⌋ ∈ J}.indicator (fun _ => ENNReal.ofReal c) := by
  funext t
  unfold stepDens
  by_cases h : ⌊t⌋ ∈ J
  · simp [h, Set.indicator_of_mem (show t ∈ {t : ℝ | ⌊t⌋ ∈ J} from h)]
  · simp [h, Set.indicator_of_notMem (show t ∉ {t : ℝ | ⌊t⌋ ∈ J} from h)]

lemma lintegral_stepDens (c : ℝ) (J : Finset ℤ) :
    ∫⁻ t, ENNReal.ofReal (stepDens c J t) = ENNReal.ofReal c * J.card := by
  rw [ofReal_stepDens, ← volume_cells]
  exact lintegral_indicator_const (measurableSet_cells (J : Set ℤ)) _

lemma isProbDensity_stepDens {c : ℝ} (hc : 0 ≤ c) (J : Finset ℤ) (h : c * J.card = 1) :
    IsProbDensity (stepDens c J) := by
  refine ⟨measurable_stepDens c J, stepDens_nonneg hc J, ?_⟩
  rw [lintegral_stepDens]
  rw [show (J.card : ENNReal) = ENNReal.ofReal (J.card : ℝ) by simp, ← ENNReal.ofReal_mul hc, h]
  simp

/-! ## Translation-Lipschitz property of step densities -/

lemma volume_Ico_diff (a b : ℝ) :
    volume (Set.Ico a (a + 1) \ Set.Ico b (b + 1)) ≤ ENNReal.ofReal |a - b| := by
  have hsub : Set.Ico a (a + 1) \ Set.Ico b (b + 1) ⊆ Set.Ico a b ∪ Set.Ico (b + 1) (a + 1) := by
    intro t ⟨h1, h2⟩
    simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at h1 h2 ⊢
    rcases h2 with h2 | h2
    · left; exact ⟨h1.1, h2⟩
    · right; exact ⟨h2, h1.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ico, Real.volume_Ico]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : a + 1 - (b + 1) ≤ 0), add_zero,
      abs_of_nonpos (by linarith : a - b ≤ 0), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : b - a ≤ 0), show a + 1 - (b + 1) = a - b by ring,
      abs_of_nonneg (by linarith : 0 ≤ a - b), zero_add]

lemma lintegral_abs_ind_sub (j : ℤ) (z z' : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal |(if ⌊y - z⌋ = j then (1 : ℝ) else 0) - (if ⌊y - z'⌋ = j then 1 else 0)|
      ≤ ENNReal.ofReal (2 * |z - z'|) := by
  set A : Set ℝ := Set.Ico ((j : ℝ) + z) ((j : ℝ) + z + 1)
  set B : Set ℝ := Set.Ico ((j : ℝ) + z') ((j : ℝ) + z' + 1)
  have hA : ∀ y, ⌊y - z⌋ = j ↔ y ∈ A := by
    intro y; simp only [A, Set.mem_Ico, Int.floor_eq_iff]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hB : ∀ y, ⌊y - z'⌋ = j ↔ y ∈ B := by
    intro y; simp only [B, Set.mem_Ico, Int.floor_eq_iff]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hpt : ∀ y, ENNReal.ofReal |(if ⌊y - z⌋ = j then (1 : ℝ) else 0) - (if ⌊y - z'⌋ = j then 1 else 0)|
      = (A \ B).indicator 1 y + (B \ A).indicator 1 y := by
    intro y
    by_cases ha : y ∈ A <;> by_cases hb : y ∈ B <;>
      simp [(hA y).2, (hB y).2, ha, hb, (hA y).not.2, (hB y).not.2, Set.indicator]
  simp_rw [hpt]
  rw [lintegral_add_left ((measurable_one).indicator (measurableSet_Ico.diff measurableSet_Ico)),
    lintegral_indicator_one (measurableSet_Ico.diff measurableSet_Ico),
    lintegral_indicator_one (measurableSet_Ico.diff measurableSet_Ico)]
  have h1 := volume_Ico_diff ((j : ℝ) + z) ((j : ℝ) + z')
  have h2 := volume_Ico_diff ((j : ℝ) + z') ((j : ℝ) + z)
  rw [show (j : ℝ) + z - ((j : ℝ) + z') = z - z' by ring] at h1
  rw [show (j : ℝ) + z' - ((j : ℝ) + z) = -(z - z') by ring, abs_neg] at h2
  calc _ ≤ ENNReal.ofReal |z - z'| + ENNReal.ofReal |z - z'| := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * |z - z'|) := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; ring_nf

lemma stepDens_eq_sum (c : ℝ) (J : Finset ℤ) (t : ℝ) :
    stepDens c J t = c * ∑ j ∈ J, (if ⌊t⌋ = j then (1 : ℝ) else 0) := by
  unfold stepDens
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

lemma translationLipschitz_stepDens {c : ℝ} (hc : 0 ≤ c) (J : Finset ℤ) (h : c * J.card ≤ 1) :
    TranslationLipschitz 2 (stepDens c J) := by
  intro z z'
  have hpt : ∀ y : ℝ, ENNReal.ofReal |stepDens c J (y - z) - stepDens c J (y - z')| ≤
      ∑ j ∈ J, ENNReal.ofReal c * ENNReal.ofReal
        |(if ⌊y - z⌋ = j then (1 : ℝ) else 0) - (if ⌊y - z'⌋ = j then 1 else 0)| := by
    intro y
    rw [stepDens_eq_sum, stepDens_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg hc]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc)).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hc (abs_nonneg _))]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul hc]
  calc ∫⁻ y, ENNReal.ofReal |stepDens c J (y - z) - stepDens c J (y - z')|
      ≤ ∫⁻ y, ∑ j ∈ J, ENNReal.ofReal c * ENNReal.ofReal
          |(if ⌊y - z⌋ = j then (1 : ℝ) else 0) - (if ⌊y - z'⌋ = j then 1 else 0)| :=
        lintegral_mono hpt
    _ = ∑ j ∈ J, ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal
          |(if ⌊y - z⌋ = j then (1 : ℝ) else 0) - (if ⌊y - z'⌋ = j then 1 else 0)| := by
        rw [lintegral_finsetSum']
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_const_mul']
          exact ENNReal.ofReal_ne_top
        · intro j _
          refine (Measurable.const_mul ?_ _).aemeasurable
          refine ENNReal.measurable_ofReal.comp (Measurable.abs (Measurable.sub ?_ ?_))
          · exact Measurable.ite (Int.measurable_floor.comp (measurable_id.sub_const z)
              (measurableSet_singleton j)) measurable_const measurable_const
          · exact Measurable.ite (Int.measurable_floor.comp (measurable_id.sub_const z')
              (measurableSet_singleton j)) measurable_const measurable_const
    _ ≤ ∑ j ∈ J, ENNReal.ofReal c * ENNReal.ofReal (2 * |z - z'|) :=
        Finset.sum_le_sum fun j _ => by gcongr; exact lintegral_abs_ind_sub j z z'
    _ = ENNReal.ofReal (c * J.card * (2 * |z - z'|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (mul_nonneg hc (by positivity)),
          ENNReal.ofReal_mul hc]
        simp only [ENNReal.ofReal_natCast]; ring
    _ ≤ ENNReal.ofReal (2 * |z - z'|) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ 2 * |z - z'| := by positivity
        nlinarith

lemma translationLipschitz_shift {L : ℝ} {g : ℝ → ℝ} (hg : TranslationLipschitz L g) (a : ℝ) :
    TranslationLipschitz L (fun t => g (t + a)) := by
  intro z z'
  have := hg (z - a) (z' - a)
  simp only [show ∀ y, y - z + a = y - (z - a) from fun y => by ring,
    show ∀ y, y - z' + a = y - (z' - a) from fun y => by ring]
  rwa [show z - a - (z' - a) = z - z' by ring] at this

/-! ## Product densities -/

lemma lintegral_pi_fin_prod {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (f : Fin n → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y, ∏ i, f i (y i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ t, f i t ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, Fin.cons_zero, cast_eq]
    have hg : Measurable (fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hf _).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → ℝ => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable hg.aemeasurable, ih (fun i => f i.succ) (fun i => hf _)]

lemma box_indicator_prod {n : ℕ} (ρ : ℝ → ENNReal) (s : Fin n → Set ℝ) (y : Fin n → ℝ) :
    (Set.univ.pi s).indicator (fun y => ∏ i, ρ (y i)) y = ∏ i, (s i).indicator ρ (y i) := by
  by_cases hy : y ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hy]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
  · rw [Set.indicator_of_notMem hy]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma pi_withDensity_eq {n : ℕ} (ρ : ℝ → ENNReal) (hρ : Measurable ρ) (hfin : ∫⁻ t, ρ t ≠ ⊤) :
    Measure.pi (fun _ : Fin n => volume.withDensity ρ) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (fun y => ∏ i, ρ (y i)) := by
  haveI := isFiniteMeasure_withDensity hfin
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [box_indicator_prod]
  rw [lintegral_pi_fin_prod _ _ (fun i => hρ.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-! ## The censored law of a constant-regressor tuple -/

/-- The observation map `y ↦ (0, some y)`. -/
noncomputable def g0 (y : ℝ) : Rd 0 × Option ℝ := ((0 : Rd 0), some y)

lemma measurable_some_real : Measurable (some : ℝ → Option ℝ) := fun _ hs => hs

lemma measurable_g0 : Measurable g0 := measurable_const.prodMk measurable_some_real

lemma rd0_eq (x y : Rd 0) : x = y := by ext i; exact i.elim0

lemma map_add_withDensity (ρ : ℝ → ENNReal) (hρ : Measurable ρ) (a : ℝ) :
    (volume.withDensity ρ).map (fun t => a + t) = volume.withDensity (fun y => ρ (y - a)) := by
  ext B hB
  rw [Measure.map_apply (measurable_const_add a) hB, withDensity_apply _ (measurable_const_add a hB),
    withDensity_apply _ hB]
  have := (measurePreserving_add_left (volume : Measure ℝ) a).setLIntegral_comp_preimage hB
    (hρ.comp (measurable_id.sub_const a))
  simpa using this

lemma isProb_noiseLaw {q : ℝ → ℝ} (hq : IsProbDensity q) : IsProbabilityMeasure (noiseLaw q) :=
  ⟨by rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hq.2.2⟩

lemma isProb_unifLaw : IsProbabilityMeasure unifLaw :=
  ⟨by simp [unifLaw, Real.volume_Ioo]⟩

/-- The constant-regressor, always-selecting tuple on the one-point space. -/
noncomputable def cTuple (a : ℝ) (q : ℝ → ℝ) : Tuple (Rd 0) :=
  ⟨fun _ => a, fun _ _ => 1, Measure.dirac 0, q⟩

lemma law_cTuple (a : ℝ) (q : ℝ → ℝ) (hq : IsProbDensity q) :
    (cTuple a q).law = (volume.withDensity (fun y => ENNReal.ofReal (q (y - a)))).map g0 := by
  haveI := isProb_noiseLaw hq
  haveI := isProb_unifLaw
  simp only [Tuple.law, censoredLaw, cTuple]
  have hae : reveal (fun _ : Rd 0 => a) (fun _ _ => (1:ℝ)) =ᵐ[((Measure.dirac (0:Rd 0)).prod
      (noiseLaw q)).prod unifLaw] (fun p => g0 (a + p.1.2)) := by
    have h1 : ∀ᵐ p ∂(((Measure.dirac (0:Rd 0)).prod (noiseLaw q)).prod unifLaw), p.2 ≤ 1 := by
      rw [ae_iff]
      have hset : {p : (Rd 0 × ℝ) × ℝ | ¬ p.2 ≤ 1} = Set.univ ×ˢ Set.Ioi 1 := by
        ext p; simp
      rw [hset, Measure.prod_prod]
      have : unifLaw (Set.Ioi 1) = 0 := by
        rw [unifLaw, Measure.restrict_apply measurableSet_Ioi]
        have he : Set.Ioi (1:ℝ) ∩ Set.Ioo 0 1 = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro h1 _ h2; linarith
        rw [he, measure_empty]
      rw [this, mul_zero]
    filter_upwards [h1] with p hp
    simp only [reveal, g0, if_pos hp]
    rw [rd0_eq p.1.1 0]
  rw [Measure.map_congr hae]
  have hm1 : Measurable (fun p : (Rd 0 × ℝ) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
  have hm2 : Measurable (fun t : ℝ => g0 (a + t)) := measurable_g0.comp (measurable_const_add a)
  rw [show (fun p : (Rd 0 × ℝ) × ℝ => g0 (a + p.1.2)) =
      (fun t : ℝ => g0 (a + t)) ∘ (fun p : (Rd 0 × ℝ) × ℝ => p.1.2) from rfl,
    ← Measure.map_map hm2 hm1]
  rw [show (fun p : (Rd 0 × ℝ) × ℝ => p.1.2) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_snd_prod, measure_univ, one_smul]
  rw [show (fun t : ℝ => g0 (a + t)) = g0 ∘ (fun t => a + t) from rfl,
    ← Measure.map_map measurable_g0 (measurable_const_add a), noiseLaw,
    map_add_withDensity (fun t => ENNReal.ofReal (q t)) (ENNReal.measurable_ofReal.comp hq.1)]

/-! ## The noise family -/

/-- the side bit of pair `m` selected by `z` -/
def bit {K : ℕ} (z : Fin K → Bool) (m : Fin K) : ℤ := if z m then 1 else 0

/-- the cells `{2m + z_m}` -/
def SS (K : ℕ) (z : Fin K → Bool) : Finset ℤ :=
  Finset.univ.image (fun m : Fin K => 2 * ((m : ℕ) : ℤ) + bit z m)

/-- uniform density on `[0, 2K)` -/
noncomputable def uD (K : ℕ) : ℝ → ℝ := stepDens (1 / (2 * K)) (Finset.Ico 0 (2 * (K : ℤ)))

/-- noise density whose shift by `1` is uniform on the cells of `SS K z` -/
noncomputable def qD (K : ℕ) (z : Fin K → Bool) : ℝ → ℝ := fun t => stepDens (1 / K) (SS K z) (t + 1)

lemma bit_cases {K : ℕ} (z : Fin K → Bool) (m : Fin K) : bit z m = 0 ∨ bit z m = 1 := by
  unfold bit; split_ifs <;> simp

lemma mem_SS {K : ℕ} (z : Fin K → Bool) (x : ℤ) :
    x ∈ SS K z ↔ ∃ m : Fin K, 2 * ((m : ℕ) : ℤ) + bit z m = x := by
  simp [SS]

lemma SS_range {K : ℕ} {z : Fin K → Bool} {x : ℤ} (hx : x ∈ SS K z) : 0 ≤ x ∧ x < 2 * K := by
  obtain ⟨m, rfl⟩ := (mem_SS z x).1 hx
  have := m.isLt
  rcases bit_cases z m with h | h <;> rw [h] <;> omega

lemma card_SS (K : ℕ) (z : Fin K → Bool) : (SS K z).card = K := by
  rw [SS, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro m m' h
  simp only at h
  apply Fin.ext
  rcases bit_cases z m with h1 | h1 <;> rcases bit_cases z m' with h2 | h2 <;> rw [h1, h2] at h <;> omega

lemma card_Ico2K (K : ℕ) : (Finset.Ico 0 (2 * (K : ℤ))).card = 2 * K := by
  rw [Int.card_Ico]; omega

lemma isProbDensity_uD {K : ℕ} (hK : 1 ≤ K) : IsProbDensity (uD K) := by
  apply isProbDensity_stepDens (by positivity)
  rw [card_Ico2K]; push_cast
  have : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  field_simp

lemma isProbDensity_stepSS {K : ℕ} (hK : 1 ≤ K) (z : Fin K → Bool) :
    IsProbDensity (stepDens (1 / K) (SS K z)) := by
  apply isProbDensity_stepDens (by positivity)
  rw [card_SS]
  have : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  field_simp

lemma isProbDensity_qD {K : ℕ} (hK : 1 ≤ K) (z : Fin K → Bool) : IsProbDensity (qD K z) := by
  obtain ⟨h1, h2, h3⟩ := isProbDensity_stepSS hK z
  refine ⟨h1.comp (measurable_add_const 1), fun t => h2 _, ?_⟩
  unfold qD
  rw [lintegral_add_right_eq_self (fun t => ENNReal.ofReal (stepDens (1 / K) (SS K z) t)) (1 : ℝ)]
  exact h3

/-! ## Observation densities -/

/-- density of an observation under `f = 0`, noise `uD` -/
noncomputable def rho0 (K : ℕ) (y : ℝ) : ENNReal := ENNReal.ofReal (uD K (y - 0))

/-- density of an observation under `f = 1`, noise `qD z` -/
noncomputable def rhoZ (K : ℕ) (z : Fin K → Bool) (y : ℝ) : ENNReal := ENNReal.ofReal (qD K z (y - 1))

lemma rhoZ_eq (K : ℕ) (z : Fin K → Bool) (y : ℝ) :
    rhoZ K z y = ENNReal.ofReal (stepDens (1 / K) (SS K z) y) := by
  simp [rhoZ, qD]

lemma rho0_eq (K : ℕ) (y : ℝ) :
    rho0 K y = ENNReal.ofReal (stepDens (1 / (2 * K)) (Finset.Ico 0 (2 * (K : ℤ))) y) := by
  simp [rho0, uD]

lemma measurable_rhoZ (K : ℕ) (z : Fin K → Bool) : Measurable (rhoZ K z) := by
  have : rhoZ K z = fun y => ENNReal.ofReal (stepDens (1 / K) (SS K z) y) := funext (rhoZ_eq K z)
  rw [this]; exact ENNReal.measurable_ofReal.comp (measurable_stepDens _ _)

lemma measurable_rho0 (K : ℕ) : Measurable (rho0 K) := by
  have : rho0 K = fun y => ENNReal.ofReal (stepDens (1 / (2 * K)) (Finset.Ico 0 (2 * (K : ℤ))) y) :=
    funext (rho0_eq K)
  rw [this]; exact ENNReal.measurable_ofReal.comp (measurable_stepDens _ _)

lemma lintegral_rhoZ {K : ℕ} (hK : 1 ≤ K) (z : Fin K → Bool) : ∫⁻ y, rhoZ K z y = 1 := by
  simp_rw [rhoZ_eq]; exact (isProbDensity_stepSS hK z).2.2

lemma lintegral_rho0 {K : ℕ} (hK : 1 ≤ K) : ∫⁻ y, rho0 K y = 1 := by
  simp_rw [rho0_eq]; exact (isProbDensity_uD hK).2.2

lemma isProb_rhoZ {K : ℕ} (hK : 1 ≤ K) (z : Fin K → Bool) :
    IsProbabilityMeasure (volume.withDensity (rhoZ K z)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_rhoZ hK]⟩

lemma isProb_rho0 {K : ℕ} (hK : 1 ≤ K) : IsProbabilityMeasure (volume.withDensity (rho0 K)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_rho0 hK]⟩

/-! ## Counting -/

lemma count_fix {n K : ℕ} (P : Fin n → Fin K) (hP : Function.Injective P) (s : Fin n → Bool) :
    (Finset.univ.filter (fun z : Fin K → Bool => ∀ i, z (P i) = s i)).card * 2 ^ n = 2 ^ K := by
  classical
  let T : Fin K → Finset Bool := fun m => if h : ∃ i, P i = m then {s h.choose} else Finset.univ
  have hF : Finset.univ.filter (fun z : Fin K → Bool => ∀ i, z (P i) = s i) =
      Fintype.piFinset T := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hz m
      simp only [T]
      split_ifs with h
      · rw [Finset.mem_singleton]
        have := hz h.choose
        rw [h.choose_spec] at this
        exact this
      · exact Finset.mem_univ _
    · intro hz i
      have := hz (P i)
      have h0 : ∃ j, P j = P i := ⟨i, rfl⟩
      simp only [T] at this
      rw [dif_pos h0, Finset.mem_singleton] at this
      have hc : h0.choose = i := hP h0.choose_spec
      rw [this, hc]
  rw [hF, Fintype.card_piFinset]
  have hT : ∀ m, (T m).card = if ∃ i, P i = m then 1 else 2 := by
    intro m; simp only [T]; split_ifs <;> simp
  simp_rw [hT]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcard : (Finset.univ.filter (fun m : Fin K => ∃ i, P i = m)).card = n := by
    have : Finset.univ.filter (fun m : Fin K => ∃ i, P i = m) = Finset.univ.image P := by
      ext m; simp
    rw [this, Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin K))) (fun m => ∃ i, P i = m)
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hsum
  rw [← pow_add]
  congr 1
  omega

/-! ## The collision set -/

/-- out-of-range observations -/
def Vset (K : ℕ) : Set ℝ := {t | ⌊t⌋ ∈ ((Finset.Ico 0 (2 * (K : ℤ)) : Finset ℤ) : Set ℤ)ᶜ}

/-- observations in pair `m` -/
def Wset (m : ℤ) : Set ℝ := {t | ⌊t⌋ ∈ {x : ℤ | x / 2 = m}}

/-- the bad set: some observation out of range, or two observations in the same pair -/
def Bset (K n : ℕ) : Set (Fin n → ℝ) :=
  (⋃ i, {y | y i ∈ Vset K}) ∪
    ⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ⋃ m : Fin K,
      {y | y p.1 ∈ Wset ((m : ℕ) : ℤ) ∧ y p.2 ∈ Wset ((m : ℕ) : ℤ)}

lemma measurableSet_Bset (K n : ℕ) : MeasurableSet (Bset K n) := by
  have hV : MeasurableSet (Vset K) := measurableSet_cells _
  have hW : ∀ m : ℤ, MeasurableSet (Wset m) := fun m => measurableSet_cells _
  refine MeasurableSet.union (MeasurableSet.iUnion fun i => hV.preimage (measurable_pi_apply i))
    (Finset.measurableSet_biUnion _ fun p _ => MeasurableSet.iUnion fun m => ?_)
  exact ((hW _).preimage (measurable_pi_apply _)).inter ((hW _).preimage (measurable_pi_apply _))

lemma mem_SS_iff {K : ℕ} (z : Fin K → Bool) (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 * K) :
    x ∈ SS K z ↔ z ⟨(x / 2).toNat, by omega⟩ = decide (x % 2 = 1) := by
  rw [mem_SS]
  constructor
  · rintro ⟨m, hm⟩
    have hmm : (⟨(x / 2).toNat, by omega⟩ : Fin K) = m := by
      apply Fin.ext; simp only
      rcases bit_cases z m with h | h <;> rw [h] at hm <;> omega
    rw [hmm]
    unfold bit at hm
    cases hz : z m <;> simp [hz] at hm ⊢ <;> omega
  · intro hz
    refine ⟨⟨(x / 2).toNat, by omega⟩, ?_⟩
    unfold bit
    rw [hz]
    by_cases hx : x % 2 = 1
    · simp [hx]; omega
    · simp [hx]; omega

lemma sum_prod_off {K n : ℕ} (hK : 1 ≤ K) (y : Fin n → ℝ) (hy : y ∉ Bset K n) :
    ∑ z : Fin K → Bool, ∏ i, rhoZ K z (y i) = 2 ^ K * ∏ i, rho0 K (y i) := by
  classical
  simp only [Bset, Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_setOf_eq,
    exists_prop, not_and] at hy
  obtain ⟨hV, hW⟩ := hy
  have hin : ∀ i, 0 ≤ ⌊y i⌋ ∧ ⌊y i⌋ < 2 * K := by
    intro i
    have := hV i
    simp only [Vset, Set.mem_setOf_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Ico,
      not_not] at this
    exact this
  have hdist : ∀ i j, i ≠ j → ⌊y i⌋ / 2 ≠ ⌊y j⌋ / 2 := by
    intro i j hij heq
    have hi := hin i
    apply hW (i, j) (by simp [hij]) ⟨(⌊y i⌋ / 2).toNat, by omega⟩
    · simp only [Wset, Set.mem_setOf_eq]; omega
    · simp only [Wset, Set.mem_setOf_eq]; omega
  let P : Fin n → Fin K := fun i => ⟨(⌊y i⌋ / 2).toNat, by have := hin i; omega⟩
  let s : Fin n → Bool := fun i => decide (⌊y i⌋ % 2 = 1)
  have hP : Function.Injective P := by
    intro i j hij
    by_contra hne
    have := hdist i j hne
    have h1 := hin i; have h2 := hin j
    simp only [P, Fin.mk.injEq] at hij
    omega
  have hz : ∀ z i, rhoZ K z (y i) = if z (P i) = s i then ENNReal.ofReal (1 / K) else 0 := by
    intro z i
    rw [rhoZ_eq]
    unfold stepDens
    have h := mem_SS_iff z ⌊y i⌋ (hin i).1 (hin i).2
    by_cases hc : z (P i) = s i
    · rw [if_pos (h.2 hc), if_pos hc]
    · rw [if_neg (fun hh => hc (h.1 hh)), if_neg hc, ENNReal.ofReal_zero]
  have h0 : ∀ i, rho0 K (y i) = ENNReal.ofReal (1 / (2 * K)) := by
    intro i
    rw [rho0_eq]; unfold stepDens
    rw [if_pos (Finset.mem_Ico.2 (hin i))]
  simp_rw [hz, h0, Fintype.prod_ite_zero]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcnt := count_fix P hP s
  have h2 : ENNReal.ofReal (1 / K) = 2 * ENNReal.ofReal (1 / (2 * K)) := by
    rw [show (1 / K : ℝ) = 2 * (1 / (2 * K)) by
      have : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      field_simp, ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h2, mul_pow, ← mul_assoc]
  congr 1
  norm_cast

lemma sum_measure_le {K n : ℕ} (hK : 1 ≤ K) (H : Set (Fin n → ℝ)) (hH : MeasurableSet H) :
    ∑ z : Fin K → Bool, Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) H ≤
      2 ^ K * Measure.pi (fun _ : Fin n => volume.withDensity (rho0 K)) H +
      ∑ z : Fin K → Bool, Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) (Bset K n) := by
  have hB := measurableSet_Bset K n
  have hfinZ : ∀ z, ∫⁻ t, rhoZ K z t ≠ ⊤ := fun z => by rw [lintegral_rhoZ hK z]; simp
  have hfin0 : ∫⁻ t, rho0 K t ≠ ⊤ := by rw [lintegral_rho0 hK]; simp
  simp_rw [pi_withDensity_eq _ (measurable_rhoZ K _) (hfinZ _),
    pi_withDensity_eq _ (measurable_rho0 K) hfin0, withDensity_apply _ hH, withDensity_apply _ hB]
  set F : (Fin K → Bool) → (Fin n → ℝ) → ENNReal := fun z y => ∏ i, rhoZ K z (y i)
  set F0 : (Fin n → ℝ) → ENNReal := fun y => ∏ i, rho0 K (y i)
  have hFm : ∀ z, Measurable (F z) := fun z =>
    Finset.measurable_prod _ (fun i _ => (measurable_rhoZ K z).comp (measurable_pi_apply i))
  have hF0m : Measurable F0 :=
    Finset.measurable_prod _ (fun i _ => (measurable_rho0 K).comp (measurable_pi_apply i))
  have hSm : Measurable (fun y => ∑ z, F z y) := Finset.measurable_sum _ (fun z _ => hFm z)
  have hpt : ∀ y, ∑ z, F z y ≤ 2 ^ K * F0 y + (Bset K n).indicator (fun y => ∑ z, F z y) y := by
    intro y
    by_cases hy : y ∈ Bset K n
    · rw [Set.indicator_of_mem hy]; exact le_add_self
    · rw [Set.indicator_of_notMem hy, add_zero]
      exact le_of_eq (sum_prod_off hK y hy)
  calc ∑ z, ∫⁻ y in H, F z y ∂(Measure.pi fun _ => volume)
      = ∫⁻ y in H, ∑ z, F z y ∂(Measure.pi fun _ => volume) :=
        (lintegral_finsetSum' _ (fun z _ => (hFm z).aemeasurable)).symm
    _ ≤ ∫⁻ y in H, (2 ^ K * F0 y + (Bset K n).indicator (fun y => ∑ z, F z y) y)
          ∂(Measure.pi fun _ => volume) := lintegral_mono hpt
    _ = 2 ^ K * ∫⁻ y in H, F0 y ∂(Measure.pi fun _ => volume) +
          ∫⁻ y in H, (Bset K n).indicator (fun y => ∑ z, F z y) y ∂(Measure.pi fun _ => volume) := by
        rw [lintegral_add_left (hF0m.const_mul _), lintegral_const_mul _ hF0m]
    _ ≤ 2 ^ K * ∫⁻ y in H, F0 y ∂(Measure.pi fun _ => volume) +
          ∫⁻ y, (Bset K n).indicator (fun y => ∑ z, F z y) y ∂(Measure.pi fun _ => volume) :=
        add_le_add_right (setLIntegral_le_lintegral _ _) _
    _ = 2 ^ K * ∫⁻ y in H, F0 y ∂(Measure.pi fun _ => volume) +
          ∑ z, ∫⁻ y in Bset K n, F z y ∂(Measure.pi fun _ => volume) := by
        rw [lintegral_indicator hB, lintegral_finsetSum' _ (fun z _ => (hFm z).aemeasurable)]

lemma nuZ_W_le {K : ℕ} (z : Fin K → Bool) (m : Fin K) :
    volume.withDensity (rhoZ K z) (Wset ((m : ℕ) : ℤ)) ≤ ENNReal.ofReal (1 / K) := by
  have hWm : MeasurableSet (Wset ((m : ℕ) : ℤ)) := measurableSet_cells _
  set c : ℤ := 2 * ((m : ℕ) : ℤ) + bit z m
  rw [withDensity_apply _ hWm, ← lintegral_indicator hWm]
  calc ∫⁻ t, (Wset ((m : ℕ) : ℤ)).indicator (rhoZ K z) t
      ≤ ∫⁻ t, (Set.Ico (c : ℝ) (c + 1)).indicator (fun _ => ENNReal.ofReal (1 / K)) t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Wset ((m : ℕ) : ℤ)
        · rw [Set.indicator_of_mem ht, rhoZ_eq]
          unfold stepDens
          split_ifs with hs
          · obtain ⟨m', hm'⟩ := (mem_SS z _).1 hs
            simp only [Wset, Set.mem_setOf_eq] at ht
            have hmm : m' = m := by
              apply Fin.ext
              rcases bit_cases z m' with h | h <;> rw [h] at hm' <;> omega
            subst hmm
            have hfl : ⌊t⌋ = c := hm'.symm
            have := Int.floor_eq_iff.1 hfl
            rw [Set.indicator_of_mem (show t ∈ Set.Ico (c : ℝ) (c + 1) from ⟨this.1, this.2⟩)]
          · simp
        · rw [Set.indicator_of_notMem ht]; exact bot_le
    _ = ENNReal.ofReal (1 / K) := by
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
        simp

lemma measure_Bset_le {K n : ℕ} (hK : 1 ≤ K) (z : Fin K → Bool) :
    Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) (Bset K n) ≤
      ((n * n - n : ℕ) : ENNReal) * (K * ENNReal.ofReal (1 / K) ^ 2) := by
  classical
  haveI := isProb_rhoZ hK z
  set ν := volume.withDensity (rhoZ K z)
  have hVm : MeasurableSet (Vset K) := measurableSet_cells _
  have hV0 : ν (Vset K) = 0 := by
    simp only [ν]
    rw [withDensity_apply _ hVm, ← lintegral_indicator hVm]
    have : (Vset K).indicator (rhoZ K z) = fun _ => 0 := by
      funext t
      by_cases ht : t ∈ Vset K
      · rw [Set.indicator_of_mem ht, rhoZ_eq]; unfold stepDens
        rw [if_neg]
        · simp
        intro hs
        have := SS_range hs
        simp only [Vset, Set.mem_setOf_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Ico] at ht
        exact ht this
      · rw [Set.indicator_of_notMem ht]
    rw [this, lintegral_zero]
  have h1 : Measure.pi (fun _ : Fin n => ν) (⋃ i, {y : Fin n → ℝ | y i ∈ Vset K}) = 0 := by
    refine measure_iUnion_null fun i => ?_
    have := (measurePreserving_eval (fun _ : Fin n => ν) i).measure_preimage
      (measurableSet_cells _ : MeasurableSet (Vset K)).nullMeasurableSet
    exact this.trans hV0
  have hbox : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ∀ m : Fin K,
      Measure.pi (fun _ : Fin n => ν) {y | y p.1 ∈ Wset ((m : ℕ) : ℤ) ∧ y p.2 ∈ Wset ((m : ℕ) : ℤ)}
        ≤ ENNReal.ofReal (1 / K) ^ 2 := by
    intro p hp m
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
    set W := Wset ((m : ℕ) : ℤ)
    have hset : {y : Fin n → ℝ | y p.1 ∈ W ∧ y p.2 ∈ W} =
        Set.univ.pi (fun l => if l = p.1 ∨ l = p.2 then W else Set.univ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨h1, h2⟩ l
        split_ifs with hl
        · rcases hl with rfl | rfl <;> assumption
        · trivial
      · intro h
        have a := h p.1
        have b := h p.2
        rw [if_pos (Or.inl rfl)] at a
        rw [if_pos (Or.inr rfl)] at b
        exact ⟨a, b⟩
    rw [hset, Measure.pi_pi]
    have : ∀ l, ν (if l = p.1 ∨ l = p.2 then W else Set.univ) =
        if l = p.1 ∨ l = p.2 then ν W else 1 := by
      intro l; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hc : (Finset.univ.filter (fun l : Fin n => l = p.1 ∨ l = p.2)).card = 2 := by
      have : Finset.univ.filter (fun l : Fin n => l = p.1 ∨ l = p.2) = {p.1, p.2} := by
        ext l; simp
      rw [this, Finset.card_pair hne]
    rw [hc]
    gcongr
    exact nuZ_W_le z m
  calc Measure.pi (fun _ : Fin n => ν) (Bset K n)
      ≤ Measure.pi (fun _ : Fin n => ν) (⋃ i, {y : Fin n → ℝ | y i ∈ Vset K}) +
        Measure.pi (fun _ : Fin n => ν) (⋃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ⋃ m : Fin K,
          {y | y p.1 ∈ Wset ((m : ℕ) : ℤ) ∧ y p.2 ∈ Wset ((m : ℕ) : ℤ)}) := measure_union_le _ _
    _ ≤ 0 + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ∑ m : Fin K, ENNReal.ofReal (1 / K) ^ 2 := by
        rw [h1]
        gcongr
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun m _ => hbox p hp m)
    _ = ((n * n - n : ℕ) : ENNReal) * (K * ENNReal.ofReal (1 / K) ^ 2) := by
        rw [zero_add, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]

lemma lecam_core {K n : ℕ} (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : 2 * δ + ((n * n - n : ℕ) : ℝ) / K < 1)
    (A0 A1 : Set (Fin n → ℝ)) (hcov : ∀ y, y ∈ A0 ∨ y ∈ A1)
    (h0 : Measure.pi (fun _ : Fin n => volume.withDensity (rho0 K)) A0 ≤ ENNReal.ofReal δ)
    (h1 : ∀ z, Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) A1 ≤
      ENNReal.ofReal δ) : False := by
  haveI := isProb_rho0 hK
  haveI : ∀ z, IsProbabilityMeasure (volume.withDensity (rhoZ K z)) := fun z => isProb_rhoZ hK z
  set Q0 := Measure.pi (fun _ : Fin n => volume.withDensity (rho0 K))
  set H := toMeasurable Q0 A0
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hQ0H : Q0 H ≤ ENNReal.ofReal δ := by rw [measure_toMeasurable]; exact h0
  have hHc : Hᶜ ⊆ A1 := by
    intro y hy
    rcases hcov y with h | h
    · exact absurd (subset_toMeasurable Q0 A0 h) hy
    · exact h
  set c : ENNReal := ((n * n - n : ℕ) : ENNReal) * (K * ENNReal.ofReal (1 / K) ^ 2)
  have hz1 : ∀ z, (1 : ENNReal) ≤
      Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) H + ENNReal.ofReal δ := by
    intro z
    rw [← measure_univ (μ := Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z))),
      ← measure_add_measure_compl hH]
    gcongr
    exact (measure_mono hHc).trans (h1 z)
  have hsum := sum_measure_le (n := n) hK H hH
  have key : (2 : ENNReal) ^ K * 1 ≤ 2 ^ K * (ENNReal.ofReal δ + c + ENNReal.ofReal δ) := by
    calc (2 : ENNReal) ^ K * 1 = ∑ _z : Fin K → Bool, (1 : ENNReal) := by simp
      _ ≤ ∑ z : Fin K → Bool,
            (Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) H + ENNReal.ofReal δ) :=
          Finset.sum_le_sum fun z _ => hz1 z
      _ = ∑ z : Fin K → Bool, Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) H +
            2 ^ K * ENNReal.ofReal δ := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ (2 ^ K * Q0 H + ∑ z : Fin K → Bool,
            Measure.pi (fun _ : Fin n => volume.withDensity (rhoZ K z)) (Bset K n)) +
            2 ^ K * ENNReal.ofReal δ := by gcongr
      _ ≤ (2 ^ K * ENNReal.ofReal δ + ∑ _z : Fin K → Bool, c) + 2 ^ K * ENNReal.ofReal δ := by
          gcongr with z
          exact measure_Bset_le hK z
      _ = 2 ^ K * (ENNReal.ofReal δ + c + ENNReal.ofReal δ) := by simp; ring
  rw [ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at key
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hc : c = ENNReal.ofReal (((n * n - n : ℕ) : ℝ) / K) := by
    simp only [c]
    rw [← ENNReal.ofReal_natCast (n * n - n), ← ENNReal.ofReal_natCast K,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hc, ← ENNReal.ofReal_add hδ (by positivity), ← ENNReal.ofReal_add (by positivity) hδ] at key
  have := ENNReal.ofReal_lt_one.2 (show δ + ((n * n - n : ℕ) : ℝ) / K + δ < 1 by linarith)
  exact absurd key (not_le.2 this)

/-! ## The counterexample data -/

noncomputable def theta0 (K : ℕ) : Tuple (Rd 0) := cTuple 0 (uD K)
noncomputable def thetaZ (K : ℕ) (z : Fin K → Bool) : Tuple (Rd 0) := cTuple 1 (qD K z)
def FF : Set (Rd 0 → ℝ) := {fun _ => 0, fun _ => 1}
def SSel : Set (Rd 0 → ℝ → ℝ) := {fun _ _ => 1}
noncomputable def DD : Set (Measure (Rd 0)) := {Measure.dirac 0}
noncomputable def QQ (K : ℕ) : Set (ℝ → ℝ) := insert (uD K) (Set.range (qD K))
noncomputable def ThetaC (K : ℕ) : Set (Tuple (Rd 0)) := insert (theta0 K) (Set.range (thetaZ K))
noncomputable def muY (K : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * (K : ℝ) + 2)) • (volume : Measure ℝ).restrict (Set.Ico (-1 : ℝ) (2 * (K : ℝ) + 1))
noncomputable def muC (K : ℕ) : Measure (Rd 0 × ℝ) := (Measure.dirac 0).prod (muY K)
noncomputable def RR (ε : ℝ) : ℝ := if 0 < ε ∧ ε ≤ 1 then 1 else 0

lemma stepDens_le {c : ℝ} (hc : 0 ≤ c) (J : Finset ℤ) (t : ℝ) : stepDens c J t ≤ c := by
  unfold stepDens; split_ifs <;> linarith

lemma stepDens_ne_zero {c : ℝ} {J : Finset ℤ} {t : ℝ} (h : stepDens c J t ≠ 0) : ⌊t⌋ ∈ J := by
  unfold stepDens at h; split_ifs at h with hh
  · exact hh
  · exact absurd rfl h

lemma floor_range {x : ℝ} {K : ℕ} (h0 : 0 ≤ ⌊x⌋) (h1 : ⌊x⌋ < 2 * (K : ℤ)) :
    0 ≤ x ∧ x < 2 * K := by
  refine ⟨Int.floor_nonneg.1 h0, ?_⟩
  have := Int.floor_lt.1 h1
  push_cast at this; exact this

lemma hQQ {K : ℕ} (hK : 1 ≤ K) (q : ℝ → ℝ) (hq : q ∈ QQ K) :
    IsProbDensity q ∧ (∀ t, q t ≤ 1 / K) ∧ (∀ t, q t ≠ 0 → t ∈ Set.Ico (-1 : ℝ) (2 * K)) ∧
      TranslationLipschitz 2 q := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rcases hq with rfl | ⟨z, rfl⟩
  · refine ⟨isProbDensity_uD hK, fun t => ?_, fun t ht => ?_, ?_⟩
    · refine (stepDens_le (by positivity) _ t).trans ?_
      rw [div_le_div_iff₀ (by positivity) hKpos]; linarith
    · have := Finset.mem_Ico.1 (stepDens_ne_zero ht)
      have := floor_range this.1 this.2
      constructor <;> linarith
    · apply translationLipschitz_stepDens (by positivity)
      rw [card_Ico2K]; push_cast
      rw [div_mul_eq_mul_div, one_mul, div_self (by positivity)]
  · refine ⟨isProbDensity_qD hK z, fun t => stepDens_le (by positivity) _ _, fun t ht => ?_, ?_⟩
    · have := SS_range (stepDens_ne_zero ht)
      have := floor_range this.1 this.2
      constructor <;> linarith
    · apply translationLipschitz_shift
      apply translationLipschitz_stepDens (by positivity)
      rw [card_SS, div_mul_eq_mul_div, one_mul, div_self (by positivity)]

lemma withDensity_smooth_le (ρ : ℝ → ℝ) (c : ℝ) (W : Set ℝ) (hW : MeasurableSet W)
    (hle : ∀ y, ρ y ≤ c) (hsupp : ∀ y, ρ y ≠ 0 → y ∈ W) (B : Set ℝ) (hB : MeasurableSet B) :
    volume.withDensity (fun y => ENNReal.ofReal (ρ y)) B ≤ ENNReal.ofReal c * volume (W ∩ B) := by
  rw [withDensity_apply _ hB]
  calc ∫⁻ y in B, ENNReal.ofReal (ρ y) ≤ ∫⁻ y in B, W.indicator (fun _ => ENNReal.ofReal c) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ W
        · rw [Set.indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (hle y)
        · rw [Set.indicator_of_notMem hy]
          have : ρ y = 0 := by by_contra h; exact hy (hsupp y h)
          rw [this]; simp
    _ = ENNReal.ofReal c * volume (W ∩ B) := by
        rw [lintegral_indicator_const hW, Measure.restrict_apply hW]

lemma muY_apply (K : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    muY K B = ENNReal.ofReal (1 / (2 * K + 2)) * volume (B ∩ Set.Ico (-1) (2 * K + 1)) := by
  rw [muY, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]

lemma isProb_muY (K : ℕ) : IsProbabilityMeasure (muY K) := by
  constructor
  rw [muY_apply K _ MeasurableSet.univ, Set.univ_inter, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (1 / (2 * (K : ℝ) + 2)) * (2 * K + 1 - -1) = 1 by field_simp; ring]
  simp

lemma isProb_muC (K : ℕ) : IsProbabilityMeasure (muC K) := by
  haveI := isProb_muY K
  unfold muC; infer_instance

lemma muC_fst (K : ℕ) : (muC K).map Prod.fst = Measure.dirac 0 := by
  haveI := isProb_muY K
  rw [muC, Measure.map_fst_prod]; simp

lemma muC_snd (K : ℕ) : (muC K).map Prod.snd = muY K := by
  haveI := isProb_muY K
  rw [muC, Measure.map_snd_prod]; simp

lemma muC_apply (K : ℕ) (A : Set (Rd 0 × ℝ)) (hA : MeasurableSet A) :
    muC K A = muY K (Prod.mk 0 ⁻¹' A) := by
  haveI := isProb_muY K
  rw [muC, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hA]

lemma jointLaw_const (a : ℝ) (q : ℝ → ℝ) (hq : IsProbDensity q) :
    jointLaw (fun _ : Rd 0 => a) (Measure.dirac 0) q =
      (volume.withDensity (fun y => ENNReal.ofReal (q (y - a)))).map (Prod.mk 0) := by
  haveI := isProb_noiseLaw hq
  unfold jointLaw
  have hm : Measurable (fun p : Rd 0 × ℝ => (p.1, (fun _ : Rd 0 => a) p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_const.add measurable_snd)
  rw [Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  have := map_add_withDensity (fun t => ENNReal.ofReal (q t)) (ENNReal.measurable_ofReal.comp hq.1) a
  rw [← this, Measure.map_map measurable_prodMk_left (measurable_const_add a)]
  rfl

lemma hA1 {K : ℕ} (hK : 1 ≤ K) : Assumption1 FF DD (QQ K) (muC K) (1 / 4) 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hWm : MeasurableSet (Set.Ico (-1 : ℝ) (2 * K + 1)) := measurableSet_Ico
  have hcoef : ∀ C : ℝ, 4 ≤ C → ENNReal.ofReal (1 / K) ≤ ENNReal.ofReal C * ENNReal.ofReal (1 / (2 * K + 2)) := by
    intro C hC
    rw [← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, div_le_div_iff₀ hKpos (by positivity)]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν hν A _
    rw [hν, muC_fst]
    refine le_mul_of_one_le_left (by simp) ?_
    rw [ENNReal.one_le_ofReal]; norm_num
  · intro q hq A hA
    obtain ⟨hqd, hle, hsupp, -⟩ := hQQ hK q hq
    rw [muC_snd, muY_apply K A hA]
    refine (withDensity_smooth_le q (1 / K) _ hWm hle
      (fun y hy => by have := hsupp y hy; exact ⟨this.1, by linarith [this.2]⟩) A hA).trans ?_
    rw [Set.inter_comm, ← mul_assoc]
    gcongr
    exact hcoef _ (by norm_num)
  · intro q hq; exact (hQQ hK q hq).2.2.2
  · intro f hf ν hν q hq A hA
    obtain ⟨hqd, hle, hsupp, -⟩ := hQQ hK q hq
    rw [hν]
    have ha : ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ f = fun _ => a := by
      rcases hf with rfl | rfl
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    obtain ⟨a, ha01, rfl⟩ := ha
    rw [jointLaw_const a q hqd, Measure.map_apply measurable_prodMk_left hA, muC_apply K A hA,
      muY_apply K _ (measurable_prodMk_left hA)]
    refine (withDensity_smooth_le (fun y => q (y - a)) (1 / K) _ hWm (fun y => hle _)
      (fun y hy => by have := hsupp _ hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩)
      _ (measurable_prodMk_left hA)).trans ?_
    rw [Set.inter_comm, ← mul_assoc]
    gcongr
    exact hcoef _ (by norm_num)

lemma hcl {K : ℕ} (hK : 1 ≤ K) : ClassesWF FF SSel DD (QQ K) := by
  refine ⟨fun f hf => ?_, fun s hs => ?_, fun μ hμ => ?_, fun q hq => (hQQ hK q hq).1⟩
  · rcases hf with rfl | rfl <;> exact measurable_const
  · change s = fun _ _ => 1 at hs; subst hs
    exact ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  · change μ = Measure.dirac 0 at hμ; subst hμ; infer_instance

lemma hsub (K : ℕ) : ThetaC K ⊆ cartesian FF SSel DD (QQ K) := by
  rintro θ (rfl | ⟨z, rfl⟩)
  · exact ⟨Set.mem_insert _ _, Set.mem_singleton _, Set.mem_singleton _, Set.mem_insert _ _⟩
  · exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_singleton _, Set.mem_singleton _,
      Set.mem_insert_of_mem _ ⟨z, rfl⟩⟩

lemma l1Sep_const (a b : ℝ) :
    l1Sep (Measure.dirac (0 : Rd 0)) (fun _ => a) (fun _ => b) = ENNReal.ofReal |a - b| := by
  simp [l1Sep, lintegral_dirac]

lemma disc_ge (K : ℕ) (hK : 1 ≤ K) (z : Fin K → Bool) (sw : Bool) :
    1 ≤ (if sw then discrepancy (Measure.dirac (0 : Rd 0)) (fun _ => 0) (fun _ _ => 1) (uD K)
      (fun _ => 1) (fun _ _ => 1) (qD K z) else discrepancy (Measure.dirac (0 : Rd 0)) (fun _ => 1)
      (fun _ _ => 1) (qD K z) (fun _ => 0) (fun _ _ => 1) (uD K)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hpt : ∀ y : ℝ, uD K y ≤ |uD K y - stepDens (1 / K) (SS K z) y| := by
    intro y
    by_cases hs : ⌊y⌋ ∈ SS K z
    · have hr := SS_range hs
      have hu : uD K y = 1 / (2 * K) := by
        unfold uD stepDens; rw [if_pos (Finset.mem_Ico.2 hr)]
      have hv : stepDens (1 / K) (SS K z) y = 1 / K := by unfold stepDens; rw [if_pos hs]
      rw [hu, hv, abs_sub_comm, abs_of_nonneg]
      · rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · have hv : stepDens (1 / K) (SS K z) y = 0 := by unfold stepDens; rw [if_neg hs]
      rw [hv, sub_zero]; exact le_abs_self _
  have hbase : (1 : ENNReal) ≤ ∫⁻ y, ENNReal.ofReal |uD K y - stepDens (1 / K) (SS K z) y| := by
    rw [← (isProbDensity_uD hK).2.2]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpt y)
  cases sw
  · simp only [Bool.false_eq_true, if_false, discrepancy, lintegral_dirac, obsKernel, one_mul, qD,
      sub_zero, sub_add_cancel]
    refine hbase.trans (le_of_eq ?_)
    congr 1; funext y; rw [abs_sub_comm]
  · simp only [if_true, discrepancy, lintegral_dirac, obsKernel, one_mul, qD, sub_zero,
      sub_add_cancel]
    exact hbase

lemma hC2 {K : ℕ} (hK : 1 ≤ K) : Condition2 (ThetaC K) RR := by
  refine ⟨fun ε _ => by unfold RR; split_ifs <;> norm_num, ?_⟩
  intro θ hθ θ' hθ' ε hε hsep
  unfold RR
  split_ifs with hε1
  · rw [ENNReal.ofReal_one]
    refine le_add_left ?_
    rcases hθ with rfl | ⟨z, rfl⟩ <;> rcases hθ' with rfl | ⟨z', rfl⟩
    · exfalso
      simp only [theta0, cTuple, l1Sep_const, sub_self, abs_zero, ENNReal.ofReal_zero] at hsep
      have := ENNReal.ofReal_eq_zero.1 (le_antisymm hsep bot_le); linarith [hε1.1]
    · exact disc_ge K hK z' true
    · exact disc_ge K hK z false
    · exfalso
      simp only [thetaZ, cTuple, l1Sep_const, sub_self, abs_zero, ENNReal.ofReal_zero] at hsep
      have := ENNReal.ofReal_eq_zero.1 (le_antisymm hsep bot_le); linarith [hε1.1]
  · simp

lemma selectionRate_cTuple (a : ℝ) (q : ℝ → ℝ) (hq : IsProbDensity q) :
    selectionRate (cTuple a q) = 1 := by
  haveI := isProb_noiseLaw hq
  have hm : Measurable (fun p : Rd 0 × ℝ => (p.1, (fun _ : Rd 0 => a) p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_const.add measurable_snd)
  simp only [selectionRate, cTuple, ENNReal.ofReal_one, lintegral_const, one_mul, jointLaw]
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

lemma coverNum_le {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) (H : Set α) (C : Finset α)
    (hC : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) : coverNum dist γ H ≤ C.card := by
  unfold coverNum; exact iInf₂_le C hC

lemma tvDistQ_junk (q : ℝ → ℝ) (hq : IsProbDensity q) : tvDistQ q (fun _ => 1) = 0 := by
  haveI := isProb_noiseLaw hq
  have hvol : noiseLaw (fun _ : ℝ => (1 : ℝ)) = volume := by simp [noiseLaw]
  unfold tvDistQ tvDist
  rw [hvol, Real.iSup_of_not_bddAbove, ENNReal.ofReal_zero]
  rintro ⟨M, hM⟩
  have h := hM (Set.mem_range_self (⟨Set.Ioo 0 (|M| + 2), measurableSet_Ioo⟩ :
    {E : Set ℝ // MeasurableSet E}))
  simp only at h
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [abs_nonneg M])] at h
  have h1 : (noiseLaw q (Set.Ioo 0 (|M| + 2))).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h2 := neg_abs_le ((noiseLaw q (Set.Ioo 0 (|M| + 2))).toReal - (|M| + 2 - 0))
  have h3 := le_abs_self M
  linarith

lemma coverProduct_le {K : ℕ} (hK : 1 ≤ K) (γ : ℝ) :
    coverProduct FF SSel DD (QQ K) (muC K) γ ≤ 2 := by
  classical
  have hγ : ∀ x : ENNReal, x = 0 → x ≤ ENNReal.ofReal γ := fun x hx => by rw [hx]; exact bot_le
  have hF : coverNum (l1Dist ((muC K).map Prod.fst)) γ FF ≤ 2 := by
    refine (coverNum_le _ γ FF {fun _ => 0, fun _ => 1} ?_).trans ?_
    · intro h hh
      refine ⟨h, ?_, hγ _ (by simp [l1Dist])⟩
      rcases hh with rfl | rfl <;> simp
    · exact_mod_cast Finset.card_le_two
  have hS : coverNum (l1DistSel (muC K)) γ SSel ≤ 1 := by
    refine (coverNum_le _ γ SSel {fun _ _ => 1} ?_).trans (by simp)
    intro h hh
    exact ⟨h, by change h = _ at hh; simp [hh], hγ _ (by simp [l1DistSel])⟩
  have hD : coverNum tvDistE γ DD ≤ 1 := by
    refine (coverNum_le _ γ DD {Measure.dirac 0} ?_).trans (by simp)
    intro h hh
    exact ⟨h, by change h = _ at hh; simp [hh],
      hγ _ (by simp [tvDistE, tvDist, Real.iSup_const_zero])⟩
  have hQ : coverNum tvDistQ γ (QQ K) ≤ 1 := by
    refine (coverNum_le _ γ (QQ K) {fun _ => 1} ?_).trans (by simp)
    intro h hh
    exact ⟨fun _ => 1, Finset.mem_singleton_self _, hγ _ (tvDistQ_junk h (hQQ hK h hh).1)⟩
  unfold coverProduct
  calc _ ≤ (2 : ℕ∞) * 1 * 1 * 1 := by gcongr
    _ = 2 := by simp

lemma pi_law_cTuple (n : ℕ) (a : ℝ) (q : ℝ → ℝ) (hq : IsProbDensity q) :
    Measure.pi (fun _ : Fin n => (cTuple a q).law) =
      (Measure.pi fun _ : Fin n => volume.withDensity (fun y => ENNReal.ofReal (q (y - a)))).map
        (fun y i => g0 (y i)) := by
  haveI := isProb_noiseLaw hq
  have hfin : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (q (y - a)))) := by
    have := map_add_withDensity (fun t => ENNReal.ofReal (q t)) (ENNReal.measurable_ofReal.comp hq.1) a
    rw [← this]
    change IsFiniteMeasure ((noiseLaw q).map (fun t => a + t))
    infer_instance
  rw [law_cTuple a q hq]
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => volume.withDensity (fun y => ENNReal.ofReal (q (y - a))))
    (f := fun _ => g0) (fun _ => measurable_g0.aemeasurable)).symm

/-- The statement of Theorem 4.3. -/
def Goal43 : Prop := ∀ {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q)
    (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ] (σ L : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : 0 < L) (hA1 : Assumption1 F D Q μ σ L) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ → ℝ) (hC2 : Condition2 Θ R),
    ∃ est : ℝ → (n : ℕ) → (Fin n → Rd d × Option ℝ) → (Rd d → ℝ),
      ∀ ε δ : ℝ, 0 < ε → ε < η / 2 → 0 < δ → δ < 1 → 0 < R ε →
        ∀ n : ℕ, coverProduct F S D Q μ (η * R ε / thm43Constant σ L) ≠ ⊤ →
          2048 * Real.log (2 * ((coverProduct F S D Q μ (η * R ε / thm43Constant σ L)).toNat : ℝ)
            / δ) / R ε ^ 2 ≤ n →
          ∀ θ ∈ Θ, ENNReal.ofReal η ≤ selectionRate θ →
            Measure.pi (fun _ : Fin n => θ.law)
                {S' | ENNReal.ofReal ε < ∫⁻ x, ENNReal.ofReal |θ.f x - est ε n S' x| ∂θ.D}
              ≤ ENNReal.ofReal δ

lemma bound_aux (N : ℕ) (hN : 18432 ≤ N) (M : ℕ∞) (hM : M ≤ 2) :
    2048 * Real.log (2 * (M.toNat : ℝ) / (2 / 5)) / RR (1 / 8) ^ 2 ≤ (N : ℝ) := by
  have hR : RR (1 / 8) = 1 := by unfold RR; rw [if_pos (by norm_num)]
  rw [hR, one_pow, div_one]
  have hMn : M.toNat ≤ 2 := by
    have := ENat.toNat_le_toNat hM (by simp); simpa using this
  have hm : (M.toNat : ℝ) ≤ 2 := by exact_mod_cast hMn
  have hlog : Real.log (2 * (M.toNat : ℝ) / (2 / 5)) ≤ 9 := by
    rcases Nat.eq_zero_or_pos M.toNat with h0 | h0
    · rw [h0]; simp
    · have hpos : 0 < 2 * (M.toNat : ℝ) / (2 / 5) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : 2 * (M.toNat : ℝ) / (2 / 5) = 5 * M.toNat := by ring
      linarith
  have : (18432 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma main_false (K N : ℕ) (hK : 1 ≤ K) (hN : 18432 ≤ N)
    (hnum : 2 * (2 / 5 : ℝ) + ((N * N - N : ℕ) : ℝ) / K < 1) (h : Goal43) : False := by
  obtain ⟨est, hest⟩ := @h 0 FF SSel DD (QQ K) (hcl hK) (ThetaC K) (hsub K) (muC K) (isProb_muC K)
    (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num) (hA1 hK) (1 / 2) (by norm_num) (by norm_num)
    RR (hC2 hK)
  have hR : RR (1 / 8) = 1 := by unfold RR; rw [if_pos (by norm_num)]
  have hfin := hest (1 / 8) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hR]; norm_num) N (ne_top_of_le_ne_top (by simp) (coverProduct_le hK _))
    (bound_aux N hN _ (coverProduct_le hK _))
  set G : (Fin N → ℝ) → (Fin N → Rd 0 × Option ℝ) := fun y i => g0 (y i) with hGdef
  have hG : Measurable G := measurable_pi_lambda _ (fun i => measurable_g0.comp (measurable_pi_apply i))
  set A0 : Set (Fin N → ℝ) := G ⁻¹' {S' | ENNReal.ofReal (1 / 8) < ∫⁻ x,
    ENNReal.ofReal |(fun _ : Rd 0 => (0 : ℝ)) x - est (1 / 8) N S' x| ∂(Measure.dirac 0)}
  set A1 : Set (Fin N → ℝ) := G ⁻¹' {S' | ENNReal.ofReal (1 / 8) < ∫⁻ x,
    ENNReal.ofReal |(fun _ : Rd 0 => (1 : ℝ)) x - est (1 / 8) N S' x| ∂(Measure.dirac 0)}
  have h0 : Measure.pi (fun _ : Fin N => volume.withDensity (rho0 K)) A0 ≤ ENNReal.ofReal (2 / 5) := by
    have := hfin (theta0 K) (Set.mem_insert _ _)
      (by rw [theta0, selectionRate_cTuple 0 _ (isProbDensity_uD hK)]; simp)
    rw [theta0, pi_law_cTuple N 0 (uD K) (isProbDensity_uD hK)] at this
    exact (Measure.le_map_apply hG.aemeasurable _).trans this
  have h1 : ∀ z, Measure.pi (fun _ : Fin N => volume.withDensity (rhoZ K z)) A1 ≤
      ENNReal.ofReal (2 / 5) := by
    intro z
    have := hfin (thetaZ K z) (Set.mem_insert_of_mem _ ⟨z, rfl⟩)
      (by rw [thetaZ, selectionRate_cTuple 1 _ (isProbDensity_qD hK z)]; simp)
    rw [thetaZ, pi_law_cTuple N 1 (qD K z) (isProbDensity_qD hK z)] at this
    exact (Measure.le_map_apply hG.aemeasurable _).trans this
  have hcov : ∀ y, y ∈ A0 ∨ y ∈ A1 := by
    intro y
    simp only [A0, A1, Set.mem_preimage, Set.mem_setOf_eq, lintegral_dirac]
    by_cases hc : ENNReal.ofReal (1 / 8) < ENNReal.ofReal |0 - est (1 / 8) N (G y) 0|
    · exact Or.inl hc
    · right
      rw [not_lt, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hc
      have hv := abs_le.1 hc
      have hlt : (1 : ℝ) / 8 < |1 - est (1 / 8) N (G y) 0| := by
        rw [lt_abs]; left; linarith [hv.1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlt
  exact lecam_core hK (2 / 5) (by norm_num) hnum A0 A1 hcov h0 h1

end SBR43C

open SelectionBiasReg

theorem solution : ¬ (∀ {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q)
    (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ] (σ L : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : 0 < L) (hA1 : Assumption1 F D Q μ σ L) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ → ℝ) (hC2 : Condition2 Θ R),
    ∃ est : ℝ → (n : ℕ) → (Fin n → Rd d × Option ℝ) → (Rd d → ℝ),
      ∀ ε δ : ℝ, 0 < ε → ε < η / 2 → 0 < δ → δ < 1 → 0 < R ε →
        ∀ n : ℕ, coverProduct F S D Q μ (η * R ε / thm43Constant σ L) ≠ ⊤ →
          2048 * Real.log (2 * ((coverProduct F S D Q μ (η * R ε / thm43Constant σ L)).toNat : ℝ)
            / δ) / R ε ^ 2 ≤ n →
          ∀ θ ∈ Θ, ENNReal.ofReal η ≤ selectionRate θ →
            Measure.pi (fun _ : Fin n => θ.law)
                {S' | ENNReal.ofReal ε < ∫⁻ x, ENNReal.ofReal |θ.f x - est ε n S' x| ∂θ.D}
              ≤ ENNReal.ofReal δ) :=
  fun h => SBR43C.main_false (10 ^ 10) 20000 (by norm_num) (by norm_num) (by norm_num) h
