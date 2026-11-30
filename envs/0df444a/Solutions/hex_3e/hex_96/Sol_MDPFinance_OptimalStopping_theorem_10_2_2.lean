-- Prove2me | solution 1 for MDPFinance.OptimalStopping.theorem_10_2_2
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T01:27:04.139893+00:00
-- url     : https://prove2.me/submissions/64464dfc-3ea9-4aaa-866a-0fffdd92fbee

import Mathlib
import Definitions.hex_52.hex_37.Def_MDPFinance_OptimalStopping_Stationary



open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OSAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

/-- prepend a point to a path -/
def cons (x : E) (w : ℕ → E) : ℕ → E := fun i => match i with
  | 0 => x
  | k + 1 => w k

@[simp] lemma cons_zero (x : E) (w : ℕ → E) : cons x w 0 = x := rfl
@[simp] lemma cons_succ (x : E) (w : ℕ → E) (k : ℕ) : cons x w (k + 1) = w k := rfl

lemma cons_meas (x : E) : Measurable (cons x) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  cases i with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

def box (m : ℕ) (B : ℕ → Set E) : Set (ℕ → E) := {w | ∀ i ≤ m, w i ∈ B i}

def boxes (E : Type*) [MeasurableSpace E] : Set (Set (ℕ → E)) :=
  {S | ∃ m B, (∀ i, MeasurableSet (B i)) ∧ S = box m B}

lemma box_meas (m : ℕ) (B : ℕ → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (box m B) := by
  have : box m B = ⋂ i ∈ Finset.range (m + 1), (fun w : ℕ → E => w i) ⁻¹' B i := by
    ext w; simp [box, Nat.lt_succ_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ (fun i _ => (measurable_pi_apply i) (hB i))

lemma boxes_pi : IsPiSystem (boxes E) := by
  rintro _ ⟨m1, B1, hB1, rfl⟩ _ ⟨m2, B2, hB2, rfl⟩ _
  refine ⟨max m1 m2, fun i => (if i ≤ m1 then B1 i else univ) ∩ (if i ≤ m2 then B2 i else univ),
    fun i => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · split_ifs; exacts [hB1 i, MeasurableSet.univ]
    · split_ifs; exacts [hB2 i, MeasurableSet.univ]
  · ext w
    simp only [box, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      constructor
      · split_ifs with h; exacts [h1 i h, mem_univ _]
      · split_ifs with h; exacts [h2 i h, mem_univ _]
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := (h i (le_max_of_le_left hi)).1; rwa [if_pos hi] at this
      · have := (h i (le_max_of_le_right hi)).2; rwa [if_pos hi] at this

lemma boxes_gen : (MeasurableSpace.pi : MeasurableSpace (ℕ → E)) =
    MeasurableSpace.generateFrom (boxes E) := by
  apply le_antisymm
  · refine iSup_le (fun i => ?_)
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨i, fun j => if j = i then A else univ, fun j => ?_, ?_⟩
    · show MeasurableSet (if j = i then A else univ)
      split_ifs; exacts [hA, MeasurableSet.univ]
    · ext w
      simp only [mem_preimage, box, mem_setOf_eq]
      constructor
      · intro h j _
        split_ifs with hj
        · subst hj; exact h
        · exact mem_univ _
      · intro h
        have := h i le_rfl
        rwa [if_pos rfl] at this
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, B, hB, rfl⟩
    exact box_meas m B hB

lemma cyl_meas (P : StoppingProblem E N) (m : ℕ) : ∀ (t : ℕ) (B : ℕ → Set E),
    (∀ i, MeasurableSet (B i)) → Measurable (P.cyl t m B) := by
  induction m with
  | zero => intro t B _; exact measurable_const
  | succ m ih =>
    intro t B hB
    have hf := ih (t + 1) (fun i => B (i + 1)) (fun i => hB (i + 1))
    have : P.cyl t (m + 1) B = fun x =>
        ∫⁻ y, (B 0).indicator (P.cyl (t + 1) m (fun i => B (i + 1))) y ∂(P.QX t x) := by
      funext x
      rw [StoppingProblem.cyl, lintegral_indicator (hB 0)]
    rw [this]
    exact (Measure.measurable_lintegral (hf.indicator (hB 0))).comp (P.QX_meas t)

variable {P : StoppingProblem E N} {Pr : ℕ → E → Measure (ℕ → E)}

lemma pr_box (hPr : P.IsPathLaw Pr) (n : ℕ) (x : E) (m : ℕ) (B : ℕ → Set E)
    (hB : ∀ i, MeasurableSet (B i)) :
    Pr n x (box m B) = (B 0).indicator (fun y => P.cyl n m (fun i => B (i + 1)) y) x :=
  hPr.2 n x m B hB

lemma pr_meas (hPr : P.IsPathLaw Pr) (n : ℕ) : Measurable (Pr n) := by
  haveI := hPr.1
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  induction S, hS using MeasurableSpace.induction_on_inter boxes_gen boxes_pi with
  | empty => simp
  | basic t ht =>
    obtain ⟨m, B, hB, rfl⟩ := ht
    have : (fun y => Pr n y (box m B)) =
        (B 0).indicator (fun y => P.cyl n m (fun i => B (i + 1)) y) := by
      funext y; exact pr_box hPr n y m B hB
    rw [this]
    exact (cyl_meas P m n _ (fun i => hB (i + 1))).indicator (hB 0)
  | compl t htm ih =>
    have : (fun y => Pr n y tᶜ) = fun y => 1 - Pr n y t := by
      funext y; rw [measure_compl htm (measure_ne_top _ _), measure_univ]
    rw [this]; exact measurable_const.sub ih
  | iUnion f hd hfm ih =>
    have : (fun y => Pr n y (⋃ i, f i)) = fun y => ∑' i, Pr n y (f i) := by
      funext y; exact measure_iUnion hd hfm
    rw [this]; exact Measurable.ennreal_tsum ih

open scoped Classical in
lemma cons_box_zero (x : E) (B : ℕ → Set E) :
    cons x ⁻¹' box 0 B = if x ∈ B 0 then univ else ∅ := by
  ext w; split_ifs with h <;> simp [box, h]

open scoped Classical in
lemma cons_box_succ (x : E) (m : ℕ) (B : ℕ → Set E) :
    cons x ⁻¹' box (m + 1) B = if x ∈ B 0 then box m (fun i => B (i + 1)) else ∅ := by
  ext w
  split_ifs with h
  · simp only [mem_preimage, box, mem_setOf_eq]
    constructor
    · intro hw i hi; exact hw (i + 1) (by omega)
    · intro hw i hi
      cases i with
      | zero => exact h
      | succ k => exact hw k (by omega)
  · simp only [mem_preimage, box, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, by omega, h⟩

/-- Markov property: `Pr n x` is `x` followed by a path drawn from `∫ Q_n(x,dy) Pr (n+1) y`. -/
lemma markov (hPr : P.IsPathLaw Pr) (n : ℕ) (x : E) :
    Pr n x = (P.QX n x).bind (fun y => (Pr (n + 1) y).map (cons x)) := by
  haveI := hPr.1
  haveI := P.QX_prob n x
  have hκ : Measurable (fun y => (Pr (n + 1) y).map (cons x)) :=
    (Measure.measurable_map _ (cons_meas x)).comp (pr_meas hPr (n + 1))
  have hbind : ∀ S, MeasurableSet S →
      (P.QX n x).bind (fun y => (Pr (n + 1) y).map (cons x)) S
        = ∫⁻ y, Pr (n + 1) y (cons x ⁻¹' S) ∂(P.QX n x) := by
    intro S hS
    rw [Measure.bind_apply hS hκ.aemeasurable]
    congr 1; funext y; rw [Measure.map_apply (cons_meas x) hS]
  refine ext_of_generate_finite (boxes E) boxes_gen boxes_pi ?_ ?_
  · rintro _ ⟨m, B, hB, rfl⟩
    rw [hbind _ (box_meas m B hB), pr_box hPr n x m B hB]
    cases m with
    | zero =>
      rw [cons_box_zero]
      split_ifs with h
      · simp [h, StoppingProblem.cyl]
      · simp [h]
    | succ m =>
      rw [cons_box_succ]
      split_ifs with h
      · rw [indicator_of_mem h, StoppingProblem.cyl]
        simp_rw [pr_box hPr (n + 1) _ m _ (fun i => hB (i + 1))]
        rw [lintegral_indicator (hB 1)]
      · simp [h]
  · rw [hbind _ MeasurableSet.univ]
    simp

lemma markov_lintegral (hPr : P.IsPathLaw Pr) (n : ℕ) (x : E) {F : (ℕ → E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ w, F w ∂(Pr n x) = ∫⁻ y, ∫⁻ w, F (cons x w) ∂(Pr (n + 1) y) ∂(P.QX n x) := by
  have hκ : Measurable (fun y => (Pr (n + 1) y).map (cons x)) :=
    (Measure.measurable_map _ (cons_meas x)).comp (pr_meas hPr (n + 1))
  conv_lhs => rw [markov hPr n x]
  rw [Measure.lintegral_bind hκ.aemeasurable hF.aemeasurable]
  congr 1; funext y
  rw [lintegral_map hF (cons_meas x)]

end OSAux

open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OSAux
open MDPFinance.OptimalStopping

lemma pp (r : ℝ) : ((r : EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h
  · have : (r : EReal) ⊔ 0 = 0 := sup_of_le_right (by exact_mod_cast h)
    rw [this, ENNReal.ofReal_of_nonpos h]; simp
  · have : (r : EReal) ⊔ 0 = r := sup_of_le_left (by exact_mod_cast h)
    rw [this, EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

lemma pn (r : ℝ) : ((-(r : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-r) := by
  rw [← EReal.coe_neg, pp]

lemma ereal_real {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    erealIntegral μ (fun w => (f w : EReal)) =
      ((∫⁻ w, ENNReal.ofReal (f w) ∂μ : ℝ≥0∞) : EReal) +
        -((∫⁻ w, ENNReal.ofReal (-f w) ∂μ : ℝ≥0∞) : EReal) := by
  unfold erealIntegral
  simp_rw [pp, pn]

lemma ereal_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {v w : α → EReal}
    (h : ∀ a, v a ≤ w a) : erealIntegral μ v ≤ erealIntegral μ w := by
  unfold erealIntegral
  refine add_le_add ?_ ?_
  · exact_mod_cast lintegral_mono (fun a => EReal.toENNReal_le_toENNReal (sup_le_sup_right (h a) 0))
  · rw [EReal.neg_le_neg_iff]
    exact_mod_cast lintegral_mono (fun a => EReal.toENNReal_le_toENNReal
      (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h a)) 0))

lemma ennreal_ereal_sub (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    (A : EReal) + -(B : EReal) = ((A.toReal - B.toReal : ℝ) : EReal) := by
  rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB]
  norm_cast

lemma ereal_const {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (c : ℝ) : erealIntegral μ (fun _ => (c : EReal)) = c := by
  rw [ereal_real μ (fun _ => c)]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [ennreal_ereal_sub _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  congr 1
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total c 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma ereal_shift {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (c : ℝ) (f : α → ℝ) (hf : Measurable f) :
    erealIntegral μ (fun w => ((c + f w : ℝ) : EReal)) = (c : EReal) + erealIntegral μ (fun w => (f w : EReal)) := by
  rw [ereal_real, ereal_real]
  set A := ∫⁻ w, ENNReal.ofReal (f w) ∂μ
  set B := ∫⁻ w, ENNReal.ofReal (-f w) ∂μ
  set A' := ∫⁻ w, ENNReal.ofReal (c + f w) ∂μ
  set B' := ∫⁻ w, ENNReal.ofReal (-(c + f w)) ∂μ
  have h1 : A' ≤ ENNReal.ofReal c + A := by
    calc A' ≤ ∫⁻ w, (ENNReal.ofReal c + ENNReal.ofReal (f w)) ∂μ :=
          lintegral_mono (fun w => ENNReal.ofReal_add_le)
      _ = ENNReal.ofReal c + A := by
          rw [lintegral_add_left measurable_const]; simp only [lintegral_const, measure_univ, mul_one]; rfl
  have h2 : A ≤ A' + ENNReal.ofReal (-c) := by
    calc A ≤ ∫⁻ w, (ENNReal.ofReal (c + f w) + ENNReal.ofReal (-c)) ∂μ :=
          lintegral_mono (fun w => by
            have := ENNReal.ofReal_add_le (p := c + f w) (q := -c)
            rwa [show c + f w + -c = f w by ring] at this)
      _ = A' + ENNReal.ofReal (-c) := by
          rw [lintegral_add_right _ measurable_const]; simp only [lintegral_const, measure_univ, mul_one]; rfl
  have h3 : B' ≤ ENNReal.ofReal (-c) + B := by
    calc B' ≤ ∫⁻ w, (ENNReal.ofReal (-c) + ENNReal.ofReal (-f w)) ∂μ :=
          lintegral_mono (fun w => by
            have := ENNReal.ofReal_add_le (p := -c) (q := -f w)
            rwa [show -c + -f w = -(c + f w) by ring] at this)
      _ = ENNReal.ofReal (-c) + B := by
          rw [lintegral_add_left measurable_const]; simp only [lintegral_const, measure_univ, mul_one]; rfl
  have h4 : B ≤ B' + ENNReal.ofReal c := by
    calc B ≤ ∫⁻ w, (ENNReal.ofReal (-(c + f w)) + ENNReal.ofReal c) ∂μ :=
          lintegral_mono (fun w => by
            have := ENNReal.ofReal_add_le (p := -(c + f w)) (q := c)
            rwa [show -(c + f w) + c = -f w by ring] at this)
      _ = B' + ENNReal.ofReal c := by
          rw [lintegral_add_right _ measurable_const]; simp only [lintegral_const, measure_univ, mul_one]; rfl
  by_cases hA : A = ⊤
  · have hA' : A' = ⊤ := by
      by_contra h
      have : A' + ENNReal.ofReal (-c) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h, ENNReal.ofReal_ne_top⟩
      exact this (top_le_iff.1 (hA ▸ h2))
    by_cases hB : B = ⊤
    · have hB' : B' = ⊤ := by
        by_contra h
        have : B' + ENNReal.ofReal c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h, ENNReal.ofReal_ne_top⟩
        exact this (top_le_iff.1 (hB ▸ h4))
      rw [hA, hA', hB, hB']; simp
    · have hB' : B' ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hB⟩) h3
      rw [hA, hA', ← EReal.coe_ennreal_toReal hB, ← EReal.coe_ennreal_toReal hB']
      simp only [EReal.coe_ennreal_top]
      rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.top_add_coe, EReal.top_add_coe,
        EReal.coe_add_top]
  · have hA' : A' ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hA⟩) h1
    by_cases hB : B = ⊤
    · have hB' : B' = ⊤ := by
        by_contra h
        have : B' + ENNReal.ofReal c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h, ENNReal.ofReal_ne_top⟩
        exact this (top_le_iff.1 (hB ▸ h4))
      rw [hB, hB', ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hA']
      simp only [EReal.coe_ennreal_top, EReal.neg_top, EReal.add_bot]
    · have hB' : B' ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hB⟩) h3
      rw [ennreal_ereal_sub _ _ hA' hB', ennreal_ereal_sub _ _ hA hB]
      norm_cast
      -- integrability
      have hfi : Integrable f μ := by
        refine ⟨hf.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        calc ∫⁻ w, ‖f w‖ₑ ∂μ ≤ ∫⁻ w, (ENNReal.ofReal (f w) + ENNReal.ofReal (-f w)) ∂μ := by
              refine lintegral_mono (fun w => ?_)
              rw [Real.enorm_eq_ofReal_abs]
              rcases le_total (f w) 0 with h | h
              · rw [abs_of_nonpos h]; exact le_add_self
              · rw [abs_of_nonneg h]; exact le_self_add
          _ = A + B := lintegral_add_left (hf.ennreal_ofReal) _
          _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hA, lt_top_iff_ne_top.2 hB⟩
      have hcfi : Integrable (fun w => c + f w) μ := (integrable_const c).add hfi
      have e1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi
      have e2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hcfi
      rw [integral_add (integrable_const c) hfi, integral_const] at e2
      simp only [probReal_univ, smul_eq_mul, one_mul] at e2
      linarith

lemma pt_pos (a b : ℝ≥0∞) (ha : a ≠ ⊤) :
    (((a : EReal) - (b : EReal)) ⊔ 0).toENNReal = a - b := by
  by_cases hb : b = ⊤
  · subst hb
    rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal ha, EReal.sub_top]
    simp
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub, pp,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb]

lemma pt_neg (a b : ℝ≥0∞) (ha : a ≠ ⊤) :
    ((-((a : EReal) - (b : EReal))) ⊔ 0).toENNReal = b - a := by
  by_cases hb : b = ⊤
  · subst hb
    rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal ha, EReal.sub_top]
    simp [ENNReal.top_sub ha]
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub, pn,
      neg_sub, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb]

lemma ereal_sub_int {α : Type*} [MeasurableSpace α] (μ : Measure α) {a b : α → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hfin : ∫⁻ y, a y ∂μ ≠ ⊤) :
    erealIntegral μ (fun y => (a y : EReal) - (b y : EReal)) =
      ((∫⁻ y, a y ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ y, b y ∂μ : ℝ≥0∞) : EReal) := by
  have hae : ∀ᵐ y ∂μ, a y ≠ ⊤ := ae_lt_top' ha.aemeasurable hfin |>.mono (fun y h => h.ne)
  unfold erealIntegral
  have e1 : ∫⁻ y, (((a y : EReal) - (b y : EReal)) ⊔ 0).toENNReal ∂μ = ∫⁻ y, (a y - b y) ∂μ :=
    lintegral_congr_ae (hae.mono (fun y h => pt_pos _ _ h))
  have e2 : ∫⁻ y, ((-((a y : EReal) - (b y : EReal))) ⊔ 0).toENNReal ∂μ = ∫⁻ y, (b y - a y) ∂μ :=
    lintegral_congr_ae (hae.mono (fun y h => pt_neg _ _ h))
  rw [e1, e2]
  set X := ∫⁻ y, (a y - b y) ∂μ
  set Y := ∫⁻ y, (b y - a y) ∂μ
  set Ai := ∫⁻ y, a y ∂μ
  set Bi := ∫⁻ y, b y ∂μ
  have key : X + Bi = Y + Ai := by
    show ∫⁻ y, (a y - b y) ∂μ + ∫⁻ y, b y ∂μ = ∫⁻ y, (b y - a y) ∂μ + ∫⁻ y, a y ∂μ
    rw [← lintegral_add_left (f := fun y => a y - b y) (ha.sub hb) b,
      ← lintegral_add_left (f := fun y => b y - a y) (hb.sub ha) a]
    congr 1; funext y; rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]
  have hX : X ≤ Ai := lintegral_mono (fun y => tsub_le_self)
  have hXf : X ≠ ⊤ := ne_top_of_le_ne_top hfin hX
  rw [sub_eq_add_neg]
  by_cases hB : Bi = ⊤
  · have hY : Y = ⊤ := by
      by_contra h
      have : Y + Ai ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h, hfin⟩
      rw [← key, hB] at this; simp at this
    rw [hY, hB]
    simp only [EReal.coe_ennreal_top, EReal.neg_top, EReal.add_bot]
  · have hY : Y ≠ ⊤ := by
      intro h
      have : X + Bi ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hXf, hB⟩
      rw [key, h] at this; simp at this
    rw [ennreal_ereal_sub _ _ hXf hY, ennreal_ereal_sub _ _ hfin hB]
    congr 1
    have := congrArg ENNReal.toReal key
    rw [ENNReal.toReal_add hXf hB, ENNReal.toReal_add hY hfin] at this
    linarith

variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {P : StoppingProblem E N} {Pr : ℕ → E → Measure (ℕ → E)}

/-- Markov property for extended-real expectations of real rewards with integrable positive
part. -/
lemma ereal_markov (hPr : P.IsPathLaw Pr) (n : ℕ) (x : E) {F : (ℕ → E) → ℝ}
    (hF : Measurable F) (hfin : ∫⁻ w, ENNReal.ofReal (F w) ∂(Pr n x) ≠ ⊤) :
    erealIntegral (Pr n x) (fun w => (F w : EReal)) =
      erealIntegral (P.QX n x)
        (fun y => erealIntegral (Pr (n + 1) y) (fun w => (F (cons x w) : EReal))) := by
  have hFc : Measurable (fun w => F (cons x w)) := hF.comp (cons_meas x)
  have ha : Measurable (fun y => ∫⁻ w, ENNReal.ofReal (F (cons x w)) ∂(Pr (n + 1) y)) :=
    (Measure.measurable_lintegral hFc.ennreal_ofReal).comp (pr_meas hPr (n + 1))
  have hb : Measurable (fun y => ∫⁻ w, ENNReal.ofReal (-F (cons x w)) ∂(Pr (n + 1) y)) :=
    (Measure.measurable_lintegral hFc.neg.ennreal_ofReal).comp (pr_meas hPr (n + 1))
  have hin : ∀ y, erealIntegral (Pr (n + 1) y) (fun w => (F (cons x w) : EReal)) =
      ((∫⁻ w, ENNReal.ofReal (F (cons x w)) ∂(Pr (n + 1) y) : ℝ≥0∞) : EReal) -
        ((∫⁻ w, ENNReal.ofReal (-F (cons x w)) ∂(Pr (n + 1) y) : ℝ≥0∞) : EReal) := by
    intro y; rw [ereal_real, sub_eq_add_neg]
  simp_rw [hin]
  have m1 := markov_lintegral hPr n x hF.ennreal_ofReal
  have m2 := markov_lintegral hPr n x (F := fun w => ENNReal.ofReal (-F w)) hF.neg.ennreal_ofReal
  rw [ereal_sub_int _ ha hb (by rw [← m1]; exact hfin), ereal_real, ← m1, ← m2, sub_eq_add_neg]

end OSAux

open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OSAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E]

def proj (n : ℕ) (w : ℕ → E) : Fin (n + 1) → E := fun i => w i

lemma proj_meas (n : ℕ) : Measurable (proj (E := E) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply _)

lemma stop_set {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) (k : ℕ) :
    ∃ T : Set (Fin (k + 1) → E), MeasurableSet T ∧ {w | τ w ≤ (k : ℕ∞)} = proj k ⁻¹' T := by
  obtain ⟨T, hT, he⟩ := (MeasurableSpace.measurableSet_comap).1 (hτ k)
  exact ⟨T, hT, he.symm⟩

lemma stop_meas {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) (k : ℕ) :
    MeasurableSet {w | τ w ≤ (k : ℕ∞)} := by
  obtain ⟨T, hT, he⟩ := stop_set hτ k
  rw [he]; exact proj_meas k hT

lemma tau_meas {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) : Measurable τ := by
  refine measurable_to_countable' (fun e => ?_)
  induction e using ENat.recTopCoe with
  | top =>
    have : τ ⁻¹' {⊤} = (⋃ n : ℕ, {w | τ w ≤ (n : ℕ∞)})ᶜ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, not_exists, not_le]
      constructor
      · intro h n; rw [h]; exact ENat.coe_lt_top n
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
        exact absurd (h n) (by rw [← hn]; exact lt_irrefl _)
    rw [this]
    exact (MeasurableSet.iUnion (fun n => stop_meas hτ n)).compl
  | coe n =>
    cases n with
    | zero =>
      have : τ ⁻¹' {((0 : ℕ) : ℕ∞)} = {w | τ w ≤ ((0 : ℕ) : ℕ∞)} := by
        ext w; simp
      rw [this]; exact stop_meas hτ 0
    | succ n =>
      have : τ ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
          {w | τ w ≤ ((n + 1 : ℕ) : ℕ∞)} \ {w | τ w ≤ (n : ℕ∞)} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq, not_le]
        constructor
        · intro h; rw [h]; exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self n⟩
        · rintro ⟨h1, h2⟩
          induction h : τ w using ENat.recTopCoe with
          | top => rw [h] at h1; exact absurd h1 (by simp)
          | coe m =>
            rw [h] at h1 h2
            have h1' : m ≤ n + 1 := by exact_mod_cast h1
            have h2' : n < m := by exact_mod_cast h2
            have : m = n + 1 := by omega
            rw [this]
      rw [this]; exact (stop_meas hτ _).diff (stop_meas hτ _)

variable {N : ℕ}

noncomputable def G (P : StoppingProblem E N) (n : ℕ) (p : (ℕ → E) × ℕ∞) : ℝ :=
  match p.2 with
  | (m : ℕ) => (∑ k ∈ Finset.range m, P.c (n + k) (p.1 k)) + P.g (n + m) (p.1 m)
  | ⊤ => 0

lemma reward_eq (P : StoppingProblem E N) (n : ℕ) (τ : (ℕ → E) → ℕ∞) (w : ℕ → E) :
    P.rewardFrom n τ w = G P n (w, τ w) := by
  unfold StoppingProblem.rewardFrom G
  rcases τ w with _ | m <;> rfl

lemma reward_coe (P : StoppingProblem E N) (n : ℕ) (τ : (ℕ → E) → ℕ∞) (w : ℕ → E) (m : ℕ)
    (h : τ w = (m : ℕ∞)) :
    P.rewardFrom n τ w = (∑ k ∈ Finset.range m, P.c (n + k) (w k)) + P.g (n + m) (w m) := by
  rw [reward_eq, h]; rfl

lemma reward_meas (P : StoppingProblem E N) (n : ℕ) {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) :
    Measurable (fun w => P.rewardFrom n τ w) := by
  have hG : Measurable (G P n) := by
    refine measurable_from_prod_countable_left (fun e => ?_)
    induction e using ENat.recTopCoe with
    | top => exact measurable_const
    | coe m =>
      show Measurable (fun w : ℕ → E =>
        (∑ k ∈ Finset.range m, P.c (n + k) (w k)) + P.g (n + m) (w m))
      refine Measurable.add (Finset.measurable_sum _ (fun k _ => ?_)) ?_
      · exact (P.c_meas _).comp (measurable_pi_apply k)
      · exact (P.g_meas _).comp (measurable_pi_apply m)
  have : (fun w => P.rewardFrom n τ w) = G P n ∘ (fun w => (w, τ w)) := by
    funext w; exact reward_eq P n τ w
  rw [this]
  exact hG.comp (measurable_id.prodMk (tau_meas hτ))

/-! ## decomposition under `cons` -/

lemma proj_cons_zero (x : E) (w : ℕ → E) : proj 0 (cons x w) = fun _ => x := by
  funext i; fin_cases i; rfl

lemma zero_dich {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) (x : E) :
    (∀ w, τ (cons x w) = 0) ∨ (∀ w, τ (cons x w) ≠ 0) := by
  obtain ⟨T, _, he⟩ := stop_set hτ 0
  have key : ∀ w, (τ (cons x w) = 0 ↔ (fun _ => x : Fin 1 → E) ∈ T) := by
    intro w
    have : cons x w ∈ {w | τ w ≤ ((0 : ℕ) : ℕ∞)} ↔ cons x w ∈ proj 0 ⁻¹' T := by rw [he]
    simp only [mem_setOf_eq, mem_preimage, proj_cons_zero, Nat.cast_zero, nonpos_iff_eq_zero]
      at this
    exact this
  by_cases h : (fun _ => x : Fin 1 → E) ∈ T
  · left; intro w; exact (key w).2 h
  · right; intro w hw; exact h ((key w).1 hw)

noncomputable def tl (τ : (ℕ → E) → ℕ∞) (x : E) (w : ℕ → E) : ℕ∞ := τ (cons x w) - 1

lemma finCons_meas (x : E) (k : ℕ) :
    Measurable (fun f : Fin (k + 1) → E => (Fin.cons x f : Fin (k + 2) → E)) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply j

lemma proj_cons (x : E) (w : ℕ → E) (k : ℕ) :
    proj (k + 1) (cons x w) = (Fin.cons x (proj k w) : Fin (k + 2) → E) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Fin.cons_succ, proj, Fin.val_succ]; rfl

lemma tl_stop {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) (x : E) : IsStopTime (tl τ x) := by
  intro k
  obtain ⟨T, hT, he⟩ := stop_set hτ (k + 1)
  have : {w | tl τ x w ≤ (k : ℕ∞)} = proj k ⁻¹' ((fun f => (Fin.cons x f : Fin (k + 2) → E)) ⁻¹' T) := by
    ext w
    simp only [mem_setOf_eq, tl, mem_preimage]
    rw [tsub_le_iff_right, ← proj_cons]
    have : cons x w ∈ {w | τ w ≤ ((k + 1 : ℕ) : ℕ∞)} ↔ cons x w ∈ proj (k + 1) ⁻¹' T := by rw [he]
    simpa using this
  rw [this]
  exact MeasurableSpace.measurableSet_comap.2 ⟨_, (finCons_meas x k) hT, rfl⟩

lemma tl_add (τ : (ℕ → E) → ℕ∞) (x : E) (w : ℕ → E) (h : τ (cons x w) ≠ 0) :
    τ (cons x w) = tl τ x w + 1 := by
  unfold tl
  rw [tsub_add_cancel_of_le]
  exact ENat.one_le_iff_ne_zero.2 h

lemma tl_le (τ : (ℕ → E) → ℕ∞) (x : E) (M : ℕ) (h : ∀ w, τ w ≤ ((M + 1 : ℕ) : ℕ∞)) (w : ℕ → E) :
    tl τ x w ≤ (M : ℕ∞) := by
  unfold tl
  rw [tsub_le_iff_right]; exact_mod_cast h (cons x w)

lemma rew_zero (P : StoppingProblem E N) (n : ℕ) (τ : (ℕ → E) → ℕ∞) (x : E) (w : ℕ → E)
    (h : τ (cons x w) = 0) : P.rewardFrom n τ (cons x w) = P.g n x := by
  rw [reward_coe P n τ _ 0 (by simpa using h)]; simp

lemma rew_succ (P : StoppingProblem E N) (n : ℕ) (τ : (ℕ → E) → ℕ∞) (x : E) (w : ℕ → E)
    (σ : (ℕ → E) → ℕ∞) (m : ℕ) (hσ : σ w = (m : ℕ∞)) (h : τ (cons x w) = σ w + 1) :
    P.rewardFrom n τ (cons x w) = P.c n x + P.rewardFrom (n + 1) σ w := by
  rw [reward_coe P (n + 1) σ w m hσ, reward_coe P n τ _ (m + 1) (by rw [h, hσ]; norm_cast)]
  rw [Finset.sum_range_succ']
  simp only [cons_succ, cons_zero, add_zero]
  rw [show n + (m + 1) = n + 1 + m by ring]
  have hs : ∑ k ∈ Finset.range m, P.c (n + (k + 1)) (w k) =
      ∑ k ∈ Finset.range m, P.c (n + 1 + k) (w k) :=
    Finset.sum_congr rfl (fun k _ => by rw [show n + (k + 1) = n + 1 + k by ring])
  rw [hs]; ring

/-! ## capped hitting times -/

lemma hitC_le_iff (S : ℕ → Set E) (M : ℕ) (w : ℕ → E) (k : ℕ) :
    hitTimeCapped S M w ≤ (k : ℕ∞) ↔ (∃ j ≤ k, w j ∈ S j) ∨ M ≤ k := by
  unfold hitTimeCapped
  rw [min_le_iff]
  have : sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | w k ∈ S k}) ≤ (k : ℕ∞) ↔ ∃ j ≤ k, w j ∈ S j := by
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have : ((k + 1 : ℕ) : ℕ∞) ≤ sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | w k ∈ S k}) := by
        refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        have : k < j := by
          by_contra hkn; push Not at hkn; exact hne j hkn hj
        show ((k + 1 : ℕ) : ℕ∞) ≤ (j : ℕ∞)
        exact_mod_cast this
      have := this.trans h
      have : k + 1 ≤ k := by exact_mod_cast this
      omega
    · rintro ⟨j, hj, hS⟩
      exact (sInf_le (show (j : ℕ∞) ∈ (fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | w k ∈ S k} from
        ⟨j, hS, rfl⟩)).trans (by exact_mod_cast hj)
  rw [this]; norm_cast

lemma hitC_le (S : ℕ → Set E) (M : ℕ) (w : ℕ → E) : hitTimeCapped S M w ≤ (M : ℕ∞) :=
  (hitC_le_iff S M w M).2 (Or.inr le_rfl)

lemma hitC_stop (S : ℕ → Set E) (hS : ∀ n, MeasurableSet (S n)) (M : ℕ) :
    IsStopTime (hitTimeCapped S M) := by
  intro k
  by_cases hMk : M ≤ k
  · have : {w : ℕ → E | hitTimeCapped S M w ≤ (k : ℕ∞)} = univ := by
      ext w; simp [hitC_le_iff, hMk]
    rw [this]; exact MeasurableSet.univ
  · have : {w : ℕ → E | hitTimeCapped S M w ≤ (k : ℕ∞)}
        = (fun w : ℕ → E => fun i : Fin (k + 1) => w i) ⁻¹' (⋃ i : Fin (k + 1), {f | f i ∈ S i}) := by
      ext w
      simp only [Set.mem_setOf_eq, hitC_le_iff, hMk, or_false, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj, h⟩; exact ⟨⟨j, by omega⟩, h⟩
      · rintro ⟨i, h⟩; exact ⟨i, by omega, h⟩
    rw [this]
    refine MeasurableSet.preimage ?_ (comap_measurable _)
    exact MeasurableSet.iUnion (fun i => (measurable_pi_apply i) (hS i))

lemma enat_eq_of_le_iff {a b : ℕ∞} (h : ∀ k : ℕ, a ≤ k ↔ b ≤ k) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe m => exact absurd ((h m).2 le_rfl) (by simp)
  | coe n =>
    induction b using ENat.recTopCoe with
    | top => exact absurd ((h n).1 le_rfl) (by simp)
    | coe m =>
      have h1 := (h n).1 le_rfl
      have h2 := (h m).2 le_rfl
      have : m ≤ n := by exact_mod_cast h1
      have : n ≤ m := by exact_mod_cast h2
      congr 1; omega

lemma hitC_cons_mem (S : ℕ → Set E) (M : ℕ) (x : E) (w : ℕ → E) (hx : x ∈ S 0) :
    hitTimeCapped S M (cons x w) = 0 := by
  have := (hitC_le_iff S M (cons x w) 0).2 (Or.inl ⟨0, le_rfl, hx⟩)
  simpa using this

lemma hitC_cons_not (S : ℕ → Set E) (M : ℕ) (x : E) (w : ℕ → E) (hx : x ∉ S 0) :
    hitTimeCapped S (M + 1) (cons x w) = hitTimeCapped (fun k => S (k + 1)) M w + 1 := by
  apply enat_eq_of_le_iff
  intro k
  rw [hitC_le_iff]
  cases k with
  | zero =>
    simp only [nonpos_iff_eq_zero, exists_eq_left, cons_zero, hx, false_or]
    constructor
    · intro h; omega
    · intro h
      have : (1 : ℕ∞) ≤ 0 := le_trans le_add_self (by exact_mod_cast h)
      simp at this
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 by norm_cast,
      ENat.add_le_add_iff_right ENat.one_ne_top, hitC_le_iff]
    constructor
    · rintro (⟨j, hj, hjS⟩ | h)
      · cases j with
        | zero => exact absurd hjS hx
        | succ j => exact Or.inl ⟨j, by omega, hjS⟩
      · exact Or.inr (by omega)
    · rintro (⟨j, hj, hjS⟩ | h)
      · exact Or.inl ⟨j + 1, by omega, hjS⟩
      · exact Or.inr (by omega)

end OSAux

open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OSAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

noncomputable def J (P : StoppingProblem E N) (n : ℕ) : E → EReal :=
  if N ≤ n then fun x => (P.g n x : EReal) else P.T n (J P (n + 1))
termination_by N - n

lemma J_ge (P : StoppingProblem E N) (n : ℕ) (h : N ≤ n) : J P n = fun x => (P.g n x : EReal) := by
  rw [J, if_pos h]

lemma J_lt (P : StoppingProblem E N) (n : ℕ) (h : n < N) : J P n = P.T n (J P (n + 1)) := by
  rw [J, if_neg (by omega)]

lemma meas_toENNReal : Measurable EReal.toENNReal :=
  (show Monotone EReal.toENNReal from fun _ _ h => EReal.toENNReal_le_toENNReal h).measurable

lemma ereal_int_meas (P : StoppingProblem E N) (n : ℕ) {v : E → EReal} (hv : Measurable v) :
    Measurable (fun x => erealIntegral (P.QX n x) v) := by
  unfold erealIntegral
  have h1 : Measurable (fun x => ∫⁻ a, (v a ⊔ 0).toENNReal ∂(P.QX n x)) :=
    (Measure.measurable_lintegral (meas_toENNReal.comp (hv.sup measurable_const))).comp (P.QX_meas n)
  have h2 : Measurable (fun x => ∫⁻ a, ((-v a) ⊔ 0).toENNReal ∂(P.QX n x)) :=
    (Measure.measurable_lintegral (meas_toENNReal.comp
      (((continuous_neg (G := EReal)).measurable.comp hv).sup measurable_const))).comp (P.QX_meas n)
  exact (measurable_coe_ennreal_ereal.comp h1).add
    ((continuous_neg (G := EReal)).measurable.comp (measurable_coe_ennreal_ereal.comp h2))

lemma T_meas (P : StoppingProblem E N) (n : ℕ) {v : E → EReal} (hv : Measurable v) :
    Measurable (P.T n v) := by
  unfold StoppingProblem.T
  refine Measurable.max ?_ ?_
  · exact measurable_coe_real_ereal.comp (P.g_meas n)
  · exact (measurable_coe_real_ereal.comp (P.c_meas n)).add (ereal_int_meas P n hv)

lemma J_meas (P : StoppingProblem E N) : ∀ d n, N - n = d → Measurable (J P n) := by
  intro d
  induction d with
  | zero =>
    intro n hn
    rw [J_ge P n (by omega)]
    exact measurable_coe_real_ereal.comp (P.g_meas n)
  | succ d ih =>
    intro n hn
    rw [J_lt P n (by omega)]
    exact T_meas P n (ih (n + 1) (by omega))

def Sset (P : StoppingProblem E N) (n : ℕ) : Set E := {x | J P n x = (P.g n x : EReal)}

lemma Sset_meas (P : StoppingProblem E N) (n : ℕ) : MeasurableSet (Sset P n) :=
  measurableSet_eq_fun (J_meas P _ n rfl) (measurable_coe_real_ereal.comp (P.g_meas n))

noncomputable def hstar (P : StoppingProblem E N) (n : ℕ) : (ℕ → E) → ℕ∞ :=
  hitTimeCapped (fun k => Sset P (n + k)) (N - n)

lemma hstar_stop (P : StoppingProblem E N) (n : ℕ) : IsStopTime (hstar P n) :=
  hitC_stop _ (fun k => Sset_meas P (n + k)) _

variable {P : StoppingProblem E N} {Pr : ℕ → E → Measure (ℕ → E)}

/-- EReward when the stopping time vanishes on all paths starting at `x`. -/
lemma erew_zero (hPr : P.IsPathLaw Pr) (n : ℕ) (x : E) {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ)
    (h0 : ∀ w, τ (cons x w) = 0) : P.EReward Pr n τ x = (P.g n x : EReal) := by
  haveI := P.QX_prob n x
  have hR := reward_meas P n hτ
  have hc : ∀ w, P.rewardFrom n τ (cons x w) = P.g n x := fun w => rew_zero P n τ x w (h0 w)
  have hfin : ∫⁻ w, ENNReal.ofReal (P.rewardFrom n τ w) ∂(Pr n x) ≠ ⊤ := by
    rw [markov_lintegral hPr n x hR.ennreal_ofReal]
    simp_rw [hc]
    have : ∀ y, ∫⁻ w, ENNReal.ofReal (P.g n x) ∂(Pr (n + 1) y) = ENNReal.ofReal (P.g n x) := by
      intro y; haveI := hPr.1 (n + 1) y; simp
    simp_rw [this]; simp
  unfold StoppingProblem.EReward
  rw [ereal_markov hPr n x hR hfin]
  simp_rw [hc]
  have : ∀ y, erealIntegral (Pr (n + 1) y) (fun _ => (P.g n x : EReal)) = (P.g n x : EReal) := by
    intro y; haveI := hPr.1 (n + 1) y; exact ereal_const _ _
  simp_rw [this]
  exact ereal_const _ _

lemma erew_le_pos (n : ℕ) (τ : (ℕ → E) → ℕ∞) (x : E) :
    P.EReward Pr n τ x ≤ ((∫⁻ w, ENNReal.ofReal (P.rewardFrom n τ w) ∂(Pr n x) : ℝ≥0∞) : EReal) := by
  unfold StoppingProblem.EReward
  rw [ereal_real]
  calc _ ≤ ((∫⁻ w, ENNReal.ofReal (P.rewardFrom n τ w) ∂(Pr n x) : ℝ≥0∞) : EReal) + 0 :=
        add_le_add le_rfl (by have := EReal.coe_ennreal_nonneg (∫⁻ w, ENNReal.ofReal (-P.rewardFrom n τ w) ∂(Pr n x)); exact EReal.neg_le_neg_iff.2 this |>.trans (by simp))
    _ = _ := add_zero _

lemma bn_fin (hBN : P.AssumptionBN Pr) (n : ℕ) (hn : n ≤ N) (x : E) {τ : (ℕ → E) → ℕ∞}
    (hτ : IsStopTime τ) (hb : ∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞)) :
    ∫⁻ w, ENNReal.ofReal (P.rewardFrom n τ w) ∂(Pr n x) ≠ ⊤ := by
  obtain ⟨C, hC, hle⟩ := hBN n hn x
  refine ne_top_of_le_ne_top hC.ne (le_trans (lintegral_mono (fun w => ?_)) (hle τ hτ hb))
  apply ENNReal.ofReal_le_ofReal
  have hfin : τ w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hb w)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [reward_coe P n τ w m hm.symm, ← hm, ENat.toNat_natCast]
  gcongr with k _
  · exact le_max_left _ _
  · exact le_max_left _ _

end OSAux

open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OSAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {P : StoppingProblem E N} {Pr : ℕ → E → Measure (ℕ → E)}

lemma J_ge_g (P : StoppingProblem E N) (n : ℕ) (x : E) : (P.g n x : EReal) ≤ J P n x := by
  by_cases h : N ≤ n
  · rw [J_ge P n h]
  · rw [J_lt P n (by omega)]; exact le_max_left _ _

lemma fin_of (n : ℕ) (x : E) {τ : (ℕ → E) → ℕ∞} (hb : ∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞))
    (w : ℕ → E) : ∃ m : ℕ, τ w = m :=
  ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hb w)) |>.imp
    (fun _ h => h.symm)

theorem main_ind (hPr : P.IsPathLaw Pr) (hBN : P.AssumptionBN Pr) : ∀ d n, N - n = d →
    (∀ x τ, IsStopTime τ → (∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞)) → P.EReward Pr n τ x ≤ J P n x) ∧
    (∀ x, P.EReward Pr n (hstar P n) x = J P n x) := by
  intro d
  induction d with
  | zero =>
    intro n hn
    have hz : ∀ τ : (ℕ → E) → ℕ∞, (∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞)) → ∀ w, τ w = 0 := by
      intro τ hb w; have := hb w; rw [hn] at this; simpa using this
    refine ⟨fun x τ hτ hb => ?_, fun x => ?_⟩
    · rw [erew_zero hPr n x hτ (fun w => hz τ hb _), J_ge P n (by omega)]
    · rw [erew_zero hPr n x (hstar_stop P n) (fun w => hz _ (hitC_le _ _) _), J_ge P n (by omega)]
  | succ d ih =>
    intro n hn
    have hnN : n < N := by omega
    obtain ⟨ih1, ih2⟩ := ih (n + 1) (by omega)
    have hNn : N - n = (N - (n + 1)) + 1 := by omega
    -- finiteness of J (n+1)
    have hJtop : ∀ y, J P (n + 1) y ≠ ⊤ := by
      intro y hy
      have h1 := ih2 y
      have h2 := erew_le_pos (P := P) (Pr := Pr) (n + 1) (hstar P (n + 1)) y
      have h3 := bn_fin hBN (n + 1) (by omega) y (hstar_stop P (n + 1)) (fun w => hitC_le _ _ _)
      rw [h1, hy] at h2
      exact h3 (by simpa using h2)
    have hJbot : ∀ y, J P (n + 1) y ≠ ⊥ := fun y => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (J_ge_g P (n + 1) y)
    set j : E → ℝ := fun y => (J P (n + 1) y).toReal with hj
    have hJj : ∀ y, J P (n + 1) y = (j y : EReal) := fun y => (EReal.coe_toReal (hJtop y) (hJbot y)).symm
    have hjm : Measurable j := measurable_ereal_toReal.comp (J_meas P _ (n + 1) rfl)
    have hJn : ∀ x, J P n x = max (P.g n x : EReal)
        ((P.c n x : EReal) + erealIntegral (P.QX n x) (J P (n + 1))) := by
      intro x; rw [J_lt P n hnN]; rfl
    have hshift : ∀ x, erealIntegral (P.QX n x) (fun y => ((P.c n x + j y : ℝ) : EReal)) =
        (P.c n x : EReal) + erealIntegral (P.QX n x) (J P (n + 1)) := by
      intro x
      haveI := P.QX_prob n x
      rw [ereal_shift _ _ _ hjm]
      congr 2; funext y; exact (hJj y).symm
    -- general one-step formula
    have step : ∀ x (τ σ : (ℕ → E) → ℕ∞), IsStopTime τ → (∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞)) →
        IsStopTime σ → (∀ w, σ w ≤ ((N - (n + 1) : ℕ) : ℕ∞)) →
        (∀ w, τ (cons x w) = σ w + 1) →
        P.EReward Pr n τ x = erealIntegral (P.QX n x)
          (fun y => (P.c n x : EReal) + P.EReward Pr (n + 1) σ y) := by
      intro x τ σ hτ hb hσ hσb hrel
      unfold StoppingProblem.EReward
      rw [ereal_markov hPr n x (reward_meas P n hτ) (bn_fin hBN n hnN.le x hτ hb)]
      congr 1; funext y
      haveI := hPr.1 (n + 1) y
      have : (fun w => (P.rewardFrom n τ (cons x w) : EReal)) =
          fun w => ((P.c n x + P.rewardFrom (n + 1) σ w : ℝ) : EReal) := by
        funext w
        obtain ⟨m, hm⟩ := fin_of (n + 1) x hσb w
        rw [rew_succ P n τ x w σ m hm (hrel w)]
      rw [this, ereal_shift _ _ _ (reward_meas P (n + 1) hσ)]
    refine ⟨fun x τ hτ hb => ?_, fun x => ?_⟩
    · rcases zero_dich hτ x with h0 | h1
      · rw [erew_zero hPr n x hτ h0]; exact J_ge_g P n x
      · have hσ := tl_stop hτ x
        have hσb : ∀ w, tl τ x w ≤ ((N - (n + 1) : ℕ) : ℕ∞) :=
          tl_le τ x _ (fun w => by rw [← hNn]; exact hb w)
        rw [step x τ (tl τ x) hτ hb hσ hσb (fun w => tl_add τ x w (h1 w)), hJn x]
        refine le_trans ?_ (le_max_right _ _)
        rw [← hshift x]
        refine ereal_mono _ (fun y => ?_)
        rw [EReal.coe_add, ← hJj y]
        exact add_le_add le_rfl (ih1 y _ hσ hσb)
    · by_cases hx : x ∈ Sset P n
      · rw [erew_zero hPr n x (hstar_stop P n) (fun w => hitC_cons_mem _ _ x w (by simpa using hx))]
        exact hx.symm
      · have hrel : ∀ w, hstar P n (cons x w) = hstar P (n + 1) w + 1 := by
          intro w
          unfold hstar
          rw [hNn, hitC_cons_not _ _ x w (by simpa using hx)]
          congr 2
          funext k; congr 1; ring
        rw [step x _ _ (hstar_stop P n) (fun w => hitC_le _ _ _) (hstar_stop P (n + 1))
          (fun w => hitC_le _ _ _) hrel]
        have : (fun y => (P.c n x : EReal) + P.EReward Pr (n + 1) (hstar P (n + 1)) y) =
            fun y => ((P.c n x + j y : ℝ) : EReal) := by
          funext y; rw [ih2 y, hJj y, EReal.coe_add]
        rw [this, hshift x, hJn x]
        have hne : J P n x ≠ (P.g n x : EReal) := hx
        rw [hJn x] at hne
        rcases max_choice (P.g n x : EReal) ((P.c n x : EReal) + erealIntegral (P.QX n x) (J P (n + 1))) with h | h
        · exact absurd h hne
        · exact h.symm

end OSAux

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace OSAux
open MDPFinance.OptimalStopping

theorem final {E : Type*} [MeasurableSpace E] {N : ℕ} (P : StoppingProblem E N)
    (Pr : ℕ → E → Measure (ℕ → E)) (hPr : P.IsPathLaw Pr) (hBN : P.AssumptionBN Pr) :
    ((∀ x, P.Vn Pr N x = (P.g N x : EReal)) ∧
      ∀ n : ℕ, n < N → ∀ x, P.Vn Pr n x = P.T n (P.Vn Pr (n + 1)) x) ∧
    (IsStopTime (hitTimeCapped (fun n => {x | P.Vn Pr n x = (P.g n x : EReal)}) N) ∧
      (∀ w : ℕ → E, hitTimeCapped (fun n => {x | P.Vn Pr n x = (P.g n x : EReal)}) N w ≤ (N : ℕ∞)) ∧
      ∀ x : E, P.EReward Pr 0 (hitTimeCapped (fun n => {x | P.Vn Pr n x = (P.g n x : EReal)}) N) x
        = P.Vn Pr 0 x) := by
  have hV : ∀ n, P.Vn Pr n = J P n := by
    intro n; funext x
    obtain ⟨h1, h2⟩ := main_ind hPr hBN (N - n) n rfl
    apply le_antisymm
    · exact iSup₂_le (fun τ h => h1 x τ h.1 h.2)
    · exact (h2 x).symm.le.trans
        (le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ ∧ ∀ w, τ w ≤ ((N - n : ℕ) : ℕ∞)) =>
          P.EReward Pr n τ x) (hstar P n) ⟨hstar_stop P n, fun w => hitC_le _ _ _⟩ le_rfl)
  have hS : (fun n => {x | P.Vn Pr n x = (P.g n x : EReal)}) = fun n => Sset P n := by
    funext n; ext x; simp only [hV]; rfl
  rw [hS]
  refine ⟨⟨fun x => ?_, fun n hn x => ?_⟩, hitC_stop _ (Sset_meas P) N, fun w => hitC_le _ _ _,
    fun x => ?_⟩
  · rw [hV, J_ge P N le_rfl]
  · rw [hV, hV, J_lt P n hn]
  · have : hitTimeCapped (fun n => Sset P n) N = hstar P 0 := by
      unfold hstar; simp
    rw [this, hV, (main_ind hPr hBN (N - 0) 0 rfl).2 x]

end OSAux



open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace COAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E]

/-- The stationary problem viewed as an `n`-horizon problem with discounted rewards. -/
noncomputable def SP (P : StationaryProblem E) (n : ℕ) : StoppingProblem E n where
  QX := fun _ => P.QX
  QX_prob := fun _ x => P.QX_prob x
  QX_meas := fun _ => P.QX_meas
  c := fun k x => P.beta ^ k * P.c x
  c_meas := fun _ => measurable_const.mul P.c_meas
  g := fun k x => P.beta ^ k * P.g x
  g_meas := fun _ => measurable_const.mul P.g_meas

lemma cyl_eq (P : StationaryProblem E) (n : ℕ) : ∀ (m t : ℕ) (B : ℕ → Set E) (y : E),
    (SP P n).cyl t m B y = P.cyl m B y := by
  intro m
  induction m with
  | zero => intro t B y; rfl
  | succ m ih =>
    intro t B y
    simp only [StoppingProblem.cyl, StationaryProblem.cyl, ih]
    rfl

lemma pathlaw (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (n : ℕ) : (SP P n).IsPathLaw (fun _ => Pr) := by
  refine ⟨fun _ x => hPr.1 x, fun k x m B hB => ?_⟩
  rw [hPr.2 x m B hB]
  congr 1
  funext y
  rw [cyl_eq]

lemma reward_eq (P : StationaryProblem E) (n : ℕ) (τ : (ℕ → E) → ℕ∞) (w : ℕ → E) :
    (SP P n).rewardFrom 0 τ w = P.reward τ w := by
  unfold StoppingProblem.rewardFrom StationaryProblem.reward
  cases τ w with
  | top => rfl
  | coe m => simp [SP]

lemma erew_eq (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (n : ℕ)
    (τ : (ℕ → E) → ℕ∞) (x : E) :
    (SP P n).EReward (fun _ => Pr) 0 τ x = P.EReward Pr τ x := by
  unfold StoppingProblem.EReward StationaryProblem.EReward
  simp_rw [reward_eq]

lemma beta_pos (P : StationaryProblem E) : 0 < P.beta := P.beta_mem.1
lemma beta_le (P : StationaryProblem E) : P.beta ≤ 1 := P.beta_mem.2

lemma max_pow_le (P : StationaryProblem E) (k j : ℕ) (a : ℝ) :
    max (P.beta ^ (k + j) * a) 0 ≤ P.beta ^ j * max a 0 := by
  have hb := beta_pos P
  have h1 : P.beta ^ (k + j) ≤ P.beta ^ j := by
    rw [add_comm]; exact pow_le_pow_of_le_one hb.le (beta_le P) (Nat.le_add_right _ _)
  apply max_le
  · calc P.beta ^ (k + j) * a ≤ P.beta ^ (k + j) * max a 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hb.le _)
      _ ≤ P.beta ^ j * max a 0 := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
  · exact mul_nonneg (pow_nonneg hb.le _) (le_max_right _ _)

lemma BN (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hB : P.AssumptionB Pr)
    (n : ℕ) : (SP P n).AssumptionBN (fun _ => Pr) := by
  intro k _ x
  obtain ⟨C, hC, hC'⟩ := hB.1 x
  refine ⟨C, hC, fun σ hσ hb => le_trans ?_ (hC' σ hσ ?_)⟩
  · apply lintegral_mono
    intro w
    apply ENNReal.ofReal_le_ofReal
    simp only [SP]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro j _
      exact max_pow_le P k j _
    · exact max_pow_le P k _ _
  · have : {w | σ w = ⊤} = ∅ := by
      ext w
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h
      have := hb w
      rw [h] at this
      exact absurd this (by simp)
    rw [this, measure_empty]

lemma trunc_stop {τ : (ℕ → E) → ℕ∞} (hτ : IsStopTime τ) (n : ℕ) :
    IsStopTime (truncTime τ n) := by
  intro k
  have : {w : ℕ → E | truncTime τ n w ≤ (k : ℕ∞)} =
      {w | τ w ≤ (k : ℕ∞)} ∪ {_w | n ≤ k} := by
    ext w
    simp only [truncTime, mem_setOf_eq, mem_union, min_le_iff, Nat.cast_le]
  rw [this]
  exact (hτ k).union (MeasurableSet.const _)

lemma hit_le_iff (S : Set E) (w : ℕ → E) (n : ℕ) :
    hitTime S w ≤ (n : ℕ∞) ↔ ∃ k ≤ n, w k ∈ S := by
  have := OSAux.hitC_le_iff (fun _ => S) (n + 1) w n
  unfold hitTimeCapped at this
  unfold hitTime
  constructor
  · intro h
    have h2 : min (sInf ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | w k ∈ S})) ((n + 1 : ℕ) : ℕ∞) ≤ n :=
      le_trans (min_le_left _ _) h
    rcases this.mp h2 with h3 | h3
    · exact h3
    · omega
  · rintro ⟨k, hk, hkS⟩
    exact le_trans (sInf_le ⟨k, hkS, rfl⟩) (show (k : ℕ∞) ≤ n by exact_mod_cast hk)

lemma hit_stop (S : Set E) (hS : MeasurableSet S) : IsStopTime (hitTime S) := by
  intro n
  have : {w : ℕ → E | hitTime S w ≤ (n : ℕ∞)}
      = (fun w : ℕ → E => fun i : Fin (n + 1) => w i) ⁻¹' (⋃ i : Fin (n + 1), {f | f i ∈ S}) := by
    ext w
    simp only [mem_setOf_eq, hit_le_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨⟨k, by omega⟩, h⟩
    · rintro ⟨i, h⟩; exact ⟨i, by omega, h⟩
  rw [this]
  refine MeasurableSet.preimage ?_ (comap_measurable _)
  exact MeasurableSet.iUnion (fun i => (measurable_pi_apply i) hS)

end COAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace COAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E]

lemma smul_lt {a : ℝ} (ha : 0 < a) {u v : EReal} (h : u < v) : (a : EReal) * u < a * v := by
  induction u using EReal.rec with
  | bot =>
    induction v using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe v => rw [EReal.coe_mul_bot_of_pos ha, ← EReal.coe_mul]; exact EReal.bot_lt_coe _
    | top => rw [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha]; exact bot_lt_top
  | coe u =>
    induction v using EReal.rec with
    | bot => exact absurd h (not_lt_bot)
    | coe v =>
      rw [← EReal.coe_mul, ← EReal.coe_mul]
      exact EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp h) ha)
    | top => rw [EReal.coe_mul_top_of_pos ha, ← EReal.coe_mul]; exact EReal.coe_lt_top _
  | top => exact absurd h (not_top_lt)

lemma scal (a : ℝ) (ha : 0 < a) (A B : ℝ≥0∞) :
    ((ENNReal.ofReal a * A : ℝ≥0∞) : EReal) + -((ENNReal.ofReal a * B : ℝ≥0∞) : EReal) =
      (a : EReal) * ((A : EReal) + -(B : EReal)) := by
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha.le) (EReal.coe_ne_top a),
    EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left ha.le]
  congr 1
  rw [EReal.mul_comm (a : EReal) (-(B : EReal)), EReal.neg_mul, EReal.mul_comm]

lemma ereal_scal {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : ℝ) (ha : 0 < a)
    (f : α → ℝ) :
    erealIntegral μ (fun y => ((a * f y : ℝ) : EReal)) = (a : EReal) * erealIntegral μ (fun y => (f y : EReal)) := by
  rw [OSAux.ereal_real, OSAux.ereal_real, ← scal a ha]
  congr 3
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext y; rw [ENNReal.ofReal_mul ha.le]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext y; rw [← ENNReal.ofReal_mul ha.le]; ring_nf

lemma ereal_congr_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) {v w : α → EReal}
    (h : ∀ᵐ a ∂μ, v a = w a) : erealIntegral μ v = erealIntegral μ w := by
  unfold erealIntegral
  have h1 : ∫⁻ a, (v a ⊔ 0).toENNReal ∂μ = ∫⁻ a, (w a ⊔ 0).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun a ha => by simp only [ha])
  have h2 : ∫⁻ a, ((-v a) ⊔ 0).toENNReal ∂μ = ∫⁻ a, ((-w a) ⊔ 0).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun a ha => by simp only [ha])
  rw [h1, h2]

noncomputable def Ig (P : StationaryProblem E) (x : E) : EReal :=
  erealIntegral (P.QX x) (fun y => (P.g y : EReal))

lemma Ig_meas (P : StationaryProblem E) : Measurable (Ig P) :=
  OSAux.ereal_int_meas (SP P 0) 0 (measurable_coe_real_ereal.comp P.g_meas)

lemma S0_meas (P : StationaryProblem E) :
    MeasurableSet {x : E | (P.c x : EReal) + (P.beta : EReal) * Ig P x ≤ (P.g x : EReal)} :=
  measurableSet_le ((measurable_coe_real_ereal.comp P.c_meas).add
    (measurable_const.mul (Ig_meas P))) (measurable_coe_real_ereal.comp P.g_meas)

lemma key_le (P : StationaryProblem E) (x : E) (k : ℕ) (v : E → EReal)
    (hv : ∀ y, ((P.beta ^ (k + 1) * P.g y : ℝ) : EReal) ≤ v y) :
    (P.beta : EReal) ^ k * ((P.c x : EReal) + (P.beta : EReal) * Ig P x) ≤
      ((P.beta ^ k * P.c x : ℝ) : EReal) + erealIntegral (P.QX x) v := by
  have hb := beta_pos P
  rw [EReal.left_distrib_of_nonneg_of_ne_top]
  · gcongr
    · rw [← EReal.coe_pow, ← EReal.coe_mul]
    · calc (P.beta : EReal) ^ k * ((P.beta : EReal) * Ig P x)
          = ((P.beta ^ (k + 1) : ℝ) : EReal) * Ig P x := by
            rw [← mul_assoc, ← EReal.coe_pow, ← EReal.coe_mul, pow_succ]
        _ = erealIntegral (P.QX x) (fun y => ((P.beta ^ (k + 1) * P.g y : ℝ) : EReal)) :=
            (ereal_scal _ _ (pow_pos hb _) _).symm
        _ ≤ erealIntegral (P.QX x) v := OSAux.ereal_mono _ hv
  · rw [← EReal.coe_pow]; exact EReal.coe_nonneg.mpr (pow_nonneg hb.le _)
  · rw [← EReal.coe_pow]; exact EReal.coe_ne_top _

section FH
variable (P : StationaryProblem E) (S0 : Set E)
  (hS0 : S0 = {x : E | (P.c x : EReal) + (P.beta : EReal) * Ig P x ≤ (P.g x : EReal)})
  (hclosed : ∀ x ∈ S0, P.QX x S0 = 1)
include hS0 hclosed

lemma key_eq (n : ℕ) (x : E) (hx : x ∈ S0) (k : ℕ) (v : E → EReal)
    (hv : ∀ y ∈ S0, v y = ((P.beta ^ (k + 1) * P.g y : ℝ) : EReal)) :
    ((P.beta ^ k * P.c x : ℝ) : EReal) + erealIntegral (P.QX x) v ≤
      ((P.beta ^ k * P.g x : ℝ) : EReal) := by
  have hb := beta_pos P
  have hS0m : MeasurableSet S0 := hS0 ▸ S0_meas P
  have hae : ∀ᵐ y ∂(P.QX x), y ∈ S0 := by
    have := P.QX_prob x
    rw [ae_iff]
    have h1 := hclosed x hx
    have : P.QX x S0ᶜ = 0 := by rw [prob_compl_eq_one_sub hS0m, h1]; simp
    exact this
  have hxS : (P.c x : EReal) + (P.beta : EReal) * Ig P x ≤ (P.g x : EReal) := by
    rw [hS0] at hx; exact hx
  calc ((P.beta ^ k * P.c x : ℝ) : EReal) + erealIntegral (P.QX x) v
      = ((P.beta ^ k : ℝ) : EReal) * ((P.c x : EReal) + (P.beta : EReal) * Ig P x) := by
        rw [ereal_congr_ae _ (hae.mono fun y hy => hv y hy), ereal_scal _ _ (pow_pos hb _),
          EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (pow_nonneg hb.le _))
            (EReal.coe_ne_top _), EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, pow_succ]
        rfl
    _ ≤ ((P.beta ^ k : ℝ) : EReal) * (P.g x : EReal) :=
        mul_le_mul_of_nonneg_left hxS (EReal.coe_nonneg.mpr (pow_nonneg hb.le _))
    _ = ((P.beta ^ k * P.g x : ℝ) : EReal) := by rw [EReal.coe_mul]

lemma key_lt (x : E) (hx : x ∉ S0) (k : ℕ) (v : E → EReal)
    (hv : ∀ y, ((P.beta ^ (k + 1) * P.g y : ℝ) : EReal) ≤ v y) :
    ((P.beta ^ k * P.g x : ℝ) : EReal) <
      ((P.beta ^ k * P.c x : ℝ) : EReal) + erealIntegral (P.QX x) v := by
  have hb := beta_pos P
  have hxS : (P.g x : EReal) < (P.c x : EReal) + (P.beta : EReal) * Ig P x := by
    rw [hS0] at hx; simpa using hx
  calc ((P.beta ^ k * P.g x : ℝ) : EReal) = ((P.beta ^ k : ℝ) : EReal) * (P.g x : EReal) := by
        rw [EReal.coe_mul]
    _ < ((P.beta ^ k : ℝ) : EReal) * ((P.c x : EReal) + (P.beta : EReal) * Ig P x) :=
        smul_lt (pow_pos hb _) hxS
    _ ≤ _ := by
        have := key_le P x k v hv
        rwa [EReal.coe_pow]

end FH

end COAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace COAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E]

lemma fh (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (S0 : Set E)
    (hS0 : S0 = {x : E | (P.c x : EReal) + (P.beta : EReal) * Ig P x ≤ (P.g x : EReal)})
    (hclosed : ∀ x ∈ S0, P.QX x S0 = 1) (n : ℕ) (x : E) {σ : (ℕ → E) → ℕ∞}
    (hσ : IsStopTime σ) :
    P.EReward Pr (truncTime σ n) x ≤ P.EReward Pr (truncTime (hitTime S0) n) x := by
  obtain ⟨⟨hVN, hVk⟩, -, -, hopt⟩ :=
    OSAux.final (SP P n) (fun _ => Pr) (pathlaw P hPr n) (BN P hB n)
  set V := (SP P n).Vn (fun _ => Pr) with hVdef
  have hi : ∀ d k, n - k = d → k ≤ n → ∀ y, ((P.beta ^ k * P.g y : ℝ) : EReal) ≤ V k y := by
    intro d
    induction d with
    | zero =>
      intro k hd hk y
      have : k = n := by omega
      subst this
      rw [hVN]; rfl
    | succ d ih =>
      intro k hd hk y
      have hkn : k < n := by omega
      rw [hVk k hkn y]
      exact le_max_left _ _
  have hii : ∀ d k, n - k = d → k ≤ n → ∀ y ∈ S0, V k y = ((P.beta ^ k * P.g y : ℝ) : EReal) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk y _
      have : k = n := by omega
      subst this
      rw [hVN]; rfl
    | succ d ih =>
      intro k hd hk y hy
      have hkn : k < n := by omega
      rw [hVk k hkn y]
      apply max_eq_left
      exact key_eq P S0 hS0 hclosed n y hy k (V (k + 1))
        (fun z hz => ih (k + 1) (by omega) (by omega) z hz)
  have hiii : ∀ k < n, ∀ y ∉ S0, V k y ≠ ((P.beta ^ k * P.g y : ℝ) : EReal) := by
    intro k hkn y hy heq
    rw [hVk k hkn y] at heq
    have hlt := key_lt P S0 hS0 hclosed y hy k (V (k + 1))
      (fun z => hi (n - (k + 1)) (k + 1) rfl (by omega) z)
    have h2 : ((SP P n).c k y : EReal) + erealIntegral ((SP P n).QX k y) (V (k + 1)) ≤ V k y := by
      rw [hVk k hkn y]; exact le_max_right _ _
    rw [hVk k hkn y, heq] at h2
    exact absurd h2 (not_le.mpr hlt)
  have hH : hitTimeCapped (fun k => {y | V k y = ((SP P n).g k y : EReal)}) n =
      truncTime (hitTime S0) n := by
    funext w
    apply OSAux.enat_eq_of_le_iff
    intro j
    rw [OSAux.hitC_le_iff]
    simp only [truncTime, min_le_iff, hit_le_iff, Nat.cast_le, mem_setOf_eq]
    by_cases hnj : n ≤ j
    · simp [hnj]
    · simp only [hnj, or_false]
      constructor
      · rintro ⟨i, hij, hi'⟩
        refine ⟨i, hij, ?_⟩
        by_contra hc
        exact hiii i (by omega) (w i) hc hi'
      · rintro ⟨i, hij, hi'⟩
        exact ⟨i, hij, hii (n - i) i rfl (by omega) (w i) hi'⟩
  calc P.EReward Pr (truncTime σ n) x
      = (SP P n).EReward (fun _ => Pr) 0 (truncTime σ n) x := (erew_eq P Pr n _ x).symm
    _ ≤ (SP P n).Vn (fun _ => Pr) 0 x := by
        refine le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ ∧ ∀ w, τ w ≤ ((n - 0 : ℕ) : ℕ∞)) =>
          (SP P n).EReward (fun _ => Pr) 0 τ x) (truncTime σ n) ⟨trunc_stop hσ n, fun w => ?_⟩ le_rfl
        simp [truncTime]
    _ = (SP P n).EReward (fun _ => Pr) 0
          (hitTimeCapped (fun k => {y | V k y = ((SP P n).g k y : EReal)}) n) x := (hopt x).symm
    _ = P.EReward Pr (truncTime (hitTime S0) n) x := by rw [hH, erew_eq]

end COAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace COAux
open MDPFinance.OptimalStopping

variable {E : Type*} [MeasurableSpace E]

lemma reward_meas' (P : StationaryProblem E) {σ : (ℕ → E) → ℕ∞} (hσ : IsStopTime σ) :
    Measurable (P.reward σ) := by
  have h := OSAux.reward_meas (SP P 0) 0 hσ
  have e : (fun w => (SP P 0).rewardFrom 0 σ w) = P.reward σ := funext (reward_eq P 0 σ)
  rwa [e] at h

lemma reward_of (P : StationaryProblem E) (σ : (ℕ → E) → ℕ∞) (w : ℕ → E) (m : ℕ)
    (h : σ w = m) :
    P.reward σ w = (∑ k ∈ Finset.range m, P.beta ^ k * P.c (w k)) + P.beta ^ m * P.g (w m) := by
  unfold StationaryProblem.reward
  rw [h]

lemma tail (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) [LinearOrder E] (S0 : Set E) (hup : IsUpperSet S0) {y0 : E} (hy0 : y0 ∈ S0)
    (hg : Monotone P.g) (hstop : IsStopTime (hitTime S0)) (x : E)
    (hfin : Pr x {w | hitTime S0 w = ⊤} = 0) :
    liminf (fun n : ℕ => P.EReward Pr (truncTime (hitTime S0) n) x) atTop ≤
      P.EReward Pr (hitTime S0) x := by
  have := hPr.1 x
  have hb := beta_pos P
  have hb1 := beta_le P
  set τ := hitTime S0 with hτ
  let r : ℕ → (ℕ → E) → ℝ := fun n w => P.reward (truncTime τ n) w
  let W : (ℕ → E) → ℝ := fun w =>
    (∑ k ∈ Finset.range (τ w).toNat, P.beta ^ k * max (P.c (w k)) 0)
      + P.beta ^ (τ w).toNat * max (P.g (w (τ w).toNat)) 0 + |P.g y0|
  have hrm : ∀ n, Measurable (r n) := fun n => reward_meas' P (trunc_stop hstop n)
  have hrinf : Measurable (P.reward τ) := reward_meas' P hstop
  -- pointwise facts for paths with finite hitting time
  have hsum_le : ∀ (w : ℕ → E) (a b : ℕ), a ≤ b →
      (∑ k ∈ Finset.range a, P.beta ^ k * P.c (w k)) ≤
        ∑ k ∈ Finset.range b, P.beta ^ k * max (P.c (w k)) 0 := by
    intro w a b hab
    calc (∑ k ∈ Finset.range a, P.beta ^ k * P.c (w k))
        ≤ ∑ k ∈ Finset.range a, P.beta ^ k * max (P.c (w k)) 0 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
            (pow_nonneg hb.le _)
      _ ≤ ∑ k ∈ Finset.range b, P.beta ^ k * max (P.c (w k)) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
            fun k _ _ => mul_nonneg (pow_nonneg hb.le _) (le_max_right _ _)
  have hbound : ∀ w, τ w ≠ ⊤ → ∀ n, r n w ≤ W w := by
    intro w hw n
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hw
    have hm' : τ w = (m : ℕ∞) := hm.symm
    have hmt : (τ w).toNat = m := by rw [hm']; rfl
    simp only [W, hmt]
    have hgy : 0 ≤ |P.g y0| := abs_nonneg _
    by_cases hnm : m ≤ n
    · have ht : truncTime τ n w = (m : ℕ∞) := by
        simp only [truncTime, hm', min_eq_left (show (m : ℕ∞) ≤ n by exact_mod_cast hnm)]
      simp only [r, reward_of P _ w m ht]
      have := hsum_le w m m le_rfl
      have : P.beta ^ m * P.g (w m) ≤ P.beta ^ m * max (P.g (w m)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hb.le _)
      linarith
    · have hnm' : n < m := by omega
      have ht : truncTime τ n w = (n : ℕ∞) := by
        simp only [truncTime, hm', min_eq_right (show (n : ℕ∞) ≤ m by exact_mod_cast hnm'.le)]
      simp only [r, reward_of P _ w n ht]
      have h1 := hsum_le w n m hnm'.le
      have hnS : w n ∉ S0 := by
        intro hc
        have : τ w ≤ (n : ℕ∞) := (hit_le_iff S0 w n).mpr ⟨n, le_rfl, hc⟩
        rw [hm'] at this
        exact absurd (by exact_mod_cast this : m ≤ n) (by omega)
      have hlt : w n < y0 := by
        by_contra hc
        exact hnS (hup (not_lt.mp hc) hy0)
      have hgw : P.g (w n) ≤ |P.g y0| := le_trans (hg hlt.le) (le_abs_self _)
      have h2 : P.beta ^ n * P.g (w n) ≤ |P.g y0| := by
        by_cases hneg : P.g (w n) ≤ 0
        · have : P.beta ^ n * P.g (w n) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb.le _) hneg
          linarith
        · have hp : P.beta ^ n ≤ 1 := pow_le_one₀ hb.le hb1
          have : P.beta ^ n * P.g (w n) ≤ 1 * P.g (w n) :=
            mul_le_mul_of_nonneg_right hp (le_of_lt (not_le.mp hneg))
          linarith
      have h3 : 0 ≤ P.beta ^ m * max (P.g (w m)) 0 :=
        mul_nonneg (pow_nonneg hb.le _) (le_max_right _ _)
      linarith
  have hev : ∀ w, τ w ≠ ⊤ → ∀ᶠ n in atTop, r n w = P.reward τ w := by
    intro w hw
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hw
    refine eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
    have ht : truncTime τ n w = (m : ℕ∞) := by
      simp only [truncTime, ← hm, min_eq_left (show (m : ℕ∞) ≤ n by exact_mod_cast hn)]
    simp only [r, reward_of P _ w m ht, reward_of P _ w m hm.symm]
  have hae : ∀ᵐ w ∂(Pr x), τ w ≠ ⊤ := by
    rw [ae_iff]; simpa using hfin
  -- integrability of the bound
  have hWfin : ∫⁻ w, ENNReal.ofReal (W w) ∂(Pr x) ≠ ⊤ := by
    obtain ⟨C, hC, hC'⟩ := hB.1 x
    have h := hC' τ hstop hfin
    have hle : ∀ w, ENNReal.ofReal (W w) ≤
        ENNReal.ofReal ((∑ k ∈ Finset.range (τ w).toNat, P.beta ^ k * max (P.c (w k)) 0)
          + P.beta ^ (τ w).toNat * max (P.g (w (τ w).toNat)) 0) + ENNReal.ofReal |P.g y0| := by
      intro w
      exact ENNReal.ofReal_add_le
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hC.ne h, by simp⟩
  -- positive parts converge
  have hA : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (r n w) ∂(Pr x)) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun w => ENNReal.ofReal (W w))
      (fun n => (hrm n).ennreal_ofReal) (fun n => ?_) hWfin ?_
    · filter_upwards [hae] with w hw
      exact ENNReal.ofReal_le_ofReal (hbound w hw n)
    · filter_upwards [hae] with w hw
      exact tendsto_const_nhds.congr' ((hev w hw).mono fun n hn => by simp only [hn])
  have hAfin : ∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hWfin (lintegral_mono_ae ?_)
    filter_upwards [hae] with w hw
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hw
    have := hbound w hw m
    have ht : truncTime τ m w = (m : ℕ∞) := by simp [truncTime, ← hm]
    have e : r m w = P.reward τ w := by
      simp only [r, reward_of P _ w m ht, reward_of P _ w m hm.symm]
    rw [← e]; exact ENNReal.ofReal_le_ofReal this
  -- negative parts: Fatou
  have hBn : ∫⁻ w, ENNReal.ofReal (-P.reward τ w) ∂(Pr x) ≤
      liminf (fun n => ∫⁻ w, ENNReal.ofReal (-r n w) ∂(Pr x)) atTop := by
    calc ∫⁻ w, ENNReal.ofReal (-P.reward τ w) ∂(Pr x)
        = ∫⁻ w, liminf (fun n => ENNReal.ofReal (-r n w)) atTop ∂(Pr x) := by
          apply lintegral_congr_ae
          filter_upwards [hae] with w hw
          symm
          apply Tendsto.liminf_eq
          exact tendsto_const_nhds.congr' ((hev w hw).mono fun n hn => by simp only [hn])
      _ ≤ _ := lintegral_liminf_le (fun n => (hrm n).neg.ennreal_ofReal)
  -- combine
  set A := fun n => ∫⁻ w, ENNReal.ofReal (r n w) ∂(Pr x)
  set Bs := fun n => ∫⁻ w, ENNReal.ofReal (-r n w) ∂(Pr x)
  have hE : ∀ n, P.EReward Pr (truncTime τ n) x = ((A n : ℝ≥0∞) : EReal) + -((Bs n : ℝ≥0∞) : EReal) := by
    intro n
    unfold StationaryProblem.EReward
    rw [OSAux.ereal_real]
  have hEinf : P.EReward Pr τ x = ((∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x) : ℝ≥0∞) : EReal) +
      -((∫⁻ w, ENNReal.ofReal (-P.reward τ w) ∂(Pr x) : ℝ≥0∞) : EReal) := by
    unfold StationaryProblem.EReward
    rw [OSAux.ereal_real]
  simp_rw [hE]
  rw [hEinf]
  set Ainf := ∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x)
  set Binf := ∫⁻ w, ENNReal.ofReal (-P.reward τ w) ∂(Pr x)
  have hAe : Tendsto (fun n => ((A n : ℝ≥0∞) : EReal)) atTop (𝓝 (Ainf : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto _).comp hA
  have hls : limsup (fun n => ((A n : ℝ≥0∞) : EReal)) atTop = (Ainf : EReal) := hAe.limsup_eq
  have hAinftop : (Ainf : EReal) ≠ ⊤ := by simpa using hAfin
  have hAinfbot : (Ainf : EReal) ≠ ⊥ := by simp
  have step := EReal.liminf_add_le (f := atTop) (u := fun n => ((A n : ℝ≥0∞) : EReal))
    (v := fun n => -((Bs n : ℝ≥0∞) : EReal)) (Or.inl (by rw [hls]; exact hAinfbot))
    (Or.inl (by rw [hls]; exact hAinftop))
  refine le_trans step ?_
  rw [hls]
  gcongr
  have hneg : liminf (fun n => -((Bs n : ℝ≥0∞) : EReal)) atTop =
      -limsup (fun n => ((Bs n : ℝ≥0∞) : EReal)) atTop :=
    EReal.liminf_neg (v := fun n => ((Bs n : ℝ≥0∞) : EReal))
  rw [hneg, EReal.neg_le_neg_iff]
  have hmap : ((limsup Bs atTop : ℝ≥0∞) : EReal) = limsup (fun n => ((Bs n : ℝ≥0∞) : EReal)) atTop :=
    Monotone.map_limsup_of_continuousAt (f := fun a : ℝ≥0∞ => (a : EReal))
      (fun a b h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) Bs
      continuous_coe_ennreal_ereal.continuousAt
  rw [← hmap]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hBn.trans liminf_le_limsup)

end COAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TTAux
open MDPFinance.OptimalStopping COAux

variable {E : Type*} [MeasurableSpace E]

lemma emul_mono {a : ℝ} (ha : 0 ≤ a) {u v : EReal} (h : u ≤ v) : (a : EReal) * u ≤ a * v :=
  mul_le_mul_of_nonneg_left h (by exact_mod_cast ha)

lemma emul_max {a : ℝ} (ha : 0 ≤ a) (u v : EReal) :
    (a : EReal) * max u v = max ((a : EReal) * u) (a * v) :=
  Monotone.map_max (fun _ _ h => emul_mono ha h)

lemma emul_add {a : ℝ} (ha : 0 ≤ a) (u v : EReal) :
    (a : EReal) * (u + v) = a * u + a * v :=
  EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast ha) (EReal.coe_ne_top a) u v

lemma ereal_scalE {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : ℝ) (ha : 0 < a)
    (v : α → EReal) :
    erealIntegral μ (fun y => (a : EReal) * v y) = (a : EReal) * erealIntegral μ v := by
  unfold erealIntegral
  rw [← scal a ha]
  have h1 : ∀ y, ((a : EReal) * v y ⊔ 0).toENNReal = ENNReal.ofReal a * (v y ⊔ 0).toENNReal := by
    intro y
    have : (a : EReal) * v y ⊔ 0 = (a : EReal) * (v y ⊔ 0) := by
      rw [emul_max ha.le, mul_zero]
    rw [this, EReal.toENNReal_mul (by exact_mod_cast ha.le)]
    congr 1
  have h2 : ∀ y, (-((a : EReal) * v y) ⊔ 0).toENNReal = ENNReal.ofReal a * ((-v y) ⊔ 0).toENNReal := by
    intro y
    have : -((a : EReal) * v y) ⊔ 0 = (a : EReal) * ((-v y) ⊔ 0) := by
      rw [emul_max ha.le, mul_zero, EReal.mul_comm (a : EReal) (-v y), EReal.neg_mul, EReal.mul_comm]
    rw [this, EReal.toENNReal_mul (by exact_mod_cast ha.le)]
    congr 1
  simp_rw [h1, h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma J_meas (P : StationaryProblem E) : ∀ n, Measurable (P.J n) := by
  intro n
  induction n with
  | zero => exact measurable_coe_real_ereal.comp P.g_meas
  | succ n ih =>
    show Measurable (P.T (P.J n))
    unfold StationaryProblem.T
    refine Measurable.max (measurable_coe_real_ereal.comp P.g_meas) ?_
    exact (measurable_coe_real_ereal.comp P.c_meas).add
      (measurable_const.mul (OSAux.ereal_int_meas (SP P 0) 0 ih))

lemma T_mono (P : StationaryProblem E) {v w : E → EReal} (h : ∀ y, v y ≤ w y) (x : E) :
    P.T v x ≤ P.T w x := by
  unfold StationaryProblem.T
  exact max_le_max le_rfl (add_le_add le_rfl
    (emul_mono (beta_pos P).le (OSAux.ereal_mono _ h)))

lemma J_mono (P : StationaryProblem E) : ∀ n x, P.J n x ≤ P.J (n + 1) x := by
  intro n
  induction n with
  | zero => intro x; exact le_max_left _ _
  | succ n ih => intro x; exact T_mono P ih x

lemma J_mono' (P : StationaryProblem E) {m n : ℕ} (h : m ≤ n) (x : E) : P.J m x ≤ P.J n x := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · exact (ih (by omega)).trans (J_mono P n x)
    · rw [show m = n + 1 by omega]

lemma g_le_J (P : StationaryProblem E) (n : ℕ) (x : E) : (P.g x : EReal) ≤ P.J n x :=
  (J_mono' P (Nat.zero_le n) x)

/-- Finite horizon value as scaled value iteration. -/
lemma F1 (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (n : ℕ) :
    ∀ d k, n - k = d → k ≤ n → ∀ y,
      (SP P n).Vn (fun _ => Pr) k y = ((P.beta ^ k : ℝ) : EReal) * P.J d y := by
  obtain ⟨⟨hVN, hVk⟩, -⟩ := OSAux.final (SP P n) (fun _ => Pr) (pathlaw P hPr n) (BN P hB n)
  intro d
  induction d with
  | zero =>
    intro k hd hk y
    have : k = n := by omega
    subst this
    rw [hVN]; simp only [SP]; rw [EReal.coe_mul]; rfl
  | succ d ih =>
    intro k hd hk y
    have hkn : k < n := by omega
    rw [hVk k hkn y]
    have hb := beta_pos P
    have e1 : (fun z => (SP P n).Vn (fun _ => Pr) (k + 1) z) =
        fun z => ((P.beta ^ (k + 1) : ℝ) : EReal) * P.J d z := by
      funext z; exact ih (k + 1) (by omega) (by omega) z
    have e1' : (SP P n).Vn (fun _ => Pr) (k + 1) =
        fun z => ((P.beta ^ (k + 1) : ℝ) : EReal) * P.J d z := e1
    unfold StoppingProblem.T
    rw [e1', ereal_scalE _ _ (pow_pos hb _)]
    show _ = ((P.beta ^ k : ℝ) : EReal) * P.T (P.J d) y
    unfold StationaryProblem.T
    rw [emul_max (pow_pos hb _).le, emul_add (pow_pos hb _).le]
    simp only [SP]
    rw [EReal.coe_mul, EReal.coe_mul, pow_succ, EReal.coe_mul, mul_assoc]

/-- The `n`-stage optimal stopping time. -/
noncomputable def tau (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (n : ℕ) :
    (ℕ → E) → ℕ∞ :=
  hitTimeCapped (fun k => {y | (SP P n).Vn (fun _ => Pr) k y = ((SP P n).g k y : EReal)}) n

lemma tau_props (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (n : ℕ) :
    IsStopTime (tau P Pr n) ∧ (∀ w, tau P Pr n w ≤ (n : ℕ∞)) ∧
      ∀ x, P.EReward Pr (tau P Pr n) x = P.J n x := by
  obtain ⟨-, hs, hle, hopt⟩ := OSAux.final (SP P n) (fun _ => Pr) (pathlaw P hPr n) (BN P hB n)
  refine ⟨hs, hle, fun x => ?_⟩
  rw [← erew_eq P Pr n, tau, hopt x, F1 P hPr hB n n 0 (by omega) (Nat.zero_le _)]
  simp

lemma le_J (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (n : ℕ) {σ : (ℕ → E) → ℕ∞} (hσ : IsStopTime σ)
    (hle : ∀ w, σ w ≤ (n : ℕ∞)) (x : E) : P.EReward Pr σ x ≤ P.J n x := by
  rw [← erew_eq P Pr n, ← tau_props P hPr hB n |>.2.2 x, ← erew_eq P Pr n]
  obtain ⟨-, -, -, hopt⟩ := OSAux.final (SP P n) (fun _ => Pr) (pathlaw P hPr n) (BN P hB n)
  rw [tau, hopt x]
  exact le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ ∧ ∀ w, τ w ≤ ((n - 0 : ℕ) : ℕ∞)) =>
    (SP P n).EReward (fun _ => Pr) 0 τ x) σ ⟨hσ, by simpa using hle⟩ le_rfl

end TTAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TTAux
open MDPFinance.OptimalStopping COAux

variable {E : Type*} [MeasurableSpace E]

lemma reward_le (P : StationaryProblem E) (τ : (ℕ → E) → ℕ∞) (w : ℕ → E) :
    P.reward τ w ≤ (∑ k ∈ Finset.range ((τ w).toNat), P.beta ^ k * max (P.c (w k)) 0)
      + P.beta ^ (τ w).toNat * max (P.g (w (τ w).toNat)) 0 := by
  have hb := beta_pos P
  have hpos : 0 ≤ (∑ k ∈ Finset.range ((τ w).toNat), P.beta ^ k * max (P.c (w k)) 0)
      + P.beta ^ (τ w).toNat * max (P.g (w (τ w).toNat)) 0 :=
    add_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hb.le _) (le_max_right _ _)))
      (mul_nonneg (pow_nonneg hb.le _) (le_max_right _ _))
  unfold StationaryProblem.reward
  cases h : τ w with
  | top => exact hpos.trans_eq' rfl |>.trans (by rw [h])
  | coe m =>
    simp only [ENat.toNat_coe]
    apply add_le_add
    · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hb.le _))
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hb.le _)

lemma lint_le (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hB : P.AssumptionB Pr)
    (x : E) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ τ : (ℕ → E) → ℕ∞, IsStopTime τ → Pr x {w | τ w = ⊤} = 0 →
      ∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x) ≤ C := by
  obtain ⟨C, hC, h⟩ := hB.1 x
  exact ⟨C, hC, fun τ hτ h0 => le_trans (lintegral_mono (fun w =>
    ENNReal.ofReal_le_ofReal (reward_le P τ w))) (h τ hτ h0)⟩

lemma erew_le (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (τ : (ℕ → E) → ℕ∞) (x : E) :
    P.EReward Pr τ x ≤ ((∫⁻ w, ENNReal.ofReal (P.reward τ w) ∂(Pr x) : ℝ≥0∞) : EReal) := by
  rw [← erew_eq P Pr 0]
  have := OSAux.erew_le_pos (P := SP P 0) (Pr := fun _ => Pr) 0 τ x
  simpa only [reward_eq] using this

lemma Vstar_ne_top (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hB : P.AssumptionB Pr)
    (x : E) : P.Vstar Pr x ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := lint_le P hB x
  refine ne_top_of_le_ne_top (b := (C : EReal)) (by simpa using hC.ne) ?_
  refine iSup₂_le (fun τ hτ => (erew_le P Pr τ x).trans ?_)
  exact_mod_cast h τ hτ.1 hτ.2

lemma trunc_le (τ : (ℕ → E) → ℕ∞) (n : ℕ) (w : ℕ → E) : truncTime τ n w ≤ (n : ℕ∞) :=
  min_le_right _ _

lemma fin_of_le {τ : (ℕ → E) → ℕ∞} {n : ℕ} (h : ∀ w, τ w ≤ (n : ℕ∞)) (μ : Measure (ℕ → E)) :
    μ {w | τ w = ⊤} = 0 := by
  have : {w | τ w = ⊤} = ∅ := by
    ext w
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro h'
    have := h w
    rw [h'] at this
    exact absurd this (by simp)
  rw [this, measure_empty]

lemma J_le_V (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (x : E) : P.Jlim x ≤ P.Vstar Pr x := by
  refine iSup_le (fun n => ?_)
  obtain ⟨hs, hle, heq⟩ := tau_props P hPr hB n
  rw [← heq x]
  exact le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ ∧ Pr x {w | τ w = ⊤} = 0) =>
    P.EReward Pr τ x) (tau P Pr n) ⟨hs, fin_of_le hle _⟩ le_rfl

lemma V_le_G (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)}
    (hB : P.AssumptionB Pr) (x : E) : P.Vstar Pr x ≤ P.G Pr x := by
  refine iSup₂_le (fun τ hτ => (hB.2 x τ hτ.1 hτ.2).trans ?_)
  exact le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ) =>
    liminf (fun n : ℕ => P.EReward Pr (truncTime τ n) x) atTop) τ hτ.1 le_rfl

lemma G_le_J (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (x : E) : P.G Pr x ≤ P.Jlim x := by
  refine iSup₂_le (fun τ hτ => ?_)
  rw [liminf_eq_iSup_iInf_of_nat]
  refine iSup_le (fun n => (iInf₂_le n le_rfl).trans ?_)
  exact (le_J P hPr hB n (trunc_stop hτ n) (trunc_le τ n) x).trans (le_iSup (fun n => P.J n x) n)

lemma J_le_TJ (P : StationaryProblem E) (x : E) : P.Jlim x ≤ P.T P.Jlim x := by
  refine iSup_le (fun n => ?_)
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact T_mono P (fun y => le_iSup (fun n => P.J n y) n) x

lemma g_le_Jlim (P : StationaryProblem E) (x : E) : (P.g x : EReal) ≤ P.Jlim x :=
  le_iSup_of_le 0 le_rfl

lemma Jlim_meas (P : StationaryProblem E) : Measurable P.Jlim := by
  unfold StationaryProblem.Jlim
  exact Measurable.iSup (fun n => J_meas P n)

lemma minimal (P : StationaryProblem E) (v : E → EReal) (hv : P.Superharmonic v)
    (hg : ∀ x : E, (P.g x : EReal) ≤ v x) (x : E) : P.Jlim x ≤ v x := by
  have : ∀ n y, P.J n y ≤ v y := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih =>
      intro y
      refine (T_mono P ih y).trans (max_le (hg y) (hv y))
  exact iSup_le (fun n => this n x)

end TTAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TTAux
open MDPFinance.OptimalStopping COAux

variable {E : Type*} [MeasurableSpace E]

def shift (w : ℕ → E) : ℕ → E := fun i => w (i + 1)

lemma stop_shift {ρ : (ℕ → E) → ℕ∞} (hρ : IsStopTime ρ) :
    IsStopTime (fun w => ρ (shift w) + 1) := by
  intro k
  cases k with
  | zero =>
    have : {w : ℕ → E | ρ (shift w) + 1 ≤ ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext w
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, Nat.cast_zero, nonpos_iff_eq_zero]
      exact fun h => absurd h (by simp)
    rw [this]; exact @MeasurableSet.empty _ (pathFiltration E 0)
  | succ j =>
    obtain ⟨T, hT, he⟩ := OSAux.stop_set hρ j
    have hg : Measurable (fun f : Fin (j + 1 + 1) → E => fun i : Fin (j + 1) => f i.succ) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have : {w : ℕ → E | ρ (shift w) + 1 ≤ ((j + 1 : ℕ) : ℕ∞)} =
        (fun w : ℕ → E => fun i : Fin (j + 1 + 1) => w i) ⁻¹'
          ((fun f : Fin (j + 1 + 1) → E => fun i : Fin (j + 1) => f i.succ) ⁻¹' T) := by
      ext w
      simp only [mem_setOf_eq, mem_preimage]
      rw [show ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 by norm_cast,
        ENat.add_le_add_iff_right ENat.one_ne_top]
      have := congrArg (fun s => shift w ∈ s) he
      simp only [mem_setOf_eq, mem_preimage, eq_iff_iff] at this
      rw [this]
      rfl
    rw [this]
    exact MeasurableSpace.measurableSet_comap.2 ⟨_, hg hT, rfl⟩

lemma fin_of_ne {τ : (ℕ → E) → ℕ∞} (h : ∀ w, τ w ≠ ⊤) (μ : Measure (ℕ → E)) :
    μ {w | τ w = ⊤} = 0 := by
  have : {w | τ w = ⊤} = ∅ := by
    ext w; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact h w
  rw [this, measure_empty]

/-- State-dependent horizon: play the `m(X_0)`-stage optimal time. -/
noncomputable def rho (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (m : E → ℕ)
    (w : ℕ → E) : ℕ∞ :=
  tau P Pr (m (w 0)) w

lemma rho_stop (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) {m : E → ℕ} (hm : Measurable m) : IsStopTime (rho P Pr m) := by
  intro k
  have : {w : ℕ → E | rho P Pr m w ≤ (k : ℕ∞)} =
      ⋃ M : ℕ, ({w : ℕ → E | m (w 0) = M} ∩ {w | tau P Pr M w ≤ (k : ℕ∞)}) := by
    ext w
    simp only [rho, mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨m (w 0), rfl, h⟩
    · rintro ⟨M, hM, h⟩; rw [hM]; exact h
  rw [this]
  refine MeasurableSet.iUnion (fun M => MeasurableSet.inter ?_ ((tau_props P hPr hB M).1 k))
  have : {w : ℕ → E | m (w 0) = M} =
      (fun w : ℕ → E => fun i : Fin (k + 1) => w i) ⁻¹' ((fun f : Fin (k + 1) → E => m (f 0)) ⁻¹' {M}) := by
    ext w; rfl
  rw [this]
  exact MeasurableSpace.measurableSet_comap.2
    ⟨_, (hm.comp (measurable_pi_apply _)) (measurableSet_singleton M), rfl⟩

lemma rho_le (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (m : E → ℕ) (w : ℕ → E) :
    rho P Pr m w ≤ (m (w 0) : ℕ∞) := OSAux.hitC_le _ _ _

lemma rho_ne_top (P : StationaryProblem E) (Pr : E → Measure (ℕ → E)) (m : E → ℕ) (w : ℕ → E) :
    rho P Pr m w ≠ ⊤ := ne_top_of_le_ne_top (by simp) (rho_le P Pr m w)

lemma erew_rho (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) {m : E → ℕ} (hm : Measurable m) (y : E) :
    P.EReward Pr (rho P Pr m) y = P.J (m y) y := by
  rw [← (tau_props P hPr hB (m y)).2.2 y]
  have hA : MeasurableSet (m ⁻¹' {m y}) := hm (measurableSet_singleton _)
  have h1 := hPr.2 y 0 (fun _ => m ⁻¹' {m y}) (fun _ => hA)
  rw [indicator_of_mem (show y ∈ m ⁻¹' {m y} from rfl)] at h1
  have hs : {w : ℕ → E | ∀ i ≤ 0, w i ∈ m ⁻¹' {m y}} = {w | m (w 0) = m y} := by
    ext w
    simp only [mem_setOf_eq, nonpos_iff_eq_zero, forall_eq, mem_preimage, mem_singleton_iff]
  rw [hs] at h1
  haveI := hPr.1 y
  have hmeas : MeasurableSet {w : ℕ → E | m (w 0) = m y} :=
    (hm.comp (measurable_pi_apply 0)) (measurableSet_singleton _)
  have hae : ∀ᵐ w ∂(Pr y), m (w 0) = m y := by
    rw [ae_iff]
    have := (prob_compl_eq_zero_iff hmeas).2 h1
    simpa [compl_setOf] using this
  apply ereal_congr_ae
  filter_upwards [hae] with w hw
  simp only [StationaryProblem.reward, rho, hw]

lemma reward_shift (P : StationaryProblem E) (ρ : (ℕ → E) → ℕ∞) (hρ : ∀ w, ρ w ≠ ⊤)
    (x : E) (v : ℕ → E) :
    P.reward (fun w => ρ (shift w) + 1) (OSAux.cons x v) = P.c x + P.beta * P.reward ρ v := by
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (hρ v)
  have hs : shift (OSAux.cons x v) = v := rfl
  rw [reward_of P _ _ (j + 1) (by simp only [hs, ← hj]; norm_cast), reward_of P ρ v j hj.symm]
  rw [Finset.sum_range_succ']
  simp only [OSAux.cons_succ, OSAux.cons_zero, pow_zero, one_mul, pow_succ]
  rw [mul_add, Finset.mul_sum]
  have : ∀ k ∈ Finset.range j, P.beta ^ k * P.beta * P.c (v k) = P.beta * (P.beta ^ k * P.c (v k)) :=
    fun k _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

end TTAux


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TTAux
open MDPFinance.OptimalStopping COAux

variable {E : Type*} [MeasurableSpace E]

lemma V_le_J (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (x : E) : P.Vstar Pr x ≤ P.Jlim x :=
  (V_le_G P hB x).trans (G_le_J P hPr hB x)

lemma Jlim_coe (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (y : E) : (((P.Jlim y).toReal : ℝ) : EReal) = P.Jlim y := by
  apply EReal.coe_toReal
  · exact ne_top_of_le_ne_top (Vstar_ne_top P hB y) (J_le_V P hPr hB y)
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (g_le_Jlim P y)

lemma approx (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (x : E) {ε : ℝ} (hε : 0 < ε) :
    (((P.c x - P.beta * ε : ℝ)) : EReal) +
      (P.beta : EReal) * erealIntegral (P.QX x) P.Jlim ≤ P.Jlim x := by
  have hb := beta_pos P
  set jr : E → ℝ := fun y => (P.Jlim y).toReal with hjr_def
  have hjr : ∀ y, (jr y : EReal) = P.Jlim y := Jlim_coe P hPr hB
  have hjrm : Measurable jr := (Jlim_meas P).ereal_toReal
  have hp : ∀ y, ∃ n, ((jr y - ε : ℝ) : EReal) < P.J n y := by
    intro y
    have : ((jr y - ε : ℝ) : EReal) < P.Jlim y := by
      rw [← hjr]; exact_mod_cast (by linarith : jr y - ε < jr y)
    exact lt_iSup_iff.1 this
  classical
  let m : E → ℕ := fun y => Nat.find (hp y)
  have hm : Measurable m := by
    refine measurable_find hp (fun n => ?_)
    exact measurableSet_lt (measurable_coe_real_ereal.comp (hjrm.sub_const ε)) (J_meas P n)
  have hmspec : ∀ y, ((jr y - ε : ℝ) : EReal) < P.J (m y) y := fun y => Nat.find_spec (hp y)
  have hρ := rho_stop P hPr hB hm
  set τ' : (ℕ → E) → ℕ∞ := fun w => rho P Pr m (shift w) + 1 with hτ'
  have hτs : IsStopTime τ' := stop_shift hρ
  have hτf : ∀ w, τ' w ≠ ⊤ := fun w => by
    simpa [hτ'] using rho_ne_top P Pr m (shift w)
  -- Markov decomposition
  haveI := P.QX_prob x
  have hfin : ∫⁻ w, ENNReal.ofReal (P.reward τ' w) ∂(Pr x) ≠ ⊤ := by
    obtain ⟨C, hC, h⟩ := lint_le P hB x
    exact ne_top_of_le_ne_top hC.ne (h τ' hτs (fin_of_ne hτf _))
  have hmk := OSAux.ereal_markov (P := SP P 0) (Pr := fun _ => Pr) (pathlaw P hPr 0) 0 x
    (F := P.reward τ') (reward_meas' P hτs) (by simpa using hfin)
  have hinner : ∀ y, erealIntegral (Pr y) (fun v => (P.reward τ' (OSAux.cons x v) : EReal)) =
      (P.c x : EReal) + (P.beta : EReal) * P.J (m y) y := by
    intro y
    haveI := hPr.1 y
    have e : (fun v => (P.reward τ' (OSAux.cons x v) : EReal)) =
        fun v => ((P.c x + P.beta * P.reward (rho P Pr m) v : ℝ) : EReal) := by
      funext v; rw [reward_shift P _ (rho_ne_top P Pr m) x v]
    have hr := erew_rho P hPr hB hm y
    unfold StationaryProblem.EReward at hr
    rw [e, OSAux.ereal_shift _ _ _ ((reward_meas' P hρ).const_mul _), ereal_scal _ _ hb, hr]
  have hE : P.EReward Pr τ' x = erealIntegral (P.QX x)
      (fun y => (P.c x : EReal) + (P.beta : EReal) * P.J (m y) y) := by
    unfold StationaryProblem.EReward
    rw [hmk]
    simp_rw [hinner]
    rfl
  have hlow : erealIntegral (P.QX x) (fun y => (((P.c x - P.beta * ε) + P.beta * jr y : ℝ) : EReal))
      ≤ P.EReward Pr τ' x := by
    rw [hE]
    apply OSAux.ereal_mono
    intro y
    have : (((P.c x - P.beta * ε) + P.beta * jr y : ℝ) : EReal) =
        (P.c x : EReal) + (P.beta : EReal) * ((jr y - ε : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
    rw [this]
    exact add_le_add le_rfl (emul_mono hb.le (hmspec y).le)
  rw [OSAux.ereal_shift _ _ _ (hjrm.const_mul _), ereal_scal _ _ hb] at hlow
  have hI : erealIntegral (P.QX x) (fun y => (jr y : EReal)) = erealIntegral (P.QX x) P.Jlim := by
    congr 1; funext y; exact hjr y
  rw [hI] at hlow
  refine hlow.trans ((le_iSup₂_of_le (f := fun τ (_ : IsStopTime τ ∧ Pr x {w | τ w = ⊤} = 0) =>
    P.EReward Pr τ x) τ' ⟨hτs, fin_of_ne hτf _⟩ le_rfl).trans (V_le_J P hPr hB x))

lemma superharm (P : StationaryProblem E) {Pr : E → Measure (ℕ → E)} (hPr : P.IsPathLaw Pr)
    (hB : P.AssumptionB Pr) (x : E) :
    (P.c x : EReal) + (P.beta : EReal) * erealIntegral (P.QX x) P.Jlim ≤ P.Jlim x := by
  have hb := beta_pos P
  have H := fun ε (hε : 0 < ε) => approx P hPr hB x hε
  rw [← Jlim_coe P hPr hB x] at H ⊢
  generalize erealIntegral (P.QX x) P.Jlim = I at H ⊢
  generalize (P.Jlim x).toReal = j at H ⊢
  revert H
  induction I using EReal.rec with
  | bot => intro H; rw [EReal.coe_mul_bot_of_pos hb, EReal.add_bot]; exact bot_le
  | top =>
    intro H
    have := H 1 one_pos
    rw [EReal.coe_mul_top_of_pos hb, EReal.coe_add_top] at this
    exact absurd this (by simp)
  | coe I =>
    intro H
    have H' : ∀ ε, 0 < ε → P.c x - P.beta * ε + P.beta * I ≤ j := by
      intro ε hε
      have := H ε hε
      rw [← EReal.coe_mul, ← EReal.coe_add] at this
      exact_mod_cast this
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    have := H' (δ / P.beta) (div_pos hδ hb)
    rw [mul_div_cancel₀ _ hb.ne'] at this
    linarith

end TTAux

open MDPFinance.OptimalStopping TTAux in
theorem solution {E : Type*} [MeasurableSpace E] (P : StationaryProblem E)
    (Pr : E → Measure (ℕ → E)) (hPr : P.IsPathLaw Pr) (hB : P.AssumptionB Pr) :
    (∀ x : E, P.Vstar Pr x = P.Jlim x ∧ P.G Pr x = P.Jlim x) ∧
    (∀ x : E, P.Jlim x = P.T P.Jlim x) ∧
    (P.Superharmonic P.Jlim ∧ (∀ x : E, (P.g x : EReal) ≤ P.Jlim x) ∧
      ∀ v : E → EReal, P.Superharmonic v → (∀ x : E, (P.g x : EReal) ≤ v x) →
        ∀ x : E, P.Jlim x ≤ v x) := by
  refine ⟨fun x => ⟨le_antisymm (V_le_J P hPr hB x) (J_le_V P hPr hB x),
    le_antisymm (G_le_J P hPr hB x) ((J_le_V P hPr hB x).trans (V_le_G P hB x))⟩,
    fun x => le_antisymm (J_le_TJ P x) (max_le (g_le_Jlim P x) (superharm P hPr hB x)),
    superharm P hPr hB, g_le_Jlim P, fun v hv hg x => minimal P v hv hg x⟩
