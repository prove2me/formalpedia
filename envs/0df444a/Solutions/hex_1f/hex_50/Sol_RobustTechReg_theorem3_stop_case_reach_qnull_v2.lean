-- Prove2me | solution 1 for RobustTechReg.theorem3_stop_case_reach_qnull_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:58:23.173634+00:00
-- url     : https://prove2.me/submissions/6a0b9d74-84e0-4096-944d-07ad603784dc

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_40.hex_28.Thm_RobustTechReg_theorem3_cond_hard_limit_v2
import Theorems.hex_da.hex_a6.Thm_RobustTechReg_theorem3_cond_corollary2_v2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}

lemma lvl_le_iff (a b : L.Lvl) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Iff.rfl
lemma lvl_lt_iff (a b : L.Lvl) : a < b ↔ (a : ℝ) < (b : ℝ) := Iff.rfl

lemma bddBelow_carrier (L : TechSpace) : BddBelow L.carrier := L.isCompact.bddBelow
lemma bddAbove_carrier (L : TechSpace) : BddAbove L.carrier := L.isCompact.bddAbove

lemma bot_le' (l : L.Lvl) : L.bot ≤ l := by
  rw [lvl_le_iff]; exact csInf_le (bddBelow_carrier L) l.2

lemma le_top' (l : L.Lvl) : (l : ℝ) ≤ L.top := le_csSup (bddAbove_carrier L) l.2

lemma top_mem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

/-- The largest level below a real number `r` (if there is one). -/
lemma exists_floor (L : TechSpace) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ ∀ l : L.Lvl, (l : ℝ) ≤ r → l ≤ i) ∨ (∀ l : L.Lvl, r < l) := by
  by_cases h : (L.carrier ∩ Set.Iic r).Nonempty
  · left
    have hc : IsCompact (L.carrier ∩ Set.Iic r) := L.isCompact.inter_right isClosed_Iic
    have hm := hc.sSup_mem h
    refine ⟨⟨_, hm.1⟩, hm.2, fun l hl => ?_⟩
    exact le_csSup hc.bddAbove ⟨l.2, hl⟩
  · right
    intro l
    by_contra hl
    exact h ⟨l, l.2, le_of_not_gt hl⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

/-- `{ℓ ≤ r}` for a real `r ≥ j`-free bound: it lies in `F i` for the floor level `i` of `r`. -/
lemma stop_real_le (ℓ : Ω → L.Lvl) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓ ω ≤ i}) ∨
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = ∅ := by
  rcases exists_floor L r with ⟨i, hi, hmax⟩ | hnone
  · left
    refine ⟨i, hi, ?_⟩
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hi⟩
  · right
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hnone _

lemma isStopLevel_iff {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} :
    IsStopLevel F ℓ ↔ ∀ i : L.Lvl, MeasurableSet[F i] {ω | ℓ ω ≤ i} := by
  unfold IsStopLevel IsStoppingTime
  simp only [WithTop.coe_le_coe]

lemma measurableSet_stop_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : MeasurableSet[F i] {ω | ℓ ω ≤ i} := isStopLevel_iff.1 hℓ i

/-- `{ℓ ≤ r}` is `F j`-measurable whenever `r ≤ j`. -/
lemma measurableSet_stop_real_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) (j : L.Lvl) (hrj : r ≤ j) : MeasurableSet[F j] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]
    exact F.mono (show i ≤ j from (lvl_le_iff _ _).2 (le_trans hi hrj)) _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact @MeasurableSet.empty _ (F j)

lemma measurableSet_stop_real_le' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) : MeasurableSet[m0] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]; exact F.le i _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact MeasurableSet.empty

lemma measurable_val_of_le {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : ∀ r : ℝ, MeasurableSet[m] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r}) :
    Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  letI : MeasurableSpace Ω := m
  exact measurable_of_Iic h

lemma measurable_of_val {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ))) : Measurable[m] ℓ :=
  @Measurable.subtype_mk Ω ℝ m _ _ _ h (fun ω => (ℓ ω).2)

lemma measurable_stop {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable ℓ :=
  measurable_of_val (measurable_val_of_le (measurableSet_stop_real_le' hℓ))

lemma isStopLevel_const (F : Filtration L.Lvl m0) (i : L.Lvl) : IsStopLevel F (fun _ : Ω => i) :=
  isStoppingTime_const F i

lemma isStopLevel_max {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => max (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | max (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∩ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).inter (h₂ i)

lemma isStopLevel_min {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => min (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | min (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∪ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).union (h₂ i)


/-! ### The stopped σ-algebra -/

lemma stopSigma_le (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact (iSup_le F.le) s hs.1

lemma measurableSet_stopSigma_iff_aux {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (hℓ : IsStopLevel F ℓ) (hA : MeasurableSet[stopSigma F ℓ] A) :
    MeasurableSet[⨆ t, F t] A ∧ ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := by
  unfold stopSigma at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact ht
  | empty => exact ⟨@MeasurableSet.empty _ (⨆ t, F t), fun i => by
      simp only [Set.empty_inter]; exact @MeasurableSet.empty _ (F i)⟩
  | compl t _ ih =>
    refine ⟨ih.1.compl, fun i => ?_⟩
    have : tᶜ ∩ {ω | ℓ ω ≤ i} = {ω | ℓ ω ≤ i} \ (t ∩ {ω | ℓ ω ≤ i}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]
    exact (measurableSet_stop_le hℓ i).diff (ih.2 i)
  | iUnion s _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, fun i => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n => (ih n).2 i


lemma measurableSet_stopSigma_of {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (h1 : MeasurableSet[⨆ t, F t] A) (h2 : ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i})) :
    MeasurableSet[stopSigma F ℓ] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩

lemma measurableSet_stopSigma_inter {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A) (i : L.Lvl) :
    MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := (measurableSet_stopSigma_iff_aux hℓ hA).2 i

lemma le_iSup_F (F : Filtration L.Lvl m0) (i : L.Lvl) {A : Set Ω} (hA : MeasurableSet[F i] A) :
    MeasurableSet[⨆ t, F t] A := le_iSup (fun t => F t) i A hA

lemma measurable_stopSigma_val {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  refine measurable_val_of_le fun r => measurableSet_stopSigma_of ?_ fun i => ?_
  · rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
    · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hℓ j)
    · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} ∩ {ω | ℓ ω ≤ i} = {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, lvl_le_iff]
    rw [this]
    exact measurableSet_stop_real_le hℓ _ i (min_le_right _ _)

lemma measurable_stopSigma {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] ℓ := measurable_of_val (measurable_stopSigma_val hℓ)

/-! ### Bounded continuous payoffs on the technology space -/

lemma compactSpace (L : TechSpace) : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact

lemma exists_bound (f : L.Lvl → ℝ) (hf : Continuous f) : ∃ C, ∀ l, |f l| ≤ C := by
  haveI := compactSpace L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun l => by simpa [Real.norm_eq_abs] using hC l (Set.mem_univ l)⟩

/-- A payoff `w` is continuous on the technology space. -/
def ContW (L : TechSpace) (w : StatePayoff) : Prop :=
  Continuous (fun l : L.Lvl => w.good l) ∧ Continuous (fun l : L.Lvl => w.bad l)

lemma contW_of_principal (L : TechSpace) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ContW L v := by
  constructor
  · have h := hv.good_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)
  · have h := hv.bad_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)

lemma contW_comp (L : TechSpace) {v : StatePayoff} (hv : ContW L v) {g : ℝ → ℝ}
    (hg : Continuous g) : ContW L (v.comp g) :=
  ⟨hg.comp hv.1, hg.comp hv.2⟩

lemma continuous_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have := hg.continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma contW_of_prefs (L : TechSpace) {v u : StatePayoff} (hv : IsPrincipalPayoff v)
    (hu : u ∈ AgentPrefs v) : ContW L u := by
  obtain ⟨g, _, hgc, rfl⟩ := hu
  exact contW_comp L (contW_of_principal L hv) (continuous_of_convex hgc)

/-- The realized payoff `w(θ, ℓ)`. -/
noncomputable def rv (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => w.ind (M.θ ω) (ℓ ω)

/-- `J(ℓ) = E[w(θ, ℓ)]`. -/
noncomputable def J (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : ℝ := ∫ ω, rv M w ℓ ω ∂M.P

lemma θ_abs_le (M : Model Ω) (ω : Ω) : |M.θ ω| ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_nonneg (M : Model Ω) (ω : Ω) : 0 ≤ M.θ ω := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_le_one (M : Model Ω) (ω : Ω) : M.θ ω ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma ind_eq (w : StatePayoff) (μ l : ℝ) : w.ind μ l = w.bad l + μ * (w.good l - w.bad l) := by
  unfold StatePayoff.ind; ring


lemma measurable_comp_lvl {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl} (hℓ : Measurable[m] ℓ)
    {f : L.Lvl → ℝ} (hf : Continuous f) : Measurable[m] (fun ω => f (ℓ ω)) :=
  hf.measurable.comp hℓ

lemma abs_ind_le (w : StatePayoff) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (l : ℝ) {Ca Cb : ℝ}
    (ha : |w.good l| ≤ Ca) (hb : |w.bad l| ≤ Cb) : |w.ind μ l| ≤ Ca + Cb := by
  unfold StatePayoff.ind
  have e1 : |μ * w.good l| ≤ |w.good l| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have e2 : |(1 - μ) * w.bad l| ≤ |w.bad l| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - μ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith [abs_add_le (μ * w.good l) ((1 - μ) * w.bad l)]

lemma measurable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Measurable (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  exact (M.θ_meas.mul ha).add ((measurable_const.sub M.θ_meas).mul hb)

lemma rv_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ (ℓ : Ω → L.Lvl) ω, |rv M w ℓ ω| ≤ C := by
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  exact ⟨Ca + Cb, fun ℓ ω => abs_ind_le w (θ_nonneg M ω) (θ_le_one M ω) _ (hCa _) (hCb _)⟩

lemma integrable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Integrable (rv M w ℓ) M.P := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  exact Integrable.of_bound (measurable_rv M hw hℓ).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ℓ ω)

/-- **Tower property**: `E[W(µ_ℓ, ℓ)] = E[w(θ, ℓ)]` for every stopping level `ℓ`. -/
lemma payVal_eq (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {w : StatePayoff} (hw : ContW L w) : payVal M F w ℓ = J M w ℓ := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h.symm)
  have e1 : payVal M F w ℓ = ∫ ω, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold payVal belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdc, integral_add hb hdθ, key]


/-! ### Extended-real expectations -/

lemma eExp_congr_ae (P : Measure Ω) {X Y : Ω → EReal} (h : X =ᵐ[P] Y) : eExp P X = eExp P Y := by
  unfold eExp
  have h1 : ∫⁻ ω, (-X ω).toENNReal ∂P = ∫⁻ ω, (-Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (X ω).toENNReal ∂P = ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [h1, h2]

lemma eExp_coe (P : Measure Ω) {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => ((f ω : ℝ) : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  unfold eExp
  have hneg : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hpos : ∀ ω, (((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (f ω) := fun ω =>
    EReal.real_coe_toENNReal _
  simp_rw [hneg, hpos]
  have h1 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := hf.lintegral_lt_top.ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

lemma eExp_eq_bot (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ ω ∈ B, X ω = ⊥) : eExp P X = ⊥ := by
  unfold eExp
  have : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * P B := (ENNReal.top_mul hpos).symm
      _ = ∫⁻ ω, B.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P := (lintegral_indicator_const hB _).symm
      _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, hX ω hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  rw [if_pos this]

variable {M : Model Ω}

lemma integrable_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) :
    Integrable (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := (measurable_stopSigma hℓ).mono hm le_rfl
  have ham : Measurable (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    hbm.aestronglyMeasurable Cb (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω) M.P :=
    integrable_condExp.bdd_mul (ham.sub hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _)))
  have : (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) =
      fun ω => w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω := by
    ext ω; rw [ind_eq]; ring
  rw [this]; exact hb.add hdc

lemma sandbox_apply (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) :
    sandbox ℓbar s ω = if s ≤ ℓbar ω then 0 else ⊤ := rfl

open Classical in
/-- The agent's objective under the sandbox: `E[u(θ, ℓ)]` if `ℓ ≤ ℓ̄` a.s., and `−∞` otherwise. -/
lemma agentObj_sandbox {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {ℓbar : Ω → L.Lvl} (hℓbar : Measurable ℓbar) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    agentObj S F u (sandbox ℓbar) ℓ =
      if ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω then ((J M u ℓ : ℝ) : EReal) else ⊥ := by
  unfold agentObj
  split_ifs with h
  · rw [eExp_congr_ae M.P (Y := fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal))]
    · rw [eExp_coe M.P (integrable_ind_belief M hℓ hu), ← payVal, payVal_eq M hℓ hu]
    · filter_upwards [h] with ω hω
      rw [sandbox_apply, if_pos hω, sub_zero]
  · have hB : MeasurableSet {ω | ℓbar ω < ℓ ω} :=
      measurableSet_lt hℓbar (measurable_stop hℓ)
    refine eExp_eq_bot M.P hB ?_ fun ω hω => ?_
    · intro h0
      apply h
      have : ∀ᵐ ω ∂M.P, ω ∉ {ω | ℓbar ω < ℓ ω} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with ω hω
      simpa [not_lt] using hω
    · rw [sandbox_apply, if_neg (not_le.mpr hω)]
      simp


/-! ### Countable suprema and infima of stopping levels -/

lemma bddAbove_range_lvl (f : ℕ → L.Lvl) : BddAbove (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddAbove_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma bddBelow_range_lvl (f : ℕ → L.Lvl) : BddBelow (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddBelow_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma iSup_mem_L (f : ℕ → L.Lvl) : (⨆ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csSup_mem_closure (Set.range_nonempty _) (bddAbove_range_lvl f))

lemma iInf_mem_L (f : ℕ → L.Lvl) : (⨅ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csInf_mem_closure (Set.range_nonempty _) (bddBelow_range_lvl f))

/-- Pointwise supremum of countably many levels. -/
noncomputable def lsup (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨆ n, ((ℓs n ω : L.Lvl) : ℝ), iSup_mem_L (fun n => ℓs n ω)⟩

/-- Pointwise infimum of countably many levels. -/
noncomputable def linf (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨅ n, ((ℓs n ω : L.Lvl) : ℝ), iInf_mem_L (fun n => ℓs n ω)⟩

lemma lsup_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((lsup ℓs ω : L.Lvl) : ℝ) = ⨆ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma linf_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((linf ℓs ω : L.Lvl) : ℝ) = ⨅ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma le_lsup (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : ℓs n ω ≤ lsup ℓs ω := by
  rw [lvl_le_iff, lsup_val]
  exact le_ciSup (bddAbove_range_lvl (fun n => ℓs n ω)) n

lemma linf_le (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : linf ℓs ω ≤ ℓs n ω := by
  rw [lvl_le_iff, linf_val]
  exact ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n

lemma isStopLevel_lsup {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (lsup ℓs) := by
  rw [isStopLevel_iff]
  intro i
  have : {ω | lsup ℓs ω ≤ i} = ⋂ n, {ω | ℓs n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, lvl_le_iff, lsup_val]
    exact ciSup_le_iff (bddAbove_range_lvl (fun n => ℓs n ω))
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_stop_le (h n) i

lemma isStopLevel_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (linf ℓs) := by
  rw [isStopLevel_iff]
  intro t
  refine hrc t _ ?_
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hset : {ω | linf ℓs ω ≤ t} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, lvl_le_iff, linf_val]
    constructor
    · intro hω k
      have hpos : (0 : ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt hω (lt_add_of_pos_right _ hpos))
      exact ⟨n, hn.le⟩
    · intro hω
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨n, hn⟩ := hω k
      have h1 : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      have h2 := ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_
  set r : ℝ := (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ) with hr
  have htr : (t : ℝ) ≤ r := by
    have : (0:ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
    linarith
  have hrε : r < (t : ℝ) + ε := by
    rw [hr]
    have : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith
  rcases exists_floor L r with ⟨i, hir, hmax⟩ | hnone
  · have heq : {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓs n ω ≤ i} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hir⟩
    rw [heq]
    have hti : t ≤ i := hmax t htr
    exact le_iSup₂ (f := fun l' (_ : t ≤ l' ∧ (l' : ℝ) < (t : ℝ) + ε) => F l') i
      ⟨hti, lt_of_le_of_lt hir hrε⟩ _ (measurableSet_stop_le (h n) i)
  · exact absurd (hnone t) (not_lt.mpr htr)

/-! ### Continuity of `J` along converging stopping levels -/

lemma J_tendsto (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓs : ℕ → Ω → L.Lvl}
    {ℓ : Ω → L.Lvl} (hmeas : ∀ n, Measurable (ℓs n))
    (hlim : ∀ ω, Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (ℓ ω : ℝ))) :
    Tendsto (fun n => J M w (ℓs n)) atTop (𝓝 (J M w ℓ)) := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  unfold J
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_rv M hw (hmeas n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ ω) (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun n => ℓs n ω) atTop (𝓝 (ℓ ω)) := tendsto_subtype_rng.mpr (hlim ω)
  unfold rv StatePayoff.ind
  have ha := (hw.1.tendsto (ℓ ω)).comp h1
  have hb := (hw.2.tendsto (ℓ ω)).comp h1
  exact (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)

lemma tendsto_lsup_of_monotone {ℓs : ℕ → Ω → L.Lvl} (hmono : ∀ ω, Monotone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (lsup ℓs ω : ℝ)) := by
  rw [lsup_val]
  exact tendsto_atTop_ciSup (fun a b hab => (hmono ω hab)) (bddAbove_range_lvl _)

lemma tendsto_linf_of_antitone {ℓs : ℕ → Ω → L.Lvl} (hanti : ∀ ω, Antitone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (linf ℓs ω : ℝ)) := by
  rw [linf_val]
  exact tendsto_atTop_ciInf (fun a b hab => (hanti ω hab)) (bddBelow_range_lvl _)


/-! ### Existence of a (largest) optimal stopping level -/

/-- Feasible stopping levels: `F`-stopping levels below `τ` almost surely. -/
def Feas (M : Model Ω) (F : Filtration L.Lvl m0) (τ ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F ℓ ∧ ∀ᵐ ω ∂M.P, ℓ ω ≤ τ ω

lemma feas_max {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => max (a ω) (b ω)) :=
  ⟨isStopLevel_max ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact max_le h1 h2⟩

lemma feas_min {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => min (a ω) (b ω)) :=
  ⟨isStopLevel_min ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact le_trans (min_le_left _ _) h1⟩

lemma feas_lsup {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (lsup ℓs) := by
  refine ⟨isStopLevel_lsup fun n => (h n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, ℓs n ω ≤ τ ω := ae_all_iff.mpr fun n => (h n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, lsup_val]
  exact ciSup_le fun n => hω n

lemma feas_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (linf ℓs) := by
  refine ⟨isStopLevel_linf hrc fun n => (h n).1, ?_⟩
  filter_upwards [(h 0).2] with ω hω
  exact le_trans (linf_le ℓs 0 ω) hω

lemma rv_max_min (M : Model Ω) (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  unfold rv
  rcases le_total (a ω) (b ω) with h | h
  · simp only [max_eq_right h, min_eq_left h]; ring
  · simp only [max_eq_left h, min_eq_right h]

lemma J_max_min (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {a b : Ω → L.Lvl}
    (ha : Measurable a) (hb : Measurable b) :
    J M w (fun ω => max (a ω) (b ω)) + J M w (fun ω => min (a ω) (b ω)) = J M w a + J M w b := by
  unfold J
  rw [← integral_add (integrable_rv M hw (ha.max hb)) (integrable_rv M hw (ha.min hb)),
    ← integral_add (integrable_rv M hw ha) (integrable_rv M hw hb)]
  congr 1; ext ω; exact rv_max_min M w a b ω

lemma J_le_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ ℓ : Ω → L.Lvl, Measurable ℓ → J M w ℓ ≤ C := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  refine ⟨C, fun ℓ hℓ => ?_⟩
  unfold J
  calc ∫ ω, rv M w ℓ ω ∂M.P ≤ ∫ _ω, C ∂M.P :=
        integral_mono (integrable_rv M hw hℓ) (integrable_const C) fun ω => (abs_le.mp (hC ℓ ω)).2
    _ = C := by simp

/-- Running maximum `max (ℓs m, …, ℓs (m+n))`. -/
noncomputable def rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmax_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmax ℓs m (n + 1) ω = max (rmax ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmax_mono (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Monotone fun n => rmax ℓs m n ω :=
  monotone_nat_of_le_succ fun n => by rw [rmax_succ]; exact le_max_left _ _

lemma le_rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → ℓs (m + k) ω ≤ rmax ℓs m n ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmax_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (ih k (Nat.lt_succ_iff.mp h)) (le_max_left _ _)
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact le_max_right _ _

lemma rmax_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → ℓs (m + k) ω ≤ x) → rmax ℓs m n ω ≤ x := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmax_succ]
    exact max_le (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmax_feas {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) (m : ℕ) : ∀ n, Feas M F τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact feas_max ih (h _)

theorem exists_opt (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ℓ, Feas M F τ ℓ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, Feas M F τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : Feas M F τ (fun _ => L.bot) :=
    ⟨isStopLevel_const F L.bot, ae_of_all _ fun ω => bot_le' _⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, Feas M F τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, Feas M F τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  have hmax : ∀ a b, Feas M F τ a → Feas M F τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feas_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feas hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, Feas M F τ (σ m) := fun m => feas_lsup (rmax_feas hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feas hℓsF m n))
      (tendsto_lsup_of_monotone (rmax_mono ℓs m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax ℓs (m+1)) ω ≤ lsup (rmax ℓs m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le ℓs (m+1) ω (lsup (rmax ℓs m) ω) n fun k _ => ?_)
    have h1 := le_rmax ℓs m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  refine ⟨linf σ, feas_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ


lemma integrable_val (M : Model Ω) {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    Integrable (fun ω => ((ℓ ω : L.Lvl) : ℝ)) M.P := by
  haveI := M.isProb
  refine Integrable.of_bound (measurable_subtype_coe.comp hℓ).aestronglyMeasurable
    (|L.top| + |((L.bot : L.Lvl) : ℝ)|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := bot_le' (ℓ ω)
  have h2 := le_top' (ℓ ω)
  rw [lvl_le_iff] at h1
  constructor
  · linarith [neg_abs_le ((L.bot : L.Lvl) : ℝ), abs_nonneg L.top]
  · linarith [le_abs_self L.top, abs_nonneg ((L.bot : L.Lvl) : ℝ)]

theorem exists_largest (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ρ, (Feas M F τ ρ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (Feas M F τ ℓ' ∧ ∀ ℓ'', Feas M F τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_opt M hrc (τ := τ) hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => Feas M F τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feas_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feas_min ha.1 hb.1)
    linarith [ha.2, hb.2]
  let E : (Ω → L.Lvl) → ℝ := fun ℓ => ∫ ω, ((ℓ ω : L.Lvl) : ℝ) ∂M.P
  have hEle : ∀ ℓ : Ω → L.Lvl, Measurable ℓ → E ℓ ≤ L.top := by
    intro ℓ hℓ
    calc E ℓ ≤ ∫ _ω, L.top ∂M.P :=
          integral_mono (integrable_val M hℓ) (integrable_const _) fun ω => le_top' (ℓ ω)
      _ = L.top := by simp
  have hEmono : ∀ a b : Ω → L.Lvl, Measurable a → Measurable b → (∀ ω, a ω ≤ b ω) → E a ≤ E b :=
    fun a b ha hb hab => integral_mono (integrable_val M ha) (integrable_val M hb) fun ω => hab ω
  set Es : Set ℝ := {x | ∃ ℓ, Opt ℓ ∧ E ℓ = x} with hEs
  have hEne : Es.Nonempty := ⟨_, ℓ0, ⟨hℓ0F, le_rfl⟩, rfl⟩
  have hEbdd : BddAbove Es := ⟨L.top, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hEle ℓ (hmeas hℓ.1)⟩
  set s := sSup Es with hs
  have happ : ∀ n : ℕ, ∃ ℓ, Opt ℓ ∧ s - 1 / ((n : ℝ) + 1) < E ℓ := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hEne (show s - 1 / ((n:ℝ) + 1) < s by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ρs hρsO hρsE using happ
  have hRO : ∀ n, Opt (rmax ρs 0 n) := by
    intro n
    induction n with
    | zero => exact hρsO 0
    | succ n ih => exact hOptmax _ _ ih (hρsO _)
  have hρF : Feas M F τ (lsup (rmax ρs 0)) := feas_lsup fun n => (hRO n).1
  have hρJ : V ≤ J M w (lsup (rmax ρs 0)) :=
    ge_of_tendsto (J_tendsto M hw (fun n => hmeas (hRO n).1) (tendsto_lsup_of_monotone (rmax_mono ρs 0)))
      (Eventually.of_forall fun n => (hRO n).2)
  have hρE : s ≤ E (lsup (rmax ρs 0)) := by
    have hlim : Tendsto (fun n : ℕ => E (lsup (rmax ρs 0)) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (E (lsup (rmax ρs 0)))) := by
      have := (tendsto_const_nhds (x := E (lsup (rmax ρs 0)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 : E (ρs n) ≤ E (rmax ρs 0 n) := hEmono _ _ (hmeas (hρsO n).1) (hmeas (hRO n).1)
      fun ω => by have := le_rmax ρs 0 ω n n le_rfl; rwa [Nat.zero_add] at this
    have h2 : E (rmax ρs 0 n) ≤ E (lsup (rmax ρs 0)) := hEmono _ _ (hmeas (hRO n).1)
      (hmeas hρF) fun ω => le_lsup _ n ω
    have h3 := hρsE n
    linarith
  refine ⟨lsup (rmax ρs 0), ⟨hρF, fun ℓ' hℓ' => le_trans (hℓ0 ℓ' hℓ') hρJ⟩, ?_⟩
  rintro ℓ' ⟨hF', hopt'⟩
  set ρ := lsup (rmax ρs 0) with hρ
  have hO' : Opt ℓ' := ⟨hF', hopt' ℓ0 hℓ0F⟩
  have hOm : Opt (fun ω => max (ℓ' ω) (ρ ω)) := hOptmax _ _ hO' ⟨hρF, hρJ⟩
  have hEm : E (fun ω => max (ℓ' ω) (ρ ω)) ≤ E ρ := le_trans (le_csSup hEbdd ⟨_, hOm, rfl⟩) hρE
  have hmm : Measurable (fun ω => max (ℓ' ω) (ρ ω)) := (hmeas hF').max (hmeas hρF)
  have hnn : 0 ≤ᵐ[M.P] fun ω => ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ) :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((lvl_le_iff _ _).1 (le_max_right _ _))
  have hint := (integrable_val M hmm).sub (integrable_val M (hmeas hρF))
  have hzero : ∫ ω, (((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ)) ∂M.P = 0 := by
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))]
    have := integral_nonneg_of_ae hnn
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))] at this
    exact le_antisymm (by linarith) this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω
  have : ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) = ((ρ ω : L.Lvl) : ℝ) := by
    simpa [sub_eq_zero] using hω
  have h2 : max (ℓ' ω) (ρ ω) = ρ ω := Subtype.ext this
  rw [← h2]; exact le_max_left _ _


/-! ### Convexity: continuation incentives under `v` transfer to `u = g ∘ v` -/

/-- The right derivative of `g`. -/
noncomputable def rd (g : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin g (Set.Ioi x) x

lemma rd_mono {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) : Monotone (rd g) := by
  intro x y hxy
  have := hgc.monotoneOn_rightDeriv (by simp : x ∈ interior Set.univ) (by simp) hxy
  exact this

lemma rd_le_slope {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    rd g x * (y - x) ≤ g y - g x := by
  have h := hgc.rightDeriv_le_slope_of_mem_interior (by simp : x ∈ interior Set.univ)
    (Set.mem_univ y) hxy
  rw [slope_def_field] at h
  unfold rd
  rwa [le_div_iff₀ (sub_pos.mpr hxy)] at h

lemma slope_le_rd {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    g y - g x ≤ rd g y * (y - x) := by
  have h := hgc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x)
    (by simp : y ∈ interior Set.univ) hxy
  have h2 := hgc.leftDeriv_le_rightDeriv_of_mem_interior (by simp : y ∈ interior Set.univ)
  rw [slope_def_field] at h
  unfold rd
  rw [div_le_iff₀ (sub_pos.mpr hxy)] at h
  nlinarith [sub_pos.mpr hxy]

lemma rd_nonneg {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) (x : ℝ) :
    0 ≤ rd g x := by
  have h := slope_le_rd hgc (show x - 1 < x by linarith)
  have : g (x - 1) < g x := hg (by linarith)
  nlinarith

/-- The pointwise convexity bound behind Lemma 2: continuing from `m` to `p ≥ m` changes
`g ∘ v` by at least `g'₊(v(1,m))` times the change in `v`, in both states. -/
lemma convex_gain {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x1 y1 x0 y0 : ℝ}
    (h1 : x1 ≤ y1) (h0 : y0 ≤ x0) (h01 : x0 ≤ x1) :
    rd g x1 * (y1 - x1) ≤ g y1 - g x1 ∧ rd g x1 * (y0 - x0) ≤ g y0 - g x0 := by
  constructor
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; simp
    · exact rd_le_slope hgc h
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [h]; simp
    · have e1 := slope_le_rd hgc h
      have e2 := rd_mono hgc h01
      have : 0 ≤ x0 - y0 := by linarith
      nlinarith


lemma v_facts {v : StatePayoff} (hv : IsPrincipalPayoff v) {m p : L.Lvl} (hmp : m ≤ p) :
    v.good m ≤ v.good p ∧ v.bad p ≤ v.bad m ∧ v.bad m ≤ v.good m := by
  have hm0 : (0 : ℝ) ≤ m := L.nonneg m.2
  have hp0 : (0 : ℝ) ≤ p := L.nonneg p.2
  refine ⟨hv.good_strictMono.monotoneOn hm0 hp0 hmp, hv.bad_strictAnti.antitoneOn hm0 hp0 hmp, ?_⟩
  have h1 : v.good 0 ≤ v.good m := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hm0 hm0
  have h2 : v.bad m ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hm0 hm0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  linarith

lemma gain_pt {v : StatePayoff} (hv : IsPrincipalPayoff v) {g : ℝ → ℝ}
    (hgc : ConvexOn ℝ Set.univ g) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) {m p : L.Lvl} (hmp : m ≤ p) :
    rd g (v.good m) * (v.ind θ p - v.ind θ m) ≤ (v.comp g).ind θ p - (v.comp g).ind θ m := by
  obtain ⟨h1, h0, h01⟩ := v_facts hv hmp
  obtain ⟨e1, e0⟩ := convex_gain hgc h1 h0 h01
  rcases hθ with rfl | rfl
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith

lemma ereal_coe_le_bot {x : ℝ} : ¬ ((x : EReal) ≤ ⊥) := by
  intro h; exact EReal.coe_ne_bot x (le_bot_iff.mp h)

/-- **Lower bound for the sandbox** (the core of the proof of Theorem 1): whatever the agent's
learning process and preference, the agent's largest optimal stopping level under the sandbox
`φ*` gives the principal at least the payoff of the direct-experimentation level `ℓ̄`. -/
theorem sandbox_lower_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) :
    J M M.v ℓbar ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hℓs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (ℓbar ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hfeas.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ ℓbar ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then ℓbar ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | ℓbar ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ ω, ℓ' ω ≤ ℓbar ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact le_rfl
    · simp only [hℓ'_def, if_neg hω]; exact hmle ω
  -- the multiplier `c = g'₊(v(1, m))`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm).sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos (ae_of_all _ hℓ'le)]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : ℓbar ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = ℓbar ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v ℓbar - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm) (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith


/-! ### The sandbox is an adaptive mechanism in `Φ` -/

lemma measurableSet_lt_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | ℓ ω < l} := by
  have : {ω | ℓ ω < l} = ⋃ n : ℕ, {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ (l : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lvl_lt_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_stop_real_le hℓ _ l (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

lemma measurableSet_ge_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | l ≤ ℓ ω} := by
  have : {ω | l ≤ ℓ ω} = {ω | ℓ ω < l}ᶜ := by ext ω; simp [not_lt]
  rw [this]; exact (measurableSet_lt_lvl hℓ l).compl

lemma sandbox_adapted {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel F ℓbar)
    (l : L.Lvl) : Measurable[F l] (sandbox ℓbar l) := by
  classical
  unfold sandbox
  exact Measurable.ite (measurableSet_ge_lvl hℓbar l) measurable_const measurable_const

lemma sandbox_lsc (ℓbar : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => sandbox ℓbar l ω) := by
  intro x y hy
  show ∀ᶠ x' in 𝓝 x, y < sandbox ℓbar x' ω
  change y < sandbox ℓbar x ω at hy
  by_cases hx : x ≤ ℓbar ω
  · rw [sandbox_apply, if_pos hx] at hy
    refine Eventually.of_forall fun x' => ?_
    by_cases h : x' ≤ ℓbar ω
    · simp only [sandbox_apply, if_pos h]; exact hy
    · simp only [sandbox_apply, if_neg h]; exact lt_of_lt_of_le hy le_top
  · rw [sandbox_apply, if_neg hx] at hy
    have : ∀ᶠ x' in 𝓝 x, ℓbar ω < x' := eventually_gt_nhds (not_le.mp hx)
    filter_upwards [this] with x' hx'
    simp only [sandbox_apply, if_neg (not_le.mpr hx')]; exact hy

lemma sandbox_toReal (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) : (sandbox ℓbar s ω).toReal = 0 := by
  rw [sandbox_apply]; split_ifs <;> simp

lemma sandbox_progressive {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel F ℓbar) : IsStronglyProgressive F (sandbox ℓbar) := by
  classical
  intro i
  -- the real-valued `min (ℓ̄, i)` is `F i`-measurable
  have hpre : ∀ r : ℝ, MeasurableSet[F i]
      ((fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) := by
    intro r
    by_cases hr : (i : ℝ) ≤ r
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (min_le_right _ _) hr
      rw [this]; exact @MeasurableSet.univ _ (F i)
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
          {ω | ((ℓbar ω : L.Lvl) : ℝ) ≤ r} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, min_le_iff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h hr
        · exact Or.inl
      rw [this]
      exact measurableSet_stop_real_le hℓbar r i (le_of_lt (not_le.mp hr))
  have hmin : Measurable[F i] (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) := by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic hpre
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => ((p.1 : L.Lvl) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).comp (@measurable_fst _ _ _ (F i))
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)) :=
    hmin.comp (@measurable_snd _ _ Subtype.instMeasurableSpace (F i))
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (F i)]
      {p : Set.Iic i × Ω | ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)} :=
    @measurableSet_le _ _ _ _ _ (Subtype.instMeasurableSpace.prod (F i)) _ _ _ _ _ hfst hsnd
  have heq : (fun p : Set.Iic i × Ω => sandbox ℓbar p.1 p.2) = fun p =>
      if ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ) then (0 : EReal) else ⊤ := by
    ext p
    rw [sandbox_apply]
    have hp : ((p.1 : L.Lvl) : ℝ) ≤ (i : ℝ) := p.1.2
    congr 1
    simp only [lvl_le_iff, le_min_iff, hp, and_true]
  rw [heq]
  exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable


lemma sandbox_wellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    WellPosed S (sandbox ℓbar) := by
  intro F u hu
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largest M F.rc (τ := ℓbar) huW
  refine ⟨ρ, ⟨hρF.1, fun ℓ' h' => ?_⟩, fun ℓ' h' => ?_⟩
  · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2]
    split_ifs with hc
    · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨h', hc⟩)
    · exact bot_le
  · obtain ⟨hs, hopt⟩ := h'
    have h1 := hopt ρ hρF.1
    rw [agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2, agentObj_sandbox F huW hτm hs] at h1
    split_ifs at h1 with hc
    · exact hρlarg ℓ' ⟨⟨hs, hc⟩, fun ℓ'' h'' =>
        le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
    · exact absurd h1 ereal_coe_le_bot

theorem sandbox_inPhi_v2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    InPhi_v2 S (sandbox ℓbar) := by
  refine ⟨⟨sandbox_adapted hℓbar, sandbox_lsc ℓbar, ?_⟩, sandbox_progressive hℓbar,
    sandbox_wellPosed hℓbar⟩
  have : (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (sandbox ℓbar (ℓ.1 ω) ω).toReal)
      = fun _ => fun _ => (0 : ℝ) := by
    funext ℓ ω; exact sandbox_toReal _ _ _
  rw [this]
  haveI := M.isProb
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const 0)

lemma outcome_spec {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) :
    IsLStar S F u φ (lstar S F u φ) ∧ outcome S F u φ = payVal M F.F M.v (lstar S F u φ) := by
  have e : lstar S F u φ = h.choose := by unfold lstar; rw [dif_pos h]
  refine ⟨e ▸ h.choose_spec, ?_⟩
  unfold outcome; rw [if_pos h]

/-- `J(ℓ) = E[W(c, ℓ)]` when `ℓ` is `m`-measurable and the belief `E[θ | m]` is the constant `c`. -/
lemma J_eq_of_condExp_const (M : Model Ω) (F : Filtration L.Lvl m0) (i : L.Lvl) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[F i] ℓ) {w : StatePayoff} (hw : ContW L w) {c : ℝ}
    (hc : M.P[M.θ | F i] =ᵐ[M.P] fun _ => c) : J M w ℓ = ∫ ω, w.ind c (ℓ ω) ∂M.P := by
  haveI := M.isProb
  have hm : F i ≤ m0 := F.le i
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have ham : Measurable[F i] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hℓ hw.1
  have hbm : Measurable[F i] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hℓ hw.2
  have hdm : Measurable[F i] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * c) M.P :=
    (integrable_const c).bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * c ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := F i) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    refine integral_congr_ae ?_
    filter_upwards [h1, hc] with ω h h'
    have h'' : M.P[fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω | F i] ω =
        (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | F i] ω := h
    rw [h'', h']
  have e1 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω, w.ind c (ℓ ω) ∂M.P =
      ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * c) ∂M.P := by
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdθ, integral_add hb hdc, key]

lemma J_const (M : Model Ω) (w : StatePayoff) (l : L.Lvl) :
    J M w (fun _ => l) = w.ind M.prior l := by
  haveI := M.isProb
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  unfold J rv StatePayoff.ind Model.prior
  have e : (fun ω => M.θ ω * w.good ((fun _ => l) ω : L.Lvl) + (1 - M.θ ω) * w.bad ((fun _ => l) ω : L.Lvl))
      = fun ω => M.θ ω * (w.good l - w.bad l) + w.bad l := by ext ω; ring
  rw [e, integral_add (hθ.mul_const _) (integrable_const _), integral_mul_const]
  simp; ring

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Stopping immediately is optimal for the principal** (proof of Lemma 8, arXiv:2408.17398v2,
pp. 63–64): under the sandbox, continuing from the agent's largest optimal stopping level `ℓ*` to
any later stopping level `τ ≤ ℓ̄` never raises the principal's expected payoff. -/
theorem sandbox_stop_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) {τ : Ω → L.Lvl} (hτF : IsStopLevel F.F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    J M M.v τ ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hτm' : Measurable τ := measurable_stop hτF
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    filter_upwards [hlo, hhi] with ω h1 h2 using le_trans h1 h2
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (τ ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hlo.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ τ ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v τ ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then τ ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | τ ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω := hhi.mono fun ω h => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h
    · simp only [hℓ'_def, if_neg hω]; exact le_trans (hmle ω) h
  -- the multiplier `c = g'₊(v(1, m))`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm').sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos hℓ'le]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : τ ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = τ ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v τ - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm') (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith



/-- The learning process in which the agent learns exactly what the principal learns (`F = G`). -/
def noInfo (S : Setting M L) : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩

/-- Under the sandbox the principal is guaranteed the direct-experimentation payoff. -/
lemma payVal_le_worstD_sandbox {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    ((payVal M S.G M.v ℓbar : ℝ) : EReal) ≤ worstD S (sandbox ℓbar) := by
  have hvW := contW_of_principal L M.hv
  refine le_iInf fun F => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨hL, he⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  rw [he, payVal_eq M hℓbar hvW, payVal_eq M hL.1.1 hvW]
  exact sandbox_lower_bound hℓbar F hu hL

/-- A dually-robust mechanism guarantees the direct-experimentation payoff against every
learning process and preference. -/
lemma payVal_le_outcome_of_solvesD {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) : payVal M S.G M.v ℓbar ≤ outcome S F u φ := by
  have h1 := payVal_le_worstD_sandbox (M := M) hℓbar.1.1
  have h2 := hφ.2 _ (sandbox_inPhi_v2 hℓbar.1.1)
  have h3 : worstD S φ ≤ ((outcome S F u φ : ℝ) : EReal) := (iInf_le _ F).trans (iInf₂_le u hu)
  exact EReal.coe_le_coe_iff.mp (h1.trans (h2.trans h3))

/-- Two largest solutions of (O) agree almost surely. -/
lemma lstar_ae_eq {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    {ℓ ℓ' : Ω → L.Lvl} (h : IsLStar S F u φ ℓ) (h' : IsLStar S F u φ ℓ') : ℓ =ᵐ[M.P] ℓ' := by
  filter_upwards [h.2 ℓ' h'.1, h'.2 ℓ h.1] with ω h1 h2 using le_antisymm h2 h1

end Aux

open Aux in
/-- **With no extra information the agent stops at `ℓ̄`** (proof of Lemma 5, Step 2,
arXiv:2408.17398v2, pp. 59–60): under every dually-robust mechanism `φ`, an agent who learns
exactly what the principal learns (`F = G`) stops, at her largest optimal stopping level, at the
principal's direct-experimentation level `ℓ̄`, whatever her preference `U ∈ 𝓤`. -/
theorem dualRobust_noInfo_lstar {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (ℓ : Ω → L.Lvl) (hℓ : IsLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ ℓ) :
    ℓ =ᵐ[M.P] ℓbar := by
  have h1 := payVal_le_outcome_of_solvesD hℓbar hφ ⟨S.G, S.G_rc, fun _ => le_rfl⟩ hu
  obtain ⟨hL, he⟩ := outcome_spec ⟨ℓ, hℓ⟩
  rw [he] at h1
  have hopt : IsPrincipalOpt S (lstar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ) :=
    ⟨hL.1.1, fun ℓ' hℓ' => (hℓbar.1.2 ℓ' hℓ').trans h1⟩
  exact (lstar_ae_eq hℓ hL).trans (huniq _ _ hopt hℓbar.1)

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

instance : TopologicalSpace.PseudoMetrizableSpace EReal :=
  haveI := TopologicalSpace.metrizableSpace_of_t3_secondCountable EReal
  inferInstance

/-- A `G`-progressive mechanism evaluated at a measurable level is measurable. -/
lemma phi_stop_measurable {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) (F : Learning S) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F.F ℓ) : Measurable (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[m0, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ (measurable_id'' (S.G.le topL))
    exact (measurable_stop hℓ).subtype_mk
  exact h.comp hg

lemma eExp_eq_bot_of_ae (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ᵐ ω ∂P, ω ∈ B → X ω = ⊥) : eExp P X = ⊥ := by
  classical
  have h : X =ᵐ[P] fun ω => if ω ∈ B then ⊥ else X ω := by
    filter_upwards [hX] with ω hω
    by_cases hb : ω ∈ B
    · rw [if_pos hb]; exact hω hb
    · rw [if_neg hb]
  rw [eExp_congr_ae P h]
  exact eExp_eq_bot P hB hpos fun ω hω => by simp [hω]

lemma eExp_eq_coe_of_ae (P : Measure Ω) {X : Ω → EReal} {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) : eExp P X = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [eExp_congr_ae P h]; exact eExp_coe P hf

lemma lintegral_neg_ne_top_of_eExp_ne_bot (P : Measure Ω) {X : Ω → EReal} (h : eExp P X ≠ ⊥) :
    ∫⁻ ω, (-X ω).toENNReal ∂P ≠ ⊤ := by
  intro htop; apply h; unfold eExp; rw [if_pos htop]

/-- **Weak dominance in Lemma 8** (arXiv:2408.17398v2, Appendix A.5, Lemma 8, pp. 63–64): a
mechanism that imposes the hard limit `ℓ̄` (`φ_l = +∞` above `ℓ̄`), whose transfers decrease up to
`ℓ̄` path by path, and whose transfer at `ℓ̄` is finite, never does better for the principal than
the sandbox `φ* = φ*(ℓ̄)`, whatever the agent's learning process and preference. -/
theorem lemma8_weak {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    outcome S F u φ ≤ outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  have huW := contW_of_prefs L M.hv hu
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hℓbar
  have hbarF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  obtain ⟨hLφ, heφ⟩ := outcome_spec (hφ.2.2 F u hu)
  obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ_def
  set ℓs := lstar S F u (sandbox ℓbar) with hℓs_def
  have hφF := hLφ.1.1
  have hsF := hLs.1.1
  rw [heφ, hes, payVal_eq M hφF hvW, payVal_eq M hsF hvW]
  have hmeasφ : ∀ ℓ, IsStopLevel F.F ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable hφ.2.1 F hℓ
  set U : (Ω → L.Lvl) → Ω → ℝ := fun ℓ ω => u.ind (belief M F.F ℓ ω) (ℓ ω) with hU
  have hUint : ∀ ℓ, IsStopLevel F.F ℓ → Integrable (U ℓ) M.P :=
    fun ℓ hℓ => integrable_ind_belief M hℓ huW
  have hUJ : ∀ ℓ, IsStopLevel F.F ℓ → ∫ ω, U ℓ ω ∂M.P = J M u ℓ :=
    fun ℓ hℓ => payVal_eq M hℓ huW
  have hobj : ∀ ℓ, agentObj S F u φ ℓ = eExp M.P (fun ω => ((U ℓ ω : ℝ) : EReal) - φ (ℓ ω) ω) :=
    fun ℓ => rfl
  -- the transfer at `ℓ̄` is integrable
  have hbarInt : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hℓbar⟩)
  -- the objective at `ℓ̄` is finite
  have hobjbar : agentObj S F u φ ℓbar =
      ((∫ ω, (U ℓbar ω - (φ (ℓbar ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hbarF).sub hbarInt) ?_
    filter_upwards [hfin] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
  have hbarne : agentObj S F u φ ℓbar ≠ ⊥ := by rw [hobjbar]; exact EReal.coe_ne_bot _
  have hφne : agentObj S F u φ ℓφ ≠ ⊥ := fun h =>
    hbarne (le_bot_iff.mp (h ▸ hLφ.1.2 ℓbar hbarF))
  -- Step A: the agent never exceeds `ℓ̄` under `φ`
  have hA : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := by
    by_contra hcon
    have hB : MeasurableSet {ω | ℓbar ω < ℓφ ω} := measurableSet_lt hτm (measurable_stop hφF)
    have hpos : M.P {ω | ℓbar ω < ℓφ ω} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [not_le] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos ?_
    filter_upwards [hlim] with ω hω hb
    rw [hω _ hb]; exact EReal.sub_top _
  -- the sandbox agent never exceeds `ℓ̄`
  have hS : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hLs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  -- the transfer at `ℓ*` is a.s. finite
  have hφtop : ∀ᵐ ω ∂M.P, φ (ℓφ ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓφ ω) ω = ⊤} :=
      hmeasφ ℓφ hφF (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓφ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [ne_eq, not_not] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
    rw [Set.mem_ofPred_eq] at hω
    rw [hω]; exact EReal.sub_top _
  -- pointwise facts
  have hgood : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓφ ω) ω ∧ φ (ℓφ ω) ω ≠ ⊤ ∧ φ (ℓφ ω) ω ≠ ⊥ := by
    filter_upwards [hdec, hfin, hA, hφtop] with ω hd hf ha ht
    have h1 := hd (ℓφ ω) (ℓbar ω) ha le_rfl
    exact ⟨h1, ht, fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1))⟩
  -- integrability of the transfer at `ℓ*`
  have hφInt : Integrable (fun ω => (φ (ℓφ ω) ω).toReal) M.P := by
    have hm : Measurable (fun ω => (φ (ℓφ ω) ω).toReal) :=
      measurable_ereal_toReal.comp (hmeasφ ℓφ hφF)
    have hlin := lintegral_neg_ne_top_of_eExp_ne_bot M.P (by rw [← hobj]; exact hφne)
    have hpm : AEMeasurable (fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal) M.P :=
      measurable_ereal_toENNReal.comp_aemeasurable ((((hUint _ hφF).1.aemeasurable.coe_real_ereal).sub
        (hmeasφ ℓφ hφF).aemeasurable).neg)
    have hpos := integrable_toReal_of_lintegral_ne_top hpm hlin
    refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun ω => (φ (ℓbar ω) ω).toReal)
      (g₂ := fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal.toReal + U ℓφ ω)
      ?_ ?_ hbarInt (hpos.add (hUint _ hφF))
    · filter_upwards [hgood, hfin] with ω hg hf
      exact EReal.toReal_le_toReal hg.1 hf.2 hg.2.1
    · filter_upwards [hgood] with ω hg
      have e : (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)) =
          (((φ (ℓφ ω) ω).toReal - U ℓφ ω : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hg.2.1 hg.2.2, ← EReal.coe_sub, ← EReal.coe_neg]
        congr 1; simp
      rw [e, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      have := le_max_left ((φ (ℓφ ω) ω).toReal - U ℓφ ω) 0
      linarith
  have hobjφ : agentObj S F u φ ℓφ =
      ((∫ ω, (U ℓφ ω - (φ (ℓφ ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hφF).sub hφInt) ?_
    filter_upwards [hgood] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.2.1 hω.2.2]
  -- Step B: `ℓ* (φ) ≥ ℓ* (φ*)` via `ℓ₁ = ℓ* (φ) ∨ ℓ* (φ*)`
  set ℓ1 : Ω → L.Lvl := fun ω => max (ℓφ ω) (ℓs ω) with hℓ1
  set ℓ0 : Ω → L.Lvl := fun ω => min (ℓφ ω) (ℓs ω) with hℓ0
  have h1F : IsStopLevel F.F ℓ1 := isStopLevel_max hφF hsF
  have h0F : IsStopLevel F.F ℓ0 := isStopLevel_min hφF hsF
  have hgood1 : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ1 ω) ω ∧ φ (ℓ1 ω) ω ≤ φ (ℓφ ω) ω := by
    filter_upwards [hdec, hA, hS] with ω hd ha hs
    have hle : ℓ1 ω ≤ ℓbar ω := max_le ha hs
    exact ⟨hd _ _ hle le_rfl, hd _ _ (le_max_left _ _) hle⟩
  have h1Int : Integrable (fun ω => (φ (ℓ1 ω) ω).toReal) M.P := by
    refine integrable_of_le_of_le
      (measurable_ereal_toReal.comp (hmeasφ ℓ1 h1F)).aestronglyMeasurable ?_ ?_ hbarInt hφInt
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.1 hf.2 (ne_top_of_le_ne_top hg.2.1 h1.2)
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
  have hobj1 : agentObj S F u φ ℓ1 =
      ((∫ ω, (U ℓ1 ω - (φ (ℓ1 ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ h1F).sub h1Int) ?_
    filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
    rw [EReal.coe_sub, EReal.coe_toReal (ne_top_of_le_ne_top hg.2.1 h1.2)
      (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1)))]
  -- `J u ℓ₁ ≥ J u ℓ*(φ)` from the sandbox optimality of `ℓ*(φ*)`
  have hJ0 : J M u ℓ0 ≤ J M u ℓs := by
    have h := hLs.1.2 ℓ0 h0F
    have hf0 : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω := hS.mono fun ω h => le_trans (min_le_right _ _) h
    rw [agentObj_sandbox F huW hτm h0F, if_pos hf0, agentObj_sandbox F huW hτm hsF, if_pos hS] at h
    exact EReal.coe_le_coe_iff.mp h
  have hJ1 : J M u ℓφ ≤ J M u ℓ1 := by
    have := J_max_min M huW (measurable_stop hφF) (measurable_stop hsF)
    linarith
  have hopt1 : IsOpt S F u φ ℓ1 := by
    refine ⟨h1F, fun ℓ' hℓ' => le_trans (hLφ.1.2 ℓ' hℓ') ?_⟩
    rw [hobjφ, hobj1, EReal.coe_le_coe_iff,
      integral_sub (hUint _ hφF) hφInt, integral_sub (hUint _ h1F) h1Int, hUJ _ hφF, hUJ _ h1F]
    have : ∫ ω, (φ (ℓ1 ω) ω).toReal ∂M.P ≤ ∫ ω, (φ (ℓφ ω) ω).toReal ∂M.P := by
      refine integral_mono_ae h1Int hφInt ?_
      filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
    linarith
  have hB : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓφ ω := by
    filter_upwards [hLφ.2 ℓ1 hopt1] with ω hω
    exact le_trans (le_max_right _ _) hω
  exact sandbox_stop_bound hℓbar F hu hLs hφF hB hA

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma v_sign {v : StatePayoff} (hv : IsPrincipalPayoff v) (l : L.Lvl) :
    0 ≤ v.good l ∧ v.bad l ≤ 0 := by
  have hl0 : (0 : ℝ) ≤ l := L.nonneg l.2
  have h1 : v.good 0 ≤ v.good l := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hl0 hl0
  have h2 : v.bad l ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hl0 hl0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  exact ⟨h1, h2⟩

/-- The kinked preference `g(y) = max(y, α y)`, `α ≥ 1`. -/
noncomputable def kink (α : ℝ) : ℝ → ℝ := fun y => max y (α * y)

lemma kink_mem {v : StatePayoff} {α : ℝ} (hα : 1 ≤ α) : v.comp (kink α) ∈ AgentPrefs v := by
  refine ⟨kink α, ?_, ?_, rfl⟩
  · intro y z hyz
    simp only [kink]
    have : α * y < α * z := by nlinarith
    exact max_lt (lt_of_lt_of_le hyz (le_max_left _ _)) (lt_of_lt_of_le this (le_max_right _ _))
  · have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => α * y) := by
      have := (convexOn_id (𝕜 := ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))).smul (by linarith : (0:ℝ) ≤ α)
      simpa [smul_eq_mul] using this
    have := h1.sup h2
    exact this

lemma rv_kink {v : StatePayoff} (hv : IsPrincipalPayoff v) {α : ℝ} (hα : 1 ≤ α) (M : Model Ω)
    (hMv : M.v = v) (ℓ : Ω → L.Lvl) (ω : Ω) :
    rv M (v.comp (kink α)) ℓ ω = α * (M.θ ω * v.good (ℓ ω)) + (1 - M.θ ω) * v.bad (ℓ ω) := by
  obtain ⟨h1, h0⟩ := v_sign hv (ℓ ω)
  simp only [rv, StatePayoff.ind, StatePayoff.comp, Function.comp, kink]
  rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
  ring

open Classical in
lemma isStopLevel_piece {F : Filtration L.Lvl m0} {ℓ s : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (hs : IsStopLevel F s) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A)
    (hAs : ∀ ω ∈ A, ℓ ω ≤ s ω) :
    IsStopLevel F (fun ω => if ω ∈ A then s ω else ℓ ω) := by
  classical
  rw [isStopLevel_iff]
  intro i
  have hAi := measurableSet_stopSigma_inter hℓ hA i
  have e : {ω | (if ω ∈ A then s ω else ℓ ω) ≤ i} =
      ((A ∩ {ω | ℓ ω ≤ i}) ∩ {ω | s ω ≤ i}) ∪ ({ω | ℓ ω ≤ i} \ (A ∩ {ω | ℓ ω ≤ i})) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp only [hω, if_true, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
        true_and, not_and]
      constructor
      · intro h; exact Or.inl ⟨le_trans (hAs ω hω) h, h⟩
      · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
        · exact h
        · exact absurd h1 h2
    · simp [hω]
  rw [e]
  exact (hAi.inter (measurableSet_stop_le hs i)).union ((measurableSet_stop_le hℓ i).diff hAi)

/-- Under `0 < µ₀₋`, a principal-observable event of positive probability has positive
probability of the good state. -/
lemma pos_good {S : Setting M L} (hprior : 0 < M.prior) {A : Set Ω}
    (hA : MeasurableSet[Filtration.top' S.G] A) (hpos : M.P A ≠ 0) :
    M.P (A ∩ {ω | M.θ ω = 1}) ≠ 0 := by
  haveI := M.isProb
  have hAm : MeasurableSet A := Filtration.top'_le S.G A hA
  have h1m : MeasurableSet {ω | M.θ ω = 1} := M.θ_meas (measurableSet_singleton 1)
  have h0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hsplit : A ⊆ (A ∩ {ω | M.θ ω = 1}) ∪ (A ∩ {ω | M.θ ω = 0}) := by
    intro ω hω
    rcases M.θ_binary ω with h | h
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl ⟨hω, h⟩
  intro h1
  apply hpos
  refine le_antisymm (le_trans (measure_mono hsplit) (le_trans (measure_union_le _ _) ?_)) bot_le
  rw [h1, zero_add]
  -- the bad-state part is null
  by_cases hp1 : M.prior < 1
  · obtain ⟨h01, _⟩ := S.absCont hprior hp1
    have hz1 : (M.stateLaw 1).trim (Filtration.top'_le S.G) A = 0 := by
      rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 1))]
      have : M.θ ⁻¹' {1} ∩ A = A ∩ {ω | M.θ ω = 1} := by
        ext ω; simp [and_comm]
      rw [this, h1, mul_zero]
    have hz0 := h01 hz1
    rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 0))]
      at hz0
    have hne : (M.P (M.θ ⁻¹' {0}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    have : M.θ ⁻¹' {0} ∩ A = A ∩ {ω | M.θ ω = 0} := by
      ext ω; simp [and_comm]
    rw [this] at hz0
    exact le_of_eq ((mul_eq_zero.1 hz0).resolve_left hne)
  · -- `µ₀₋ = 1`: the bad state is null
    have hp : M.prior = 1 := le_antisymm
      (by
        unfold Model.prior
        calc ∫ ω, M.θ ω ∂M.P ≤ ∫ _ω, (1:ℝ) ∂M.P :=
              integral_mono_of_nonneg (ae_of_all _ fun ω => θ_nonneg M ω) (integrable_const _)
                (ae_of_all _ fun ω => θ_le_one M ω)
          _ = 1 := by simp)
      (not_lt.1 hp1)
    have hint : Integrable M.θ M.P :=
      Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
    have h0 : ∫ ω, (1 - M.θ ω) ∂M.P = 0 := by
      rw [integral_sub (integrable_const _) hint]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      unfold Model.prior at hp; rw [hp]; ring
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun ω => 1 - M.θ ω) (fun ω => by
      have := θ_le_one M ω; simp only [Pi.zero_apply]; linarith)
      ((integrable_const _).sub hint)).1 h0
    have : M.P {ω | M.θ ω = 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω h
      change 1 - M.θ ω = 0 at hω
      change M.θ ω = 0 at h
      rw [h] at hω; norm_num at hω
    exact le_trans (measure_mono Set.inter_subset_right) this.le

/-- **Lemma 4 (necessity of the limit), with `F = G`** (arXiv:2408.17398v2, Appendix A.4,
Lemma 4, pp. 55–57). -/
theorem lemma4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
    (hpos : M.P A ≠ 0) : ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤ := by
  classical
  haveI := M.isProb
  by_contra hfin
  set Gl : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩ with hGl
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hAm : MeasurableSet A := stopSigma_le S.G ℓbar A hA
  have hAtop : MeasurableSet[Filtration.top' S.G] A :=
    (measurableSet_stopSigma_iff_aux hbarG hA).1
  have hθA := pos_good (S := S) hprior hAtop hpos
  have hvW := contW_of_principal L M.hv
  have hsm := measurable_stop hs
  have hbm := measurable_stop hbarG
  -- measurability of `φ` at `G`-stopping levels
  have hmeasφ : ∀ ℓ, IsStopLevel S.G ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable (F := Gl) hφ.1.2.1 hℓ
  have hD : ∀ ℓ, IsStopLevel S.G ℓ → Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    fun ℓ hℓ => memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓ, hℓ⟩)
  -- `φ_s` is finite a.s. on `A`
  have hsA : ∀ᵐ ω ∂M.P, ω ∈ A → φ (s ω) ω ≠ ⊤ := by
    have h := ae_lt_top' (μ := M.P.restrict A)
      (measurable_ereal_toENNReal.comp (hmeasφ s hs)).aemeasurable hfin
    rw [ae_restrict_iff' hAm] at h
    filter_upwards [h] with ω hω hωA
    have := hω hωA
    simp only [Function.comp] at this
    intro htop; rw [htop] at this; simp at this
  -- the constants of the construction
  set f1 : Ω → ℝ := fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (ℓbar ω)) with hf1
  set f0 : Ω → ℝ := fun ω => (1 - M.θ ω) * (M.v.bad (s ω) - M.v.bad (ℓbar ω)) with hf0
  obtain ⟨Ca, hCa⟩ := exists_bound _ hvW.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
  have hga := measurable_comp_lvl hsm hvW.1
  have hgb := measurable_comp_lvl hbm hvW.1
  have hba := measurable_comp_lvl hsm hvW.2
  have hbb := measurable_comp_lvl hbm hvW.2
  have hf1i : Integrable f1 M.P := by
    refine Integrable.of_bound (M.θ_meas.mul (hga.sub hgb)).aestronglyMeasurable (Ca + Ca)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf1]
    simp only
    rw [abs_mul]
    have := θ_abs_le M ω
    have h2 : |M.v.good (s ω) - M.v.good (ℓbar ω)| ≤ Ca + Ca :=
      (abs_sub _ _).trans (add_le_add (hCa _) (hCa _))
    nlinarith [abs_nonneg (M.θ ω), abs_nonneg (M.v.good (s ω) - M.v.good (ℓbar ω))]
  have hf0i : Integrable f0 M.P := by
    refine Integrable.of_bound ((measurable_const.sub M.θ_meas).mul (hba.sub hbb)).aestronglyMeasurable
      (Cb + Cb) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf0]
    simp only
    rw [abs_mul]
    have h1 : |1 - M.θ ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [θ_nonneg M ω, θ_le_one M ω]
    have h2 : |M.v.bad (s ω) - M.v.bad (ℓbar ω)| ≤ Cb + Cb :=
      (abs_sub _ _).trans (add_le_add (hCb _) (hCb _))
    nlinarith [abs_nonneg (1 - M.θ ω), abs_nonneg (M.v.bad (s ω) - M.v.bad (ℓbar ω))]
  set c1 : ℝ := ∫ ω in A, f1 ω ∂M.P with hc1
  set c0 : ℝ := ∫ ω in A, f0 ω ∂M.P with hc0
  set K : ℝ := ∫ ω in A, ((φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) ∂M.P with hK
  have hc1pos : 0 < c1 := by
    rw [hc1, setIntegral_pos_iff_support_of_nonneg_ae _ hf1i.integrableOn]
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hθA) (measure_mono ?_)
      rintro ω ⟨hωA, hω1⟩
      refine ⟨?_, hωA⟩
      simp only [Function.mem_support, hf1, Set.mem_ofPred_eq] at hω1 ⊢
      rw [hω1, one_mul]
      have hlt := hAs ω hωA
      have := M.hv.good_strictMono (L.nonneg (ℓbar ω).2) (L.nonneg (s ω).2) hlt
      linarith
    · rw [EventuallyLE, ae_restrict_iff' hAm]
      refine ae_of_all _ fun ω hωA => ?_
      simp only [Pi.zero_apply, hf1]
      exact mul_nonneg (θ_nonneg M ω) (by
        have := (v_facts M.hv (hAs ω hωA).le).1; linarith)
  set α : ℝ := max 1 ((K - c0) / c1) with hα
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαc : K - c0 ≤ α * c1 := by
    have : (K - c0) / c1 ≤ α := le_max_right _ _
    rwa [div_le_iff₀ hc1pos] at this
  set u : StatePayoff := M.v.comp (kink α) with hu_def
  have hu : u ∈ AgentPrefs M.v := kink_mem hα1
  have huW := contW_of_prefs L M.hv hu
  -- the agent's largest optimal level is `ℓ̄`
  obtain ⟨ℓs, hLs⟩ := hφ.1.2.2 Gl u hu
  have hae : ℓs =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓs hLs
  have hsG : IsStopLevel S.G ℓs := hLs.1.1
  -- the deviation
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then s ω else ℓbar ω with hℓ'
  have hℓ'G : IsStopLevel S.G ℓ' := isStopLevel_piece hbarG hs hA fun ω hω => (hAs ω hω).le
  -- `ℓ'` is optimal as well
  have hge : agentObj S Gl u φ ℓs ≤ agentObj S Gl u φ ℓ' := by
    by_cases hbot : agentObj S Gl u φ ℓs = ⊥
    · rw [hbot]; exact bot_le
    have htop : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ := by
      by_contra hcon
      have hB : MeasurableSet {ω | φ (ℓs ω) ω = ⊤} := hmeasφ ℓs hsG (measurableSet_singleton ⊤)
      have hpos' : M.P {ω | φ (ℓs ω) ω = ⊤} ≠ 0 := by
        rw [ae_iff] at hcon
        simpa only [ne_eq, not_not] using hcon
      apply hbot
      refine eExp_eq_bot_of_ae M.P hB hpos' (ae_of_all _ fun ω hω => ?_)
      rw [Set.mem_ofPred_eq] at hω
      rw [hω]; exact EReal.sub_top _
    have hfin_s : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ ∧ φ (ℓs ω) ω ≠ ⊥ := by
      filter_upwards [htop, hninf ℓs hsG] with ω h1 h2 using ⟨h1, h2⟩
    have hfin_bar : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
      filter_upwards [hfin_s, hae] with ω h he using he ▸ h
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin_bar, hsA, hninf s hs] with ω hb ha hn
      by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]; exact ⟨ha hω, hn⟩
      · simp only [hℓ', hω, if_false]; exact hb
    have hUs := integrable_ind_belief M hsG huW
    have hU' := integrable_ind_belief M hℓ'G huW
    have e1 : agentObj S Gl u φ ℓs =
        ((J M u ℓs - ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hUs.sub (hD ℓs hsG))
        (X := fun ω => ((u.ind (belief M S.G ℓs ω) (ℓs ω) : ℝ) : EReal) - φ (ℓs ω) ω)
        (by filter_upwards [hfin_s] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hUs (hD ℓs hsG)]
      congr 2
      exact payVal_eq M hsG huW
    have e2 : agentObj S Gl u φ ℓ' =
        ((J M u ℓ' - ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hU'.sub (hD ℓ' hℓ'G))
        (X := fun ω => ((u.ind (belief M S.G ℓ' ω) (ℓ' ω) : ℝ) : EReal) - φ (ℓ' ω) ω)
        (by filter_upwards [hfin'] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hU' (hD ℓ' hℓ'G)]
      congr 2
      exact payVal_eq M hℓ'G huW
    rw [e1, e2, EReal.coe_le_coe_iff]
    -- reduce to `ℓ̄`
    have hJs : J M u ℓs = J M u ℓbar := by
      unfold J
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [rv, h]
    have hφs : ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P = ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [h]
    rw [hJs, hφs]
    -- the payoff difference
    have hJ : J M u ℓ' - J M u ℓbar = α * c1 + c0 := by
      unfold J
      rw [← integral_sub (integrable_rv M huW (measurable_stop hℓ'G)) (integrable_rv M huW hbm)]
      have : (fun ω => rv M u ℓ' ω - rv M u ℓbar ω) = A.indicator (fun ω => α * f1 ω + f0 ω) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, hu_def, rv_kink M.hv hα1 M rfl, rv_kink M.hv hα1 M rfl]
          simp only [hℓ', hω, if_true, hf1, hf0]; ring
        · rw [Set.indicator_of_notMem hω]
          simp only [rv, hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm, integral_add ((hf1i.const_mul α).integrableOn) hf0i.integrableOn,
        integral_const_mul]
    have hΦ : ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P - ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P = K := by
      rw [← integral_sub (hD ℓ' hℓ'G) (hD ℓbar hbarG)]
      have : (fun ω => (φ (ℓ' ω) ω).toReal - (φ (ℓbar ω) ω).toReal) =
          A.indicator (fun ω => (φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; simp only [hℓ', hω, if_true]
        · rw [Set.indicator_of_notMem hω]; simp only [hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm]
    linarith
  have hopt : IsOpt S Gl u φ ℓ' := ⟨hℓ'G, fun ℓ'' h => (hLs.1.2 ℓ'' h).trans hge⟩
  have hle := hLs.2 ℓ' hopt
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hae] with ω h1 h2 hωA
  simp only [hℓ', hωA, if_true] at h1
  rw [h2] at h1
  exact absurd (hAs ω hωA) (not_lt.2 h1)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- The full-information filtration `F_l = 𝓕` for every level. -/
def fullFilt : Filtration L.Lvl m0 := ⟨fun _ => m0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The full-information learning process. -/
def fullL (S : Setting M L) : Learning S where
  F := fullFilt
  rc := fun _ => (iInf₂_le (1 : ℝ) one_pos).trans (iSup₂_le fun _ _ => le_rfl)
  finer := fun l => S.G.le l

lemma stop_full {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    IsStopLevel (fullFilt (L := L) (m0 := m0)) ℓ := by
  refine isStopLevel_iff.2 fun i => ?_
  have : {ω | ℓ ω ≤ i} = (fun ω => ((ℓ ω : L.Lvl) : ℝ)) ⁻¹' Iic (i : ℝ) := rfl
  rw [this]
  exact (measurable_subtype_coe.comp hℓ) measurableSet_Iic

lemma measurable_stop_G {S : Setting M L} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  by_cases hr : r ≤ L.top
  · exact measurableSet_stop_real_le hℓ r ⟨L.top, top_mem L⟩ hr
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = Set.univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact (le_top' _).trans (le_of_not_ge hr)
    rw [this]; exact @MeasurableSet.univ _ (S.G ⟨L.top, top_mem L⟩)

lemma phi_stop_meas_G {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[S.G topL, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ (@measurable_id Ω (S.G topL))
    exact (measurable_stop_G hℓ).subtype_mk
  exact h.comp hg

/-- Under `0 < µ₀₋ < 1`, a principal-observable event of positive probability has positive
probability of the bad state. -/
lemma pos_bad {S : Setting M L} (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {A : Set Ω}
    (hA : MeasurableSet[Filtration.top' S.G] A) (hpos : M.P A ≠ 0) :
    M.P (A ∩ {ω | M.θ ω = 0}) ≠ 0 := by
  haveI := M.isProb
  have hsplit : A ⊆ (A ∩ {ω | M.θ ω = 1}) ∪ (A ∩ {ω | M.θ ω = 0}) := by
    intro ω hω
    rcases M.θ_binary ω with h | h
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl ⟨hω, h⟩
  intro h0
  apply hpos
  obtain ⟨_, h10⟩ := S.absCont hp0 hp1
  have hz0 : (M.stateLaw 0).trim (Filtration.top'_le S.G) A = 0 := by
    rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 0))]
    have : M.θ ⁻¹' {0} ∩ A = A ∩ {ω | M.θ ω = 0} := by ext ω; simp [and_comm]
    rw [this, h0, mul_zero]
  have hz1 := h10 hz0
  rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 1))]
    at hz1
  have hne : (M.P (M.θ ⁻¹' {1}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have : M.θ ⁻¹' {1} ∩ A = A ∩ {ω | M.θ ω = 1} := by ext ω; simp [and_comm]
  rw [this] at hz1
  have h1 := (mul_eq_zero.1 hz1).resolve_left hne
  refine le_antisymm (le_trans (measure_mono hsplit) (le_trans (measure_union_le _ _) ?_)) bot_le
  rw [h1, h0, add_zero]

lemma good_le {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a ≤ b) :
    v.good a ≤ v.good b := hv.good_strictMono.monotoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma bad_le {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a ≤ b) :
    v.bad b ≤ v.bad a := hv.bad_strictAnti.antitoneOn (L.nonneg a.2) (L.nonneg b.2) h

lemma bad_lt {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a < b) :
    v.bad b < v.bad a := hv.bad_strictAnti (L.nonneg a.2) (L.nonneg b.2) h

lemma good_lt {v : StatePayoff} (hv : IsPrincipalPayoff v) {a b : L.Lvl} (h : a < b) :
    v.good a < v.good b := hv.good_strictMono (L.nonneg a.2) (L.nonneg b.2) h

lemma rv_one (w : StatePayoff) {ℓ : Ω → L.Lvl} {ω : Ω} (h : M.θ ω = 1) :
    rv M w ℓ ω = w.good (ℓ ω) := by
  simp [rv, StatePayoff.ind, h]

lemma rv_zero (w : StatePayoff) {ℓ : Ω → L.Lvl} {ω : Ω} (h : M.θ ω = 0) :
    rv M w ℓ ω = w.bad (ℓ ω) := by
  simp [rv, StatePayoff.ind, h]

theorem lemma8_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v, outcome S F u φ < outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτm := measurable_stop hℓbar
  have hvW := contW_of_principal L M.hv
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hθ1m : MeasurableSet {ω | M.θ ω = 1} := M.θ_meas (measurableSet_singleton 1)
  have hbarG : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_meas_G hφ.2.1 hℓbar
  have hbotG : Measurable[S.G topL] (fun ω => φ L.bot ω) :=
    (hφ.1.1 L.bot).mono (S.G.mono (bot_le' _)) le_rfl
  have hbarm : Measurable (fun ω => φ (ℓbar ω) ω) := hbarG.mono (S.G.le topL) le_rfl
  have hbotm : Measurable (fun ω => φ L.bot ω) := hbotG.mono (S.G.le topL) le_rfl
  -- Step 1: `φ_ℓ̄ < φ_0` with positive probability
  set E : Set Ω := {ω | φ (ℓbar ω) ω < φ L.bot ω} with hEdef
  have hEpos : M.P E ≠ 0 := by
    intro h0
    apply hneq
    have hae : ∀ᵐ ω ∂M.P, φ L.bot ω ≤ φ (ℓbar ω) ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0] with ω hω
      exact not_lt.1 hω
    refine ⟨fun ω => (φ L.bot ω).toReal, measurable_ereal_toReal.comp (hφ.1.1 L.bot), fun s hs => ?_⟩
    filter_upwards [hlim, hdec, hfin, hae] with ω hl hd hf ha
    rw [sandbox_apply]
    split_ifs with h
    · have h1 := hd L.bot (s ω) (bot_le' _) h
      have h2 := hd (s ω) (ℓbar ω) h le_rfl
      have e1 : φ (s ω) ω = φ L.bot ω := le_antisymm h1 (ha.trans h2)
      have e2 : φ L.bot ω = φ (ℓbar ω) ω := le_antisymm ha (h2.trans h1)
      rw [zero_add, e1, EReal.coe_toReal (e2 ▸ hf.1) (e2 ▸ hf.2)]
    · rw [hl _ (lt_of_not_ge h)]; exact (EReal.top_add_coe _).symm
  -- Step 2: positive probability in the bad state
  have hEmG : MeasurableSet[S.G topL] E :=
    (hbarG.prodMk hbotG) (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hEtop : MeasurableSet[Filtration.top' S.G] E := by
    unfold Filtration.top'; exact le_iSup (fun l => S.G l) topL E hEmG
  have hE0 := pos_bad hp0 hp1 hEtop hEpos
  -- Step 3: a margin `δ = 1/(n+1)`
  set En : ℕ → Set Ω := fun n =>
    {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((n : ℝ) + 1) : ℝ)) : EReal) < φ L.bot ω} with hEn
  obtain ⟨n, hn⟩ : ∃ n, M.P (En n ∩ {ω | M.θ ω = 0}) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hE0
    have hsub' : ∀ᵐ ω ∂M.P, ω ∈ E ∩ {ω | M.θ ω = 0} → ω ∈ ⋃ n, En n ∩ {ω | M.θ ω = 0} := by
      filter_upwards [hfin] with ω hf hω
      obtain ⟨h1, h2⟩ := hω
      rw [mem_iUnion]
      simp only [mem_inter_iff, hEn, mem_setOf_eq]
      set x := (φ (ℓbar ω) ω).toReal
      have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
      simp only [hEdef, mem_setOf_eq, hx] at h1
      by_cases ht : φ L.bot ω = ⊤
      · exact ⟨0, by rw [ht]; exact EReal.coe_lt_top _, h2⟩
      · have hb : φ L.bot ω ≠ ⊥ := ne_bot_of_gt h1
        set y := (φ L.bot ω).toReal
        have hy : φ L.bot ω = (y : EReal) := (EReal.coe_toReal ht hb).symm
        rw [hy, EReal.coe_lt_coe_iff] at h1
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        exact ⟨m, by rw [hy, EReal.coe_lt_coe_iff]; linarith, h2⟩
    have hsub : (E ∩ {ω | M.θ ω = 0} : Set Ω) ≤ᵐ[M.P] ⋃ n, En n ∩ {ω | M.θ ω = 0} := hsub'
    exact le_antisymm ((measure_mono_ae hsub).trans (measure_iUnion_null hcon).le) bot_le
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hEnm : MeasurableSet (En n) :=
    measurableSet_lt (measurable_coe_real_ereal.comp
      ((measurable_ereal_toReal.comp hbarm).add_const _)) hbotm
  set Q : Set Ω := En n ∩ {ω | M.θ ω = 0} with hQdef
  have hQm : MeasurableSet Q := hEnm.inter hθ0m
  -- the agent: `U = ε V`
  set Cv : ℝ := M.v.bad L.bot - M.v.bad L.top with hCv
  have hCv0 : 0 ≤ Cv := by
    have := bad_le M.hv (show L.bot ≤ topL from bot_le' _)
    simp only [hCv]; linarith
  have hCvl : ∀ l : L.Lvl, M.v.bad L.bot - M.v.bad l ≤ Cv := fun l => by
    have := bad_le M.hv (show l ≤ topL from le_top' l)
    simp only [hCv]; linarith
  set ε : ℝ := δ / (Cv + 1) with hε
  have hεpos : 0 < ε := div_pos hδpos (by linarith)
  have hεC : ε * Cv < δ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hug : ∀ l, u.good l = ε * M.v.good l := fun _ => rfl
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  set F : Learning S := fullL S with hFdef
  -- the sandbox agent: stop at `ℓ̄` in the good state and at the lowest level in the bad state
  set ℓs : Ω → L.Lvl := fun ω => if M.θ ω = 1 then ℓbar ω else L.bot with hℓs
  have hℓsm : Measurable ℓs := Measurable.ite hθ1m hτm measurable_const
  have hℓsF : IsStopLevel F.F ℓs := stop_full hℓsm
  have hℓs_le : ∀ ω, ℓs ω ≤ ℓbar ω := fun ω => by
    simp only [hℓs]; split_ifs
    · exact le_rfl
    · exact bot_le' _
  have hpt : ∀ (w : StatePayoff) (c : ℝ), 0 < c → (∀ l, w.good l = c * M.v.good l) →
      (∀ l, w.bad l = c * M.v.bad l) → ∀ (ℓ : Ω → L.Lvl) ω, ℓ ω ≤ ℓbar ω →
      rv M w ℓ ω ≤ rv M w ℓs ω ∧ (rv M w ℓs ω ≤ rv M w ℓ ω → ℓ ω = ℓs ω) := by
    intro w c hc hg hb ℓ ω hle
    rcases M.θ_binary ω with h | h
    · have hs : ℓs ω = L.bot := by simp only [hℓs]; rw [if_neg (by rw [h]; norm_num)]
      rw [rv_zero w h, rv_zero w h, hs, hb, hb]
      refine ⟨mul_le_mul_of_nonneg_left (bad_le M.hv (bot_le' _)) hc.le, fun h' => ?_⟩
      by_contra hne
      have hlt : L.bot < ℓ ω := lt_of_le_of_ne (bot_le' _) (Ne.symm hne)
      have := bad_lt M.hv hlt
      nlinarith
    · have hs : ℓs ω = ℓbar ω := by simp only [hℓs]; rw [if_pos h]
      rw [rv_one w h, rv_one w h, hs, hg, hg]
      refine ⟨mul_le_mul_of_nonneg_left (good_le M.hv hle) hc.le, fun h' => ?_⟩
      by_contra hne
      have hlt : ℓ ω < ℓbar ω := lt_of_le_of_ne hle hne
      have := good_lt M.hv hlt
      nlinarith
  have hJsG : ∀ (w : StatePayoff) (c : ℝ), 0 < c → (∀ l, w.good l = c * M.v.good l) →
      (∀ l, w.bad l = c * M.v.bad l) → ContW L w → ∀ ℓ, Measurable ℓ →
      (∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω) →
      J M w ℓ ≤ J M w ℓs ∧ (J M w ℓs ≤ J M w ℓ → ∀ᵐ ω ∂M.P, ℓ ω = ℓs ω) := by
    intro w c hc hg hb hwW ℓ hℓ hle
    have i1 := integrable_rv M hwW hℓ
    have i2 := integrable_rv M hwW hℓsm
    refine ⟨integral_mono_ae i1 i2 ?_, fun hge => ?_⟩
    · filter_upwards [hle] with ω h using (hpt w c hc hg hb ℓ ω h).1
    · have hnn : 0 ≤ᵐ[M.P] fun ω => rv M w ℓs ω - rv M w ℓ ω := by
        filter_upwards [hle] with ω h
        exact sub_nonneg.2 (hpt w c hc hg hb ℓ ω h).1
      have hz : ∫ ω, (rv M w ℓs ω - rv M w ℓ ω) ∂M.P = 0 := by
        rw [integral_sub i2 i1]
        have := integral_nonneg_of_ae hnn
        rw [integral_sub i2 i1] at this
        unfold J at hge; linarith
      have := (integral_eq_zero_iff_of_nonneg_ae hnn (i2.sub i1)).1 hz
      filter_upwards [this, hle] with ω hω h
      exact (hpt w c hc hg hb ℓ ω h).2 (by simp only [Pi.zero_apply] at hω; linarith)
  have hJs := hJsG u ε hεpos hug hub huW
  have hsOpt : IsLStar S F u (sandbox ℓbar) ℓs := by
    have hobj_s : agentObj S F u (sandbox ℓbar) ℓs = ((J M u ℓs : ℝ) : EReal) := by
      rw [agentObj_sandbox F huW hτm hℓsF, if_pos (ae_of_all _ hℓs_le)]
    refine ⟨⟨hℓsF, fun ℓ' hℓ' => ?_⟩, fun ℓ' h' => ?_⟩
    · rw [agentObj_sandbox F huW hτm hℓ', hobj_s]
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (hJs ℓ' (measurable_stop hℓ') h).1
      · exact bot_le
    · have h1 := h'.2 ℓs hℓsF
      rw [agentObj_sandbox F huW hτm h'.1, hobj_s] at h1
      split_ifs at h1 with h
      · have := (hJs ℓ' (measurable_stop h'.1) h).2 (EReal.coe_le_coe_iff.1 h1)
        filter_upwards [this] with ω hω
        rw [hω]
      · exact absurd h1 ereal_coe_le_bot
  have hout_s : outcome S F u (sandbox ℓbar) = J M M.v ℓs := by
    obtain ⟨hL, he⟩ := outcome_spec ⟨ℓs, hsOpt⟩
    rw [he, payVal_eq M hL.1.1 hvW]
    unfold J
    refine integral_congr_ae ?_
    filter_upwards [lstar_ae_eq hL hsOpt] with ω hω
    simp only [rv, hω]
  -- the agent facing `φ`
  obtain ⟨hLφ, heφ⟩ := outcome_spec (hφ.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ_def
  have hφF := hLφ.1.1
  have hmeasφ : ∀ ℓ, IsStopLevel F.F ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable hφ.2.1 F hℓ
  set U : (Ω → L.Lvl) → Ω → ℝ := fun ℓ ω => u.ind (belief M F.F ℓ ω) (ℓ ω) with hU
  have hUint : ∀ ℓ, IsStopLevel F.F ℓ → Integrable (U ℓ) M.P :=
    fun ℓ hℓ => integrable_ind_belief M hℓ huW
  have hUJ : ∀ ℓ, IsStopLevel F.F ℓ → ∫ ω, U ℓ ω ∂M.P = J M u ℓ :=
    fun ℓ hℓ => payVal_eq M hℓ huW
  have hobj : ∀ ℓ, agentObj S F u φ ℓ = eExp M.P (fun ω => ((U ℓ ω : ℝ) : EReal) - φ (ℓ ω) ω) :=
    fun ℓ => rfl
  have hbarF : IsStopLevel F.F ℓbar := stop_full hτm
  have hbarInt : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hℓbar⟩)
  have hobjbar : agentObj S F u φ ℓbar =
      ((∫ ω, (U ℓbar ω - (φ (ℓbar ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hbarF).sub hbarInt) ?_
    filter_upwards [hfin] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
  have hbarne : agentObj S F u φ ℓbar ≠ ⊥ := by rw [hobjbar]; exact EReal.coe_ne_bot _
  have hφne : agentObj S F u φ ℓφ ≠ ⊥ := fun h =>
    hbarne (le_bot_iff.mp (h ▸ hLφ.1.2 ℓbar hbarF))
  have hA : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := by
    by_contra hcon
    have hB : MeasurableSet {ω | ℓbar ω < ℓφ ω} := measurableSet_lt hτm (measurable_stop hφF)
    have hpos : M.P {ω | ℓbar ω < ℓφ ω} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [not_le] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos ?_
    filter_upwards [hlim] with ω hω hb
    rw [hω _ hb]; exact EReal.sub_top _
  have hφtop : ∀ᵐ ω ∂M.P, φ (ℓφ ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓφ ω) ω = ⊤} :=
      hmeasφ ℓφ hφF (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓφ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [ne_eq, not_not] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
    rw [Set.mem_ofPred_eq] at hω
    rw [hω]; exact EReal.sub_top _
  have hgood : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓφ ω) ω ∧ φ (ℓφ ω) ω ≠ ⊤ ∧ φ (ℓφ ω) ω ≠ ⊥ := by
    filter_upwards [hdec, hfin, hA, hφtop] with ω hd hf ha ht
    have h1 := hd (ℓφ ω) (ℓbar ω) ha le_rfl
    exact ⟨h1, ht, fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1))⟩
  have hφInt : Integrable (fun ω => (φ (ℓφ ω) ω).toReal) M.P := by
    have hm : Measurable (fun ω => (φ (ℓφ ω) ω).toReal) :=
      measurable_ereal_toReal.comp (hmeasφ ℓφ hφF)
    have hlin := lintegral_neg_ne_top_of_eExp_ne_bot M.P (by rw [← hobj]; exact hφne)
    have hpm : AEMeasurable (fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal) M.P :=
      measurable_ereal_toENNReal.comp_aemeasurable ((((hUint _ hφF).1.aemeasurable.coe_real_ereal).sub
        (hmeasφ ℓφ hφF).aemeasurable).neg)
    have hpos := integrable_toReal_of_lintegral_ne_top hpm hlin
    refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun ω => (φ (ℓbar ω) ω).toReal)
      (g₂ := fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal.toReal + U ℓφ ω)
      ?_ ?_ hbarInt (hpos.add (hUint _ hφF))
    · filter_upwards [hgood, hfin] with ω hg hf
      exact EReal.toReal_le_toReal hg.1 hf.2 hg.2.1
    · filter_upwards [hgood] with ω hg
      have e : (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)) =
          (((φ (ℓφ ω) ω).toReal - U ℓφ ω : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hg.2.1 hg.2.2, ← EReal.coe_sub, ← EReal.coe_neg]
        congr 1; simp
      rw [e, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      have := le_max_left ((φ (ℓφ ω) ω).toReal - U ℓφ ω) 0
      linarith
  have hobjφ : agentObj S F u φ ℓφ =
      ((∫ ω, (U ℓφ ω - (φ (ℓφ ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hφF).sub hφInt) ?_
    filter_upwards [hgood] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.2.1 hω.2.2]
  -- Step 7: on `Q` the agent facing `φ` does not stop at the lowest level
  set Q' : Set Ω := Q ∩ {ω | ℓφ ω = L.bot} with hQ'def
  have hQ'm : MeasurableSet Q' := hQm.inter ((measurable_stop hφF) (measurableSet_singleton _))
  have hQ'0 : M.P Q' = 0 := by
    by_contra hQ'pos
    set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ Q' then ℓbar ω else ℓφ ω with hℓ'
    have hℓ'm : Measurable ℓ' := Measurable.ite hQ'm hτm (measurable_stop hφF)
    have hℓ'F : IsStopLevel F.F ℓ' := stop_full hℓ'm
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin, hgood] with ω hf hg
      simp only [hℓ']; split_ifs
      · exact hf
      · exact hg.2
    have hφ'eq : (fun ω => (φ (ℓ' ω) ω).toReal) =
        Q'.piecewise (fun ω => (φ (ℓbar ω) ω).toReal) (fun ω => (φ (ℓφ ω) ω).toReal) := by
      funext ω; simp only [hℓ', Set.piecewise]; split_ifs <;> rfl
    have hφ'Int : Integrable (fun ω => (φ (ℓ' ω) ω).toReal) M.P := by
      rw [hφ'eq]; exact Integrable.piecewise hQ'm hbarInt.integrableOn hφInt.integrableOn
    have hobj' : agentObj S F u φ ℓ' =
        ((∫ ω, (U ℓ' ω - (φ (ℓ' ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
      rw [hobj]
      refine eExp_eq_coe_of_ae M.P ((hUint _ hℓ'F).sub hφ'Int) ?_
      filter_upwards [hfin'] with ω hω
      rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
    have hle := hLφ.1.2 ℓ' hℓ'F
    rw [hobj', hobjφ, EReal.coe_le_coe_iff, integral_sub (hUint _ hℓ'F) hφ'Int,
      integral_sub (hUint _ hφF) hφInt, hUJ _ hℓ'F, hUJ _ hφF] at hle
    unfold J at hle
    have i1 := integrable_rv M huW hℓ'm
    have i2 := integrable_rv M huW (measurable_stop hφF)
    have hgi : Integrable (fun ω => (rv M u ℓ' ω - rv M u ℓφ ω) -
        ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal)) M.P :=
      (i1.sub i2).sub (hφ'Int.sub hφInt)
    have hgle : ∫ ω, ((rv M u ℓ' ω - rv M u ℓφ ω) -
        ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal)) ∂M.P ≤ 0 := by
      have e := integral_sub (i1.sub i2) (hφ'Int.sub hφInt)
      simp only [Pi.sub_apply] at e
      rw [e, integral_sub i1 i2, integral_sub hφ'Int hφInt]
      linarith
    have hind : (Q'.indicator fun _ => δ - ε * Cv) ≤ᵐ[M.P] fun ω =>
        (rv M u ℓ' ω - rv M u ℓφ ω) - ((φ (ℓ' ω) ω).toReal - (φ (ℓφ ω) ω).toReal) := by
      filter_upwards [hgood, hfin] with ω hg hf
      by_cases hq : ω ∈ Q'
      · rw [indicator_of_mem hq]
        have hl' : ℓ' ω = ℓbar ω := by simp only [hℓ']; rw [if_pos hq]
        obtain ⟨⟨hEnω, h0⟩, hbot⟩ := hq
        have h0' : M.θ ω = 0 := h0
        have hbot' : ℓφ ω = L.bot := hbot
        simp only [hEn, mem_setOf_eq] at hEnω
        have hφb : φ L.bot ω ≠ ⊤ := by rw [← hbot']; exact hg.2.1
        have hφb' : φ L.bot ω ≠ ⊥ := by rw [← hbot']; exact hg.2.2
        rw [← EReal.coe_toReal hφb hφb', EReal.coe_lt_coe_iff] at hEnω
        rw [rv_zero u h0', rv_zero u h0', hl', hbot', hub, hub]
        have := mul_le_mul_of_nonneg_left (hCvl (ℓbar ω)) hεpos.le
        nlinarith
      · rw [indicator_of_notMem hq]
        have hl' : ℓ' ω = ℓφ ω := by simp only [hℓ']; rw [if_neg hq]
        simp only [rv, hl', sub_self, le_refl]
    have hlow := integral_mono_ae ((integrable_const (δ - ε * Cv)).indicator hQ'm) hgi hind
    rw [integral_indicator_const _ hQ'm, smul_eq_mul] at hlow
    have hpos : 0 < M.P.real Q' := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hQ'pos (measure_ne_top _ _)
    have := mul_pos hpos (show 0 < δ - ε * Cv by linarith)
    linarith
  have hQne : ∀ᵐ ω ∂M.P, ω ∈ Q → ℓφ ω ≠ L.bot := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ'0
    filter_upwards [hQ'0] with ω hω hq hb
    exact hω ⟨hq, hb⟩
  -- Step 8: the principal strictly prefers the sandbox
  refine ⟨F, u, hu, ?_⟩
  rw [heφ, payVal_eq M hφF hvW, hout_s]
  have hv := hJsG M.v 1 one_pos (fun l => (one_mul _).symm) (fun l => (one_mul _).symm) hvW
    ℓφ (measurable_stop hφF) hA
  refine lt_of_le_of_ne hv.1 fun heq => hn ?_
  have hae := hv.2 heq.ge
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae, hQne] with ω h1 h2 hq
  apply h2 hq
  have h0 : M.θ ω = 0 := hq.2
  rw [h1]; simp only [hℓs]; rw [if_neg (by rw [h0]; norm_num)]

theorem lemma8_dominance {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ :=
  ⟨fun F _ hu => lemma8_weak hℓbar hφ hlim hdec hfin F hu,
    lemma8_strict hℓbar hp0 hp1 hφ hlim hdec hfin hneq⟩

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-! ### Extended-real expectations: monotonicity, splitting, adding a bounded variable -/

lemma toENNReal_le_of_le {x y : EReal} (h : x ≤ y) : x.toENNReal ≤ y.toENNReal :=
  EReal.toENNReal_le_toENNReal h

lemma eExp_mono_ae (P : Measure Ω) {X Y : Ω → EReal} (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    eExp P X ≤ eExp P Y := by
  unfold eExp
  have hN : ∫⁻ ω, (-Y ω).toENNReal ∂P ≤ ∫⁻ ω, (-X ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun ω hω => toENNReal_le_of_le (EReal.neg_le_neg_iff.2 hω))
  have hP : ∫⁻ ω, (X ω).toENNReal ∂P ≤ ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun ω hω => toENNReal_le_of_le hω)
  by_cases hX : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤
  · rw [if_pos hX]; exact bot_le
  · have hY : ∫⁻ ω, (-Y ω).toENNReal ∂P ≠ ⊤ := ne_top_of_le_ne_top hX hN
    rw [if_neg hX, if_neg hY]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hP)
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 hN)

lemma sub_ne_bot' (b : ℝ≥0∞) (y : ℝ) : (b : EReal) - (y : EReal) ≠ ⊥ := by
  induction b using ENNReal.recTopCoe with
  | top => rw [EReal.coe_ennreal_top, EReal.top_sub_coe]; exact top_ne_bot
  | coe b => rw [show ((b : ℝ≥0∞) : EReal) = ((b : ℝ) : EReal) from rfl, ← EReal.coe_sub]
             exact EReal.coe_ne_bot _

lemma ereal_sub_add_sub {a b : ℝ≥0∞} {x y : ℝ} :
    ((a : EReal) - (x : EReal)) + ((b : EReal) - (y : EReal)) =
      ((a + b : ℝ≥0∞) : EReal) - ((x + y : ℝ) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_of_ne_bot (sub_ne_bot' b y),
      top_add, EReal.coe_ennreal_top, EReal.top_sub_coe]
  rcases eq_or_ne b ⊤ with rfl | hb
  · rw [EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.add_top_of_ne_bot (sub_ne_bot' a x),
      add_top, EReal.coe_ennreal_top, EReal.top_sub_coe]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    max_eq_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1; ring

lemma indicator_toENNReal {B : Set Ω} {X : Ω → EReal} (ω : Ω) :
    (B.indicator X ω).toENNReal = B.indicator (fun ω => (X ω).toENNReal) ω := by
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

lemma neg_indicator_toENNReal {B : Set Ω} {X : Ω → EReal} (ω : Ω) :
    (-B.indicator X ω).toENNReal = B.indicator (fun ω => (-X ω).toENNReal) ω := by
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

lemma eExp_split (P : Measure Ω) (X : Ω → EReal) {B : Set Ω} (hB : MeasurableSet B) :
    eExp P X = eExp P (B.indicator X) + eExp P (Bᶜ.indicator X) := by
  unfold eExp
  simp_rw [indicator_toENNReal, neg_indicator_toENNReal]
  rw [lintegral_indicator hB, lintegral_indicator hB.compl, lintegral_indicator hB,
    lintegral_indicator hB.compl]
  have hN := lintegral_add_compl (fun ω => (-X ω).toENNReal) (μ := P) hB
  have hP := lintegral_add_compl (fun ω => (X ω).toENNReal) (μ := P) hB
  set n1 := ∫⁻ ω in B, (-X ω).toENNReal ∂P
  set n2 := ∫⁻ ω in Bᶜ, (-X ω).toENNReal ∂P
  set p1 := ∫⁻ ω in B, (X ω).toENNReal ∂P
  set p2 := ∫⁻ ω in Bᶜ, (X ω).toENNReal ∂P
  rw [← hN, ← hP]
  by_cases h1 : n1 = ⊤
  · rw [if_pos h1, h1, top_add, if_pos rfl, EReal.bot_add]
  by_cases h2 : n2 = ⊤
  · rw [if_pos h2, h2, add_top, if_pos rfl, EReal.add_bot]
  rw [if_neg h1, if_neg h2, if_neg (ENNReal.add_ne_top.2 ⟨h1, h2⟩)]
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2]
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [ereal_sub_add_sub, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]

lemma ofReal_le_add' {a b c : ℝ} (h : a ≤ b + c) : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c :=
  (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

/-- pointwise bounds for the positive and negative parts of `u + X` -/
lemma pt_bounds (u : ℝ) (x : EReal) :
    (-x).toENNReal ≤ (-((u : EReal) + x)).toENNReal + ENNReal.ofReal |u| ∧
    (-((u : EReal) + x)).toENNReal ≤ (-x).toENNReal + ENNReal.ofReal |u| ∧
    x.toENNReal ≤ ((u : EReal) + x).toENNReal + ENNReal.ofReal |u| ∧
    ((u : EReal) + x).toENNReal ≤ x.toENNReal + ENNReal.ofReal |u| := by
  induction x using EReal.rec with
  | bot => simp [EReal.add_bot]
  | top => simp [EReal.coe_add_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    refine ⟨ofReal_le_add' ?_, ofReal_le_add' ?_, ofReal_le_add' ?_, ofReal_le_add' ?_⟩ <;>
      cases abs_cases u <;> linarith

lemma eExp_add_real (P : Measure Ω) {U : Ω → ℝ} (hU : Integrable U P) {X : Ω → EReal}
    (hX : Measurable X) :
    eExp P (fun ω => (U ω : EReal) + X ω) = ((∫ ω, U ω ∂P : ℝ) : EReal) + eExp P X := by
  have hUf : ∫⁻ ω, ENNReal.ofReal |U ω| ∂P ≠ ⊤ := by
    have := hU.abs.lintegral_lt_top; exact this.ne
  have hUm : AEMeasurable (fun ω => ENNReal.ofReal |U ω|) P := hU.aemeasurable.abs.ennreal_ofReal
  have hN1 : ∫⁻ ω, (-X ω).toENNReal ∂P ≤
      ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).1).trans (lintegral_add_right' _ hUm).le
  have hN2 : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P ≤
      ∫⁻ ω, (-X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.1).trans (lintegral_add_right' _ hUm).le
  have hP1 : ∫⁻ ω, (X ω).toENNReal ∂P ≤
      ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.2.1).trans (lintegral_add_right' _ hUm).le
  have hP2 : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P ≤
      ∫⁻ ω, (X ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal |U ω| ∂P :=
    (lintegral_mono fun ω => (pt_bounds (U ω) (X ω)).2.2.2).trans (lintegral_add_right' _ hUm).le
  unfold eExp
  by_cases hN : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤
  · have : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P = ⊤ := by
      by_contra hc
      have := hN1.trans_lt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hc, lt_top_iff_ne_top.2 hUf⟩)
      rw [hN] at this; exact lt_irrefl _ this
    rw [if_pos this, if_pos hN, EReal.add_bot]
  have hN' : ∫⁻ ω, (-((U ω : EReal) + X ω)).toENNReal ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hN, hUf⟩) hN2
  rw [if_neg hN, if_neg hN']
  by_cases hP : ∫⁻ ω, (X ω).toENNReal ∂P = ⊤
  · have hPU : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P = ⊤ := by
      by_contra hc
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc, hUf⟩) hP1 hP
    rw [hPU, hP, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hN']
    simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_ennreal_top,
      EReal.top_sub_coe]
    exact (EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)).symm
  have hP' : ∫⁻ ω, ((U ω : EReal) + X ω).toENNReal ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hP, hUf⟩) hP2
  -- the finite case
  have hm1 : AEMeasurable (fun ω => (X ω).toENNReal) P := (measurable_ereal_toENNReal.comp hX).aemeasurable
  have hm2 : AEMeasurable (fun ω => (-X ω).toENNReal) P :=
    (measurable_ereal_toENNReal.comp hX.neg).aemeasurable
  have hfin : ∀ᵐ ω ∂P, X ω ≠ ⊤ ∧ X ω ≠ ⊥ := by
    filter_upwards [ae_lt_top' hm1 hP, ae_lt_top' hm2 hN] with ω h1 h2
    refine ⟨fun h => by simp [h] at h1, fun h => by simp [h] at h2⟩
  have hXi : Integrable (fun ω => (X ω).toReal) P := by
    refine ⟨(measurable_ereal_toReal.comp hX).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : ∫⁻ ω, ‖(X ω).toReal‖ₑ ∂P ≤ ∫⁻ ω, ((X ω).toENNReal + (-X ω).toENNReal) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs]
      induction X ω using EReal.rec with
      | bot => simp
      | top => simp
      | coe x =>
        rw [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; exact le_self_add
        · rw [abs_of_nonpos h]; exact le_add_self
    exact lt_of_le_of_lt (hle.trans (lintegral_add_left' hm1 _).le)
      (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hP, lt_top_iff_ne_top.2 hN⟩)
  have e1 := eExp_eq_coe_of_ae P hXi (by filter_upwards [hfin] with ω h using (EReal.coe_toReal h.1 h.2).symm)
  have e2 := eExp_eq_coe_of_ae P (f := fun ω => U ω + (X ω).toReal) (hU.add hXi)
    (X := fun ω => (U ω : EReal) + X ω)
    (by filter_upwards [hfin] with ω h; rw [EReal.coe_add, EReal.coe_toReal h.1 h.2])
  unfold eExp at e1 e2
  rw [if_neg hN] at e1; rw [if_neg hN'] at e2
  rw [e1, e2, integral_add hU hXi, EReal.coe_add]

/-- The agent's objective splits into the expected payoff and the expected transfer. -/
lemma agentObj_eq {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ)
    (hφm : Measurable (fun ω => φ (ℓ ω) ω)) :
    agentObj S F u φ ℓ = ((J M u ℓ : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ ω) ω) := by
  unfold agentObj
  have e : (fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω) =
      fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) + -φ (ℓ ω) ω := by
    funext ω; exact sub_eq_add_neg _ _
  rw [e, eExp_add_real M.P (integrable_ind_belief M hℓ hu) (X := fun ω => -φ (ℓ ω) ω)
    (continuous_neg.measurable.comp hφm)]
  congr 2
  exact payVal_eq M hℓ hu

/-! ### Right-continuity is automatic on a finite technology space -/

lemma isMax_or_cover (hfin : L.carrier.Finite) (l : L.Lvl) :
    IsMax l ∨ ∃ j > l, Set.Ioo l j = ∅ := by
  haveI : Finite L.Lvl := hfin.to_subtype
  by_cases h : IsMax l
  · exact Or.inl h
  · right
    rw [not_isMax_iff] at h
    obtain ⟨j, hj, hmin⟩ := (Set.toFinite {x : L.Lvl | l < x}).exists_minimal h
    refine ⟨j, hj, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
    exact absurd (hmin hx.1 hx.2.le) (not_le.2 hx.2)

lemma rc_of_finite (hfin : L.carrier.Finite) (F : Filtration L.Lvl m0) : IsRightContinuous F := by
  intro l
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ l' : L.Lvl, l ≤ l' → (l' : ℝ) < (l : ℝ) + ε → l' = l := by
    rcases isMax_or_cover hfin l with h | ⟨j, hj, hIoo⟩
    · exact ⟨1, one_pos, fun l' h1 _ => le_antisymm (h h1) h1⟩
    · refine ⟨(j : ℝ) - l, sub_pos.2 hj, fun l' h1 h2 => ?_⟩
      by_contra hne
      have hlt : l < l' := lt_of_le_of_ne h1 (Ne.symm hne)
      have : l' < j := by
        show (l' : ℝ) < j
        linarith
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) l' ⟨hlt, this⟩
  exact (iInf₂_le ε hε).trans (iSup₂_le fun l' hl' => by rw [hgap l' hl'.1 hl'.2])

/-! ### The filtration that reveals an event at a stopping level -/

/-- `B` is determined at level `l` by the principal's information, except on the revealed
event `C ∩ {τ ≤ l}`, where it is determined by the principal's information together with `C`. -/
def RevealSet (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) (B : Set Ω) : Prop :=
  ∃ B1 B2 : Set Ω, MeasurableSet[S.G l] B1 ∧ MeasurableSet[S.G l] B2 ∧
    ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2))

set_option warn.classDefReducibility false in
def revealSigma (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) : MeasurableSpace Ω where
  MeasurableSet' := RevealSet S τ C l
  measurableSet_empty := ⟨∅, ∅, @MeasurableSet.empty _ (S.G l), @MeasurableSet.empty _ (S.G l), fun ω => by simp⟩
  measurableSet_compl B := fun ⟨B1, B2, h1, h2, e⟩ =>
    ⟨B1ᶜ, B2ᶜ, h1.compl, h2.compl, fun ω => by
      have := e ω; simp only [mem_compl_iff] at this ⊢; tauto⟩
  measurableSet_iUnion f hf := by
    choose B1 B2 h1 h2 e using hf
    refine ⟨⋃ i, B1 i, ⋃ i, B2 i, MeasurableSet.iUnion h1, MeasurableSet.iUnion h2, fun ω => ?_⟩
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (e i ω).1 hi with h | h
      · exact Or.inl ⟨h.1, i, h.2⟩
      · exact Or.inr ⟨h.1, i, h.2⟩
    · rintro (⟨hE, i, hi⟩ | ⟨hE, i, hi⟩)
      · exact ⟨i, (e i ω).2 (Or.inl ⟨hE, hi⟩)⟩
      · exact ⟨i, (e i ω).2 (Or.inr ⟨hE, hi⟩)⟩

lemma G_le_reveal (S : Setting M L) (τ : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) :
    S.G l ≤ revealSigma S τ C l := fun B hB => ⟨B, B, hB, hB, fun ω => by tauto⟩

lemma reveal_C (S : Setting M L) {τ : Ω → L.Lvl} (C : Set Ω) (l : L.Lvl) :
    MeasurableSet[revealSigma S τ C l] (C ∩ {ω | τ ω ≤ l}) :=
  ⟨univ, ∅, @MeasurableSet.univ _ (S.G l), @MeasurableSet.empty _ (S.G l), fun ω => by
    simp only [mem_inter_iff, mem_setOf_eq, mem_univ, and_true, mem_empty_iff_false]; tauto⟩

/-- The learning process that reveals the event `C` at the `G`-stopping level `τ`. -/
def revealF (S : Setting M L) {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) {C : Set Ω}
    (hC : MeasurableSet C) : Filtration L.Lvl m0 where
  seq := revealSigma S τ C
  mono' l l' hll' B := by
    rintro ⟨B1, B2, h1, h2, e⟩
    refine ⟨(B1 ∩ {ω | τ ω ≤ l}) ∪ (B2 ∩ {ω | τ ω ≤ l}ᶜ), B2, ?_, S.G.mono hll' _ h2, fun ω => ?_⟩
    · have hτl := measurableSet_stop_le hτ l
      exact ((S.G.mono hll' _ h1).inter (S.G.mono hll' _ hτl)).union
        ((S.G.mono hll' _ h2).inter (S.G.mono hll' _ hτl).compl)
    · rw [e ω]
      simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
      by_cases hc : ω ∈ C
      · by_cases h1 : τ ω ≤ l
        · have h2 : τ ω ≤ l' := h1.trans hll'
          tauto
        · by_cases h2 : τ ω ≤ l'
          · tauto
          · tauto
      · tauto
  le' l B := by
    rintro ⟨B1, B2, h1, h2, e⟩
    have hE : MeasurableSet (C ∩ {ω | τ ω ≤ l}) := hC.inter (S.G.le l _ (measurableSet_stop_le hτ l))
    have : B = (B1 ∩ (C ∩ {ω | τ ω ≤ l})) ∪ (B2 \ (C ∩ {ω | τ ω ≤ l})) := by
      ext ω; rw [e ω]; simp only [mem_union, mem_inter_iff, mem_diff, mem_setOf_eq]; tauto
    rw [this]
    exact ((S.G.le l _ h1).inter hE).union ((S.G.le l _ h2).diff hE)

def revealL (S : Setting M L) (hfin : L.carrier.Finite) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) : Learning S where
  F := revealF S hτ hC
  rc := rc_of_finite hfin _
  finer := G_le_reveal S τ C

/-! ### Small extended-real facts -/

lemma ereal_add_coe_le_iff {x y : EReal} (c : ℝ) : x + (c : EReal) ≤ y + (c : EReal) ↔ x ≤ y := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    induction y using EReal.rec with
    | bot => simp
    | top => simp
    | coe y => simp [EReal.top_add_coe, ← EReal.coe_add]
  | coe x =>
    induction y using EReal.rec with
    | bot => simp [← EReal.coe_add]
    | top => simp [EReal.top_add_coe, ← EReal.coe_add]
    | coe y => rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; simp

/-! ### The independent uniform variable -/

lemma xi_lt (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P {ω | ξ ω < c} = ENNReal.ofReal c := by
  have : M.P {ω | ξ ω < c} = M.P.map ξ (Set.Iio c) := by
    rw [Measure.map_apply hξ measurableSet_Iio]; rfl
  rw [this, hmap, Measure.restrict_apply measurableSet_Iio]
  have e : Set.Iio c ∩ Set.Icc 0 1 = Set.Ico 0 c := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [e, Real.volume_Ico, sub_zero]

lemma xi_ge (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P {ω | c ≤ ξ ω} = ENNReal.ofReal (1 - c) := by
  haveI := M.isProb
  have hc : {ω | c ≤ ξ ω} = {ω | ξ ω < c}ᶜ := by ext ω; simp [not_lt]
  rw [hc, prob_compl_eq_one_sub (μ := M.P) (s := {ω | ξ ω < c}) (hξ measurableSet_Iio), xi_lt M hξ hmap hc0 hc1,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hc0]

/-- `E[h · 1{ξ < c}] = E[h] · P(ξ < c)` for `h` independent of `ξ`. -/
lemma integral_mul_xi (S : Setting M L) {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {h : Ω → ℝ} (hh : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h)
    (c : ℝ) :
    ∫ ω, h ω * {ω | ξ ω < c}.indicator 1 ω ∂M.P =
      (∫ ω, h ω ∂M.P) * M.P.real {ω | ξ ω < c} := by
  set g : Ω → ℝ := {ω | ξ ω < c}.indicator 1
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hgm : Measurable[MeasurableSpace.comap ξ inferInstance] g := by
    have : g = (Set.Iio c).indicator (1 : ℝ → ℝ) ∘ ξ := by
      funext ω; simp only [g, Function.comp, Set.indicator, mem_setOf_eq, mem_Iio, Pi.one_apply]
    rw [this]
    exact (measurable_one.indicator measurableSet_Iio).comp (Measurable.of_comap_le le_rfl)
  have hind' : IndepFun h g M.P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hh.comap_le) hgm.comap_le
  have := hind'.integral_mul_eq_mul_integral (hh.mono hMg le_rfl).aestronglyMeasurable
    (hgm.mono (Measurable.comap_le hξ) le_rfl).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this]
  congr 1
  show ∫ x, {ω | ξ ω < c}.indicator 1 x ∂M.P = _
  rw [integral_indicator_one (s := {ω | ξ ω < c}) (hξ measurableSet_Iio)]

/-- `∫⁻ f · 1{c ≤ ξ} = ∫⁻ f · P(c ≤ ξ)` for `f` independent of `ξ`. -/
lemma lintegral_mul_xi (S : Setting M L) {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ≥0∞} (hf : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f)
    (c : ℝ) :
    ∫⁻ ω, f ω * {ω | c ≤ ξ ω}.indicator 1 ω ∂M.P =
      (∫⁻ ω, f ω ∂M.P) * M.P {ω | c ≤ ξ ω} := by
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hgm : Measurable[MeasurableSpace.comap ξ inferInstance]
      ({ω | c ≤ ξ ω}.indicator (1 : Ω → ℝ≥0∞)) := by
    have : {ω | c ≤ ξ ω}.indicator (1 : Ω → ℝ≥0∞) = (Set.Ici c).indicator 1 ∘ ξ := by
      funext ω; simp only [Function.comp, Set.indicator, mem_setOf_eq, mem_Ici, Pi.one_apply]
    rw [this]
    exact (measurable_one.indicator measurableSet_Ici).comp (Measurable.of_comap_le le_rfl)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMg
    (Measurable.comap_le hξ) hind.symm hf hgm,
    lintegral_indicator_one (s := {ω | c ≤ ξ ω}) (hξ measurableSet_Ici)]

/-! ### Stopping levels of the revealing filtration -/

open Classical in
/-- The first level at which `ω ∈ R l` (the largest level if there is none). -/
noncomputable def firstHit (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) (ω : Ω) : L.Lvl :=
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  if h : (Finset.univ.filter (fun k => ω ∈ R k)).Nonempty then
    (Finset.univ.filter (fun k => ω ∈ R k)).min' h else ⟨L.top, top_mem L⟩

lemma firstHit_le_iff (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) (ω : Ω) (l : L.Lvl) :
    firstHit hfin R ω ≤ l ↔ (∃ k ≤ l, ω ∈ R k) ∨ ((∀ k, ω ∉ R k) ∧ (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l) := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold firstHit
  split_ifs with h
  · constructor
    · intro hl
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Or.inl ⟨_, hl, hm⟩
    · rintro (⟨k, hkl, hk⟩ | ⟨hno, _⟩)
      · exact (Finset.min'_le _ k (by simp [hk])).trans hkl
      · obtain ⟨k, hk⟩ := h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact absurd hk (hno k)
  · have hno : ∀ k, ω ∉ R k := fun k hk => h ⟨k, by simp [hk]⟩
    constructor
    · intro hl; exact Or.inr ⟨hno, hl⟩
    · rintro (⟨k, _, hk⟩ | ⟨_, hl⟩)
      · exact absurd hk (hno k)
      · exact hl

lemma firstHit_stop (hfin : L.carrier.Finite) {Fl : Filtration L.Lvl m0} {R : L.Lvl → Set Ω}
    (hR : ∀ l, MeasurableSet[Fl l] (R l)) : IsStopLevel Fl (firstHit hfin R) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  rw [isStopLevel_iff]
  intro l
  have e : {ω | firstHit hfin R ω ≤ l} = (⋃ k, ⋃ (_ : k ≤ l), R k) ∪
      ({ω | ∀ k, ω ∉ R k} ∩ {_ω | (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l}) := by
    ext ω; simp only [mem_setOf_eq, firstHit_le_iff, mem_union, mem_iUnion, mem_inter_iff,
      exists_prop]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    Fl.mono hk _ (hR k)) ?_
  by_cases ht : (⟨L.top, top_mem L⟩ : L.Lvl) ≤ l
  · have : {ω | ∀ k, ω ∉ R k} = ⋂ k, (R k)ᶜ := by ext ω; simp
    rw [this]
    exact (MeasurableSet.iInter fun k => (Fl.mono ((le_top' k).trans ht) _ (hR k)).compl).inter
      (by simp only [ht, setOf_true]; exact @MeasurableSet.univ _ (Fl l))
  · simp only [ht, setOf_false, inter_empty]; exact @MeasurableSet.empty _ (Fl l)

lemma firstHit_eq (hfin : L.carrier.Finite) {R : L.Lvl → Set Ω} {ℓ : Ω → L.Lvl} {ω : Ω}
    (h : ∀ l, ℓ ω ≤ l ↔ ω ∈ R l) : firstHit hfin R ω = ℓ ω := by
  apply le_antisymm
  · exact (firstHit_le_iff hfin R ω (ℓ ω)).2 (Or.inl ⟨ℓ ω, le_rfl, (h _).1 le_rfl⟩)
  · rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
    · exact ((h k).2 hkR).trans hk
    · exact absurd ((h ⟨L.top, top_mem L⟩).1 (show ℓ ω ≤ ⟨L.top, top_mem L⟩ from le_top' (ℓ ω)))
        (hno _)

/-- A stopping level of the revealing filtration agrees with a `G`-stopping level off `C` and with
another `G`-stopping level on `C`. -/
lemma reveal_decomp (S : Setting M L) (hfin : L.carrier.Finite) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (revealF S hτ hC) ℓ) :
    (∃ s', IsStopLevel S.G s' ∧ ∀ ω, ω ∉ C → s' ω = ℓ ω) ∧
      (∃ s'', IsStopLevel S.G s'' ∧ ∀ ω, ω ∈ C → s'' ω = ℓ ω) ∧
      IsStopLevel S.G (fun ω => min (ℓ ω) (τ ω)) := by
  have hm : ∀ l, RevealSet S τ C l {ω | ℓ ω ≤ l} := fun l => measurableSet_stop_le hℓ l
  choose B1 B2 h1 h2 e using hm
  refine ⟨⟨firstHit hfin B2, firstHit_stop hfin h2, fun ω hω => firstHit_eq hfin fun l => ?_⟩,
    ⟨firstHit hfin (fun l => (B1 l ∩ {ω | τ ω ≤ l}) ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ)),
      firstHit_stop hfin fun l => ((h1 l).inter (measurableSet_stop_le hτ l)).union
        ((h2 l).inter (measurableSet_stop_le hτ l).compl), fun ω hω => firstHit_eq hfin fun l => ?_⟩, ?_⟩
  · have := e l ω; simp only [mem_setOf_eq] at this; rw [this]; tauto
  · have := e l ω; simp only [mem_setOf_eq] at this; rw [this]
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]; tauto
  · rw [isStopLevel_iff]; intro l
    have : {ω | min (ℓ ω) (τ ω) ≤ l} = {ω | τ ω ≤ l} ∪ (B2 l ∩ {ω | τ ω ≤ l}ᶜ) := by
      ext ω; have := e l ω; simp only [mem_setOf_eq] at this
      simp only [mem_setOf_eq, min_le_iff, mem_union, mem_inter_iff, mem_compl_iff, this]; tauto
    rw [this]
    exact (measurableSet_stop_le hτ l).union ((h2 l).inter (measurableSet_stop_le hτ l).compl)

/-- `{τ < s}` is known at `τ` (finite technology space). -/
lemma lt_mem_stopSigma (hfin : L.carrier.Finite) {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω < s ω} := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have key : ∀ i, MeasurableSet[G i] ({ω | τ ω < s ω} ∩ {ω | τ ω ≤ i}) := by
    intro i
    have : {ω | τ ω < s ω} ∩ {ω | τ ω ≤ i} =
        ⋃ k, ⋃ (_ : k ≤ i), (({ω | τ ω ≤ k} \ {ω | τ ω < k}) ∩ {ω | s ω ≤ k}ᶜ) := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_diff, mem_compl_iff, not_le,
        not_lt, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨τ ω, h2, ⟨le_rfl, le_rfl⟩, h1⟩
      · rintro ⟨k, hk, ⟨h1, h2⟩, h3⟩
        have : τ ω = k := le_antisymm h1 h2
        exact ⟨this ▸ h3, this ▸ hk⟩
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => G.mono hk _
      (((measurableSet_stop_le hτ k).diff (measurableSet_lt_lvl hτ k)).inter
        (measurableSet_stop_le hs k).compl)
  refine measurableSet_stopSigma_of ?_ key
  have : {ω | τ ω < s ω} = ⋃ i, ({ω | τ ω < s ω} ∩ {ω | τ ω ≤ i}) := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨τ ω, h, le_rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => le_iSup_F G i (key i)

/-! ### The agent does not stop before `τ` when `τ` is optimal on the principal's information -/

lemma eExp_indicator_coe (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    {X : Ω → EReal} (hX : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) {B : Set Ω} (hB : MeasurableSet B) :
    eExp P (B.indicator X) = ((∫ ω, B.indicator f ω ∂P : ℝ) : EReal) := by
  refine eExp_eq_coe_of_ae P (hf.indicator hB) ?_
  filter_upwards [hX] with ω hω
  by_cases h : ω ∈ B
  · simp [indicator_of_mem h, hω]
  · simp [indicator_of_notMem h]

lemma ge_of_lstar {S : Setting M L} {F : Learning S} {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} {τ ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ) (hτF : IsStopLevel F.F τ)
    (hmeas : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω))
    (hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥)
    (hopt : ((J M u (fun ω => min (ℓ ω) (τ ω)) : ℝ) : EReal) +
        eExp M.P (fun ω => -φ (min (ℓ ω) (τ ω)) ω) ≤
      ((J M u τ : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ ω) ω)) :
    ∀ᵐ ω ∂M.P, τ ω ≤ ℓ ω := by
  classical
  haveI := M.isProb
  have hℓF := hℓ.1.1
  have hℓm := measurable_stop hℓF
  have hτm := measurable_stop hτF
  set B : Set Ω := {ω | ℓ ω < τ ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt hℓm hτm
  set ℓ1 : Ω → L.Lvl := fun ω => max (ℓ ω) (τ ω)
  set ℓm : Ω → L.Lvl := fun ω => min (ℓ ω) (τ ω)
  have h1F : IsStopLevel F.F ℓ1 := isStopLevel_max hℓF hτF
  have hmF : IsStopLevel F.F ℓm := isStopLevel_min hℓF hτF
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hτc : ∀ᵐ ω ∂M.P, Φ τ ω = ((-(φ (τ ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h
    simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  set a : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  set b : ℝ := ∫ ω, Bᶜ.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have ha : eExp M.P (B.indicator (Φ τ)) = (a : EReal) := eExp_indicator_coe M.P hτI.neg hτc hBm
  have hb : eExp M.P (Bᶜ.indicator (Φ τ)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hBm.compl
  have e1 : B.indicator (Φ ℓm) = B.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓm]; rw [min_eq_left (le_of_lt h)]
    · simp only [indicator_of_notMem h]
  have e2 : Bᶜ.indicator (Φ ℓm) = Bᶜ.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓm]
      rw [min_eq_right (not_lt.1 (show ¬ ℓ ω < τ ω from h))]
    · simp only [indicator_of_notMem h]
  have e3 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ1]; rw [max_eq_right (le_of_lt h)]
    · simp only [indicator_of_notMem h]
  have e4 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ1]
      rw [max_eq_left (not_lt.1 (show ¬ ℓ ω < τ ω from h))]
    · simp only [indicator_of_notMem h]
  set x := eExp M.P (B.indicator (Φ ℓ))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓ))
  have sm : eExp M.P (Φ ℓm) = x + (b : EReal) := by rw [eExp_split M.P _ hBm, e1, e2, hb]
  have sτ : eExp M.P (Φ τ) = (a : EReal) + (b : EReal) := by rw [eExp_split M.P _ hBm, ha, hb]
  have s1 : eExp M.P (Φ ℓ1) = (a : EReal) + y := by rw [eExp_split M.P _ hBm, e3, e4, ha]
  have sℓ : eExp M.P (Φ ℓ) = x + y := eExp_split M.P _ hBm
  have hJ := J_max_min M hu hℓm hτm
  change ((J M u ℓm : ℝ) : EReal) + eExp M.P (Φ ℓm) ≤ ((J M u τ : ℝ) : EReal) + eExp M.P (Φ τ) at hopt
  rw [sm, sτ, ← add_assoc, ← add_assoc, ereal_add_coe_le_iff] at hopt
  -- `ℓ ∨ τ` does at least as well as `ℓ`
  have hbetter : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F hu hℓF (hmeas _ hℓF), agentObj_eq F hu h1F (hmeas _ h1F)]
    change ((J M u ℓ : ℝ) : EReal) + eExp M.P (Φ ℓ) ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [sℓ, s1, ← add_assoc, ← add_assoc]
    refine add_le_add_left ?_ y
    have := add_le_add_right hopt (((J M u ℓ - J M u ℓm : ℝ)) : EReal)
    rw [← add_assoc, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at this
    have e5 : J M u ℓ - J M u ℓm + J M u ℓm = J M u ℓ := by ring
    have e6 : J M u ℓ - J M u ℓm + (J M u τ + a) = J M u ℓ1 + a := by linarith
    rw [e5, e6] at this
    rwa [EReal.coe_add] at this
  have hopt1 : IsOpt S F u φ ℓ1 := ⟨h1F, fun ℓ' hℓ' => (hℓ.1.2 ℓ' hℓ').trans hbetter⟩
  filter_upwards [hℓ.2 ℓ1 hopt1] with ω hω
  exact (le_max_right _ _).trans hω

lemma Gtop_le_top' (S : Setting M L) : S.G ⟨L.top, top_mem L⟩ ≤ Filtration.top' S.G := by
  unfold Filtration.top'; exact le_iSup (fun l => S.G l) _

lemma le_Mg (S : Setting M L) {f : Ω → ℝ≥0∞} (hf : Measurable[S.G ⟨L.top, top_mem L⟩] f) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f :=
  hf.mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

/-- Off the revealed event the agent never continues beyond `ℓ̄`: continuing would cost an
infinite expected transfer (Lemma 4 together with the independent randomization). -/
lemma offC_null {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {C : Set Ω} {ℓ s' : Ω → L.Lvl} (hs' : IsStopLevel S.G s') (heq : ∀ ω, ω ∉ C → s' ω = ℓ ω)
    (hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C) (hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0)
    (hΨ : eExp M.P (fun ω => -φ (ℓ ω) ω) ≠ ⊥) :
    M.P {ω | ℓbar ω < s' ω} = 0 := by
  classical
  by_contra hpos
  have hτ := hℓbar.1.1
  set A : Set Ω := {ω | ℓbar ω < s' ω}
  have hAσ := lt_mem_stopSigma hfin hτ hs'
  have h4 := lemma4 hℓbar huniq hprior hφ hninf hs' hAσ (fun ω h => h) hpos
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hs')
  set f : Ω → ℝ≥0∞ := A.indicator (fun ω => (φ (s' ω) ω).toENNReal)
  have hfG : Measurable[S.G ⟨L.top, top_mem L⟩] f :=
    (measurable_ereal_toENNReal.comp (phi_stop_meas_G hφ.1.2.1 hs')).indicator hAG
  have hprod := lintegral_mul_xi S hξ hind (le_Mg S hfG) (1 / 2)
  have hfA : ∫⁻ ω, f ω ∂M.P = ⊤ := by
    rw [lintegral_indicator (S.G.le _ _ hAG)]; exact h4
  rw [hfA, ENNReal.top_mul hhalf] at hprod
  apply hΨ
  unfold eExp
  rw [if_pos]
  refine top_le_iff.1 (hprod ▸ lintegral_mono fun ω => ?_)
  by_cases h : ω ∈ A ∧ 1 / 2 ≤ ξ ω
  · have hl : s' ω = ℓ ω := heq ω (hN ω h.2)
    simp only [f, indicator_of_mem h.1, indicator_of_mem (show ω ∈ {ω | 1 / 2 ≤ ξ ω} from h.2),
      Pi.one_apply, mul_one, neg_neg, hl, le_refl]
  · by_cases hA : ω ∈ A
    · have : ω ∉ {ω | 1 / 2 ≤ ξ ω} := fun h' => h ⟨hA, h'⟩
      simp only [indicator_of_notMem this, mul_zero, zero_le]
    · simp only [f, indicator_of_notMem hA, zero_mul, zero_le]

lemma θ_meas_Mg (S : Setting M L) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] M.θ :=
  (comap_measurable M.θ).mono le_sup_left le_rfl

lemma set_Mg (S : Setting M L) {A : Set Ω} (hA : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A) :
    MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] A :=
  ((Gtop_le_top' S).trans le_sup_right) A hA

lemma realMeas_xi (M : Model Ω) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P.real {ω | ξ ω < c} = c := by
  rw [measureReal_def, xi_lt M hξ hmap hc0 hc1, ENNReal.toReal_ofReal hc0]

/-- Integrating over the revealed event `C` amounts to weighting `A'` by `(1-θ)/2 + θη/2`. -/
lemma int_C (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {A' : Set Ω} (hA' : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) {h : Ω → ℝ}
    (hh : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h)
    (hhi : Integrable h M.P) :
    ∫ ω, (A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2})).indicator h ω ∂M.P =
      ∫ ω, A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hA'Mg := set_Mg S hA'
  have hA'm : MeasurableSet A' := hMg _ hA'Mg
  set h0 : Ω → ℝ := A'.indicator (fun ω => (1 - M.θ ω) * h ω)
  set h1 : Ω → ℝ := A'.indicator (fun ω => M.θ ω * h ω)
  have hh0 : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h0 :=
    (((measurable_const.sub (θ_meas_Mg S)).mul hh)).indicator hA'Mg
  have hh1 : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] h1 :=
    ((θ_meas_Mg S).mul hh).indicator hA'Mg
  have hb0 : ∀ ω, |h0 ω| ≤ |h ω| := fun ω => by
    simp only [h0]; by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, abs_mul]
      rcases M.θ_binary ω with e | e <;> rw [e] <;> norm_num
    · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hb1 : ∀ ω, |h1 ω| ≤ |h ω| := fun ω => by
    simp only [h1]; by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, abs_mul]
      rcases M.θ_binary ω with e | e <;> rw [e] <;> norm_num
    · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hi0 : Integrable h0 M.P := hhi.abs.mono' (hh0.mono hMg le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb0 ω)
  have hi1 : Integrable h1 M.P := hhi.abs.mono' (hh1.mono hMg le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb1 ω)
  have hind01 : ∀ (g : Ω → ℝ) (c : ℝ), Integrable g M.P → (∀ ω, |g ω| ≤ |h ω|) →
      Integrable (fun ω => g ω * {ω | ξ ω < c}.indicator 1 ω) M.P := by
    intro g c hg _
    refine hg.abs.mono' (hg.1.mul ((measurable_one.indicator (hξ measurableSet_Iio)).aestronglyMeasurable))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hω : ω ∈ {ω | ξ ω < c}
    · rw [indicator_of_mem hω]; simp
    · rw [indicator_of_notMem hω]; simp
  have hpt : (A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2})).indicator h =
      fun ω => h0 ω * {ω | ξ ω < 1 / 2}.indicator 1 ω + h1 ω * {ω | ξ ω < η / 2}.indicator 1 ω := by
    funext ω
    simp only [h0, h1, Set.indicator_apply, mem_inter_iff, mem_union, mem_setOf_eq, Pi.one_apply]
    rcases M.θ_binary ω with e | e <;> by_cases hω : ω ∈ A' <;> simp only [e, hω] <;>
      split_ifs <;> norm_num at * <;> linarith
  rw [hpt, integral_add (hind01 h0 _ hi0 hb0) (hind01 h1 _ hi1 hb1),
    integral_mul_xi S hξ hind hh0, integral_mul_xi S hξ hind hh1,
    realMeas_xi M hξ hmap (by norm_num) (by norm_num), realMeas_xi M hξ hmap (by linarith) (by linarith)]
  have hpt2 : (A'.indicator fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω) =
      fun ω => (1 / 2) * h0 ω + (η / 2) * h1 ω := by
    funext ω; simp only [h0, h1]
    by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω]; ring
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_notMem hω]; ring
  rw [hpt2, integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  ring

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma bad_gap (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a < b → m ≤ v.bad a - v.bad b := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set T : Finset (L.Lvl × L.Lvl) := Finset.univ.filter (fun p => p.1 < p.2)
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun p => v.bad p.1 - v.bad p.2) hT
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨v.bad p.1 - v.bad p.2, sub_pos.2 (bad_lt hv hp'), fun a b hab => hmin (a, b) ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩ hT⟩

lemma fin_vals {x y : EReal} {n : ℝ} (h1 : x ≤ (n : EReal)) (h2 : ((-n : ℝ) : EReal) ≤ y)
    (h3 : y ≤ x + (n : EReal)) :
    x = ((x.toReal : ℝ) : EReal) ∧ y = ((y.toReal : ℝ) : EReal) ∧ x.toReal ≤ n ∧ -n ≤ y.toReal ∧
      y.toReal ≤ x.toReal + n := by
  induction x using EReal.rec with
  | bot => exfalso; rw [EReal.bot_add] at h3; exact absurd (h2.trans h3) (by simp)
  | top => exact absurd h1 (by simp)
  | coe x =>
    induction y using EReal.rec with
    | bot => exact absurd h2 (by simp)
    | top => exfalso; exact absurd h3 (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
      rw [EReal.coe_le_coe_iff] at h1 h2
      simp only [EReal.toReal_coe]
      exact ⟨trivial, trivial, h1, h2, h3⟩

lemma J_diff_C (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ1 ℓ2 ℓ1' ℓ2' : Ω → L.Lvl}
    (h1 : Measurable ℓ1) (h2 : Measurable ℓ2) {C : Set Ω}
    (hoff : ∀ᵐ ω ∂M.P, ω ∉ C → ℓ1 ω = ℓ2 ω) (hon1 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓ1 ω = ℓ1' ω)
    (hon2 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓ2 ω = ℓ2' ω) :
    J M w ℓ1 - J M w ℓ2 = ∫ ω, C.indicator (fun ω => rv M w ℓ1' ω - rv M w ℓ2' ω) ω ∂M.P := by
  unfold J
  rw [← integral_sub (integrable_rv M hw h1) (integrable_rv M hw h2)]
  refine integral_congr_ae ?_
  filter_upwards [hoff, hon1, hon2] with ω a b c
  by_cases hω : ω ∈ C
  · simp only [Pi.sub_apply, indicator_of_mem hω, rv, b hω, c hω]
  · simp only [Pi.sub_apply, indicator_of_notMem hω, rv, a hω, sub_self]

lemma measurable_rv_Mg (S : Setting M L) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] ℓ) :
    Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have hθ := θ_meas_Mg S
  exact (hθ.mul (measurable_comp_lvl hℓ hw.1)).add ((hθ.const_sub 1).mul (measurable_comp_lvl hℓ hw.2))

lemma agent_pt {θ η α κ C0 C1 n gs gσ gτ bs bσ i : ℝ} (hθ : θ = 0 ∨ θ = 1) (hαη : η * α = κ)
    (hκ : 0 ≤ κ) (hη1 : η ≤ 1) (hn : 0 ≤ n) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (k1 : gσ - gs ≤ C1) (k2 : gs - gτ ≤ C1) (k3 : bσ - bs ≤ C0)
    (hH : i = 1 ∨ (i = 0 ∧ gσ = gτ)) :
    κ / 2 * (θ * (gs - gτ)) - κ * C1 * i - (C0 + 3 * n) / 2 * 1 ≤
      ((1 - θ) * (1 / 2) + θ * (η / 2)) *
        (α * (θ * gs) + (1 - θ) * bs - (α * (θ * gσ) + (1 - θ) * bσ) - 3 * n) := by
  subst hαη
  have h1 := mul_le_mul_of_nonneg_left k1 hκ
  have h2 := mul_le_mul_of_nonneg_left k2 hκ
  have h3 : η * n ≤ n := mul_le_of_le_one_left hn hη1
  have h4 := mul_nonneg hκ hC1
  rcases hθ with rfl | rfl <;> rcases hH with rfl | ⟨rfl, h⟩
  · linarith
  · linarith
  · linarith
  · rw [h]; linarith

lemma principal_pt {θ η C1 mg gσ gτ bσ bτ j : ℝ} (hθ : θ = 0 ∨ θ = 1) (hη : 0 ≤ η)
    (hC1 : 0 ≤ C1) (k1 : gσ - gτ ≤ C1)
    (hH : (j = 1 - θ ∧ mg ≤ bτ - bσ) ∨ (j = 0 ∧ gσ = gτ ∧ bσ = bτ)) :
    ((1 - θ) * (1 / 2) + θ * (η / 2)) * (θ * gσ + (1 - θ) * bσ - (θ * gτ + (1 - θ) * bτ)) ≤
      η * C1 / 2 * 1 - mg / 2 * j := by
  have h1 := mul_le_mul_of_nonneg_left k1 hη
  have h2 := mul_nonneg hη hC1
  rcases hθ with rfl | rfl <;> rcases hH with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
  · linarith
  · rw [h, h']; linarith
  · linarith
  · rw [h, h']; linarith

lemma weight_int (M : Model Ω) {h : Ω → ℝ} (hhi : Integrable h M.P) (hhm : Measurable h)
    {A' : Set Ω} (hA' : MeasurableSet A') {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Integrable (A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * h ω)) M.P := by
  refine hhi.abs.mono' (((((M.θ_meas.const_sub 1).mul_const (1 / 2)).add
    (M.θ_meas.mul_const (η / 2))).mul hhm).indicator hA').aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : ω ∈ A'
  · rw [indicator_of_mem hω, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases M.θ_binary ω with e | e <;> rw [e] <;> rw [abs_le] <;> constructor <;> linarith
  · rw [indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

lemma neg_le_two {x y : EReal} {n : ℝ} (h1 : ((-n : ℝ) : EReal) ≤ y) (h2 : y ≤ x + (n : EReal)) :
    -x ≤ ((2 * n : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_add] at h2; exact absurd (h1.trans h2) (by simp)
  | top => simp
  | coe x =>
    have := h1.trans h2
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith

/-- The core of the finite-level hard limit: a positive-probability event `A'` above `ℓ̄` on
which the transfer at `s` is bounded contradicts dual robustness. -/
theorem core_contra {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {n δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hA' : ∀ ω ∈ A', ℓbar ω < s ω ∧ φ (s ω) ω ≤ (n : EReal) ∧ ((-n : ℝ) : EReal) ≤ φ (ℓbar ω) ω ∧
      ∀ l : L.Lvl, φ (ℓbar ω) ω ≤ φ l ω + (n : EReal))
    (hq : ∀ B : Set Ω, MeasurableSet[S.G ⟨L.top, top_mem L⟩] B → B ⊆ A' →
      δ * M.P.real B ≤ ∫ ω in B, (1 - M.θ ω) ∂M.P) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set τ := ℓbar with hτdef
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hGMg : ∀ {f : Ω → ℝ}, Measurable[S.G topL] f →
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] f :=
    fun hf => hf.mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hθMg := θ_meas_Mg S
  -- bounds on `v`
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  obtain ⟨C0', hC0'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  set C0 : ℝ := 2 * C0' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC0 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C0 := fun a b => by
    have := hC0' a; have := hC0' b; rw [abs_le] at *; simp only [C0]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨mg, hmg, hgap⟩ := bad_gap hfin M.hv
  -- finite values on `A'`
  set ps : Ω → ℝ := fun ω => (φ (s ω) ω).toReal
  set pt : Ω → ℝ := fun ω => (φ (τ ω) ω).toReal
  have hv' : ∀ ω ∈ A', φ (s ω) ω = ((ps ω : ℝ) : EReal) ∧ φ (τ ω) ω = ((pt ω : ℝ) : EReal) ∧
      ps ω ≤ n ∧ -n ≤ pt ω ∧ pt ω ≤ ps ω + n := fun ω hω =>
    fin_vals (hA' ω hω).2.1 (hA' ω hω).2.2.1 ((hA' ω hω).2.2.2 (s ω))
  have hpsm : Measurable[S.G topL] ps := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hs)
  have hptm : Measurable[S.G topL] pt := measurable_ereal_toReal.comp (phi_stop_meas_G hφ.1.2.1 hτ)
  set ps' : Ω → ℝ := A'.indicator ps
  have hps'm : Measurable[S.G topL] ps' := hpsm.indicator hA'G
  have hps'b : ∀ ω, |ps' ω| ≤ 2 * n := fun ω => by
    by_cases hω : ω ∈ A'
    · simp only [ps', indicator_of_mem hω]; obtain ⟨_, _, h1, h2, h3⟩ := hv' ω hω
      rw [abs_le]; constructor <;> linarith
    · simp only [ps', indicator_of_notMem hω, abs_zero]; linarith
  have hps'I : Integrable ps' M.P := (integrable_const (2 * n)).mono'
    (hps'm.mono hGm le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hps'b ω)
  -- the gain `g1` of continuing to `s` in the good state
  have hsm := measurable_stop hs
  have hτm := measurable_stop hτ
  set g1 : ℝ := ∫ ω, A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) ω ∂M.P
  have hg1 : 0 < g1 := by
    have hnn : 0 ≤ᵐ[M.P] A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      ae_of_all _ fun ω => by
        by_cases hω : ω ∈ A'
        · simp only [Pi.zero_apply, indicator_of_mem hω]
          exact mul_nonneg (θ_nonneg M ω) (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))
        · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hmeas : Measurable (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      M.θ_meas.mul ((measurable_comp_lvl hsm hvW.1).sub (measurable_comp_lvl hτm hvW.1))
    have hint : Integrable (A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω)))) M.P := by
      refine ((integrable_const C1).mono' (hmeas.indicator hA'm).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_))
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ A'
      · rw [indicator_of_mem hω, abs_mul, abs_of_nonneg (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))]
        calc |M.θ ω| * _ ≤ 1 * C1 := mul_le_mul (θ_abs_le M ω) (hC1 _ _)
              (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le)) zero_le_one
          _ = C1 := one_mul _
      · rw [indicator_of_notMem hω, abs_zero]; exact hC1pos.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    have hA'top : MeasurableSet[Filtration.top' S.G] A' := Gtop_le_top' S _ hA'G
    have hgood := pos_good (S := S) hp0 hA'top hA'pos
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hgood) (measure_mono fun ω hω => ?_)
    obtain ⟨hωA, hθ⟩ := hω
    simp only [Function.mem_support, indicator_of_mem hωA, mem_setOf_eq.mp hθ, one_mul]
    exact (sub_pos.2 (good_lt M.hv (hA' ω hωA).1)).ne'
  -- the constants of the construction
  set κ : ℝ := (C0 + 6 * n + 2) / g1
  have hκ : 0 < κ := div_pos (by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith) hg1
  have hκg : κ * g1 = C0 + 6 * n + 2 := div_mul_cancel₀ _ hg1.ne'
  set p0 : ℝ := 1 / (κ * C1)
  have hp0pos : 0 < p0 := div_pos one_pos (mul_pos hκ hC1pos)
  set η : ℝ := min 1 (min κ (mg * δ * p0 / (C1 + 1)))
  have hηpos : 0 < η := lt_min one_pos (lt_min hκ (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηκ : η ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hηC : η * C1 < mg * δ * p0 := by
    have h1 : η ≤ mg * δ * p0 / (C1 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < mg * δ * p0 := by positivity
    calc η * C1 ≤ mg * δ * p0 / (C1 + 1) * C1 := mul_le_mul_of_nonneg_right h1 hC1pos.le
      _ < mg * δ * p0 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set α : ℝ := κ / η
  have hα : 1 ≤ α := by rw [le_div_iff₀ hηpos]; linarith
  have hαη : α * η = κ := div_mul_cancel₀ _ hηpos.ne'
  set u : StatePayoff := M.v.comp (kink α)
  have hu : u ∈ AgentPrefs M.v := kink_mem hα
  have huW : ContW L u := contW_of_prefs L M.hv hu
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω =
      α * (M.θ ω * M.v.good (ℓ ω)) + (1 - M.θ ω) * M.v.bad (ℓ ω) :=
    fun ℓ ω => rv_kink M.hv hα M rfl ℓ ω
  clear_value u α
  -- the randomization and the revealed event
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  set C : Set Ω := A' ∩ ({ω | M.θ ω = 0 ∧ ξ ω < 1 / 2} ∪ {ω | M.θ ω = 1 ∧ ξ ω < η / 2}) with hCdef
  have hCm : MeasurableSet C := hA'm.inter
    (((M.θ_meas (measurableSet_singleton 0)).inter (hξm measurableSet_Iio)).union
      ((M.θ_meas (measurableSet_singleton 1)).inter (hξm measurableSet_Iio)))
  have hCA : C ⊆ A' := inter_subset_left
  have hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C := by
    rintro ω hω ⟨_, h | h⟩
    · linarith [h.2]
    · linarith [h.2]
  have hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0 := by
    rw [xi_ge M hξm hmap (by norm_num) (by norm_num)]; norm_num
  set F : Learning S := revealL S hfin hτ hCm
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hsF : IsStopLevel F.F s := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hs i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  -- the agent's largest optimal level
  obtain ⟨hL, hout⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓs := lstar S F u φ with hℓs
  have hℓF := hL.1.1
  obtain ⟨⟨s', hs'G, hs'eq⟩, ⟨s'', hs''G, hs''eq⟩, hminG⟩ := reveal_decomp S hfin hτ hCm hℓF
  -- optimality of `τ` on the principal's information
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] τ := dualRobust_noInfo_lstar S τ hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u τ : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u τ := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (τ ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1
  have hge : ∀ᵐ ω ∂M.P, τ ω ≤ ℓs ω :=
    ge_of_lstar huW hL hτF hmeasF hτI hτf (hGopt _ hminG)
  -- `Ψ(τ)` is finite
  have hτc : ∀ᵐ ω ∂M.P, -φ (τ ω) ω = ((-(pt ω) : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hΨτ : eExp M.P (fun ω => -φ (τ ω) ω) = ((∫ ω, -(pt ω) ∂M.P : ℝ) : EReal) :=
    eExp_eq_coe_of_ae M.P hτI.neg hτc
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    have h1 := hL.1.2 τ hτF
    rw [agentObj_eq F huW hτF (hmeasF _ hτF), agentObj_eq F huW hℓF (hmeasF _ hℓF), hbot,
      EReal.add_bot, hΨτ, ← EReal.coe_add] at h1
    exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))
  -- off `C` the agent stops at `τ`
  have hP0 : M.P {ω | τ ω < s' ω} = 0 :=
    offC_null hℓbar huniq hp0 hfin hφ hninf hξm hind hs'G hs'eq hN hhalf hΨℓ
  have hoff : ∀ᵐ ω ∂M.P, ω ∉ C → ℓs ω = τ ω := by
    rw [measure_eq_zero_iff_ae_notMem] at hP0
    filter_upwards [hP0, hge] with ω h1 h2 hω
    have := hs'eq ω hω
    simp only [mem_setOf_eq, not_lt] at h1
    exact le_antisymm (this ▸ h1) h2
  -- on `C` the agent stops at `σ = max s'' τ`
  set σ : Ω → L.Lvl := fun ω => max (s'' ω) (τ ω)
  have hσG : IsStopLevel S.G σ := isStopLevel_max hs''G hτ
  have hσm := measurable_stop hσG
  have hon : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = σ ω := by
    filter_upwards [hge] with ω h hω
    have := hs''eq ω hω
    simp only [σ]; rw [this, max_eq_left (this ▸ h)]
  have hσge : ∀ ω, τ ω ≤ σ ω := fun ω => le_max_right _ _
  set H : Set Ω := {ω | τ ω < σ ω}
  have hHG : MeasurableSet[S.G topL] H := measurableSet_lt (measurable_stop_G hτ) (measurable_stop_G hσG)
  have hAH : MeasurableSet (A' ∩ H) := hA'm.inter (hGm _ hHG)
  have hℓm := measurable_stop hℓF
  have hC0n : 0 ≤ C0 := by simp only [C0]; have := (abs_nonneg _).trans (hC0' topL); linarith
  have hsMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] s :=
    (measurable_stop_G hs).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hτMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] τ :=
    (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  have hσMg : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] σ :=
    (measurable_stop_G hσG).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  -- the agent's deviation: continue to `s` on `C`
  set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then s ω else τ ω
  have hP1F : IsStopLevel F.F P1 := by
    refine isStopLevel_iff.2 fun l => ?_
    show RevealSet S τ C l {ω | P1 ω ≤ l}
    refine ⟨{ω | s ω ≤ l}, {ω | τ ω ≤ l}, measurableSet_stop_le hs l, measurableSet_stop_le hτ l,
      fun ω => ?_⟩
    simp only [mem_setOf_eq, P1]
    by_cases hc : ω ∈ C
    · have hlt := (hA' ω (hCA hc)).1
      rw [if_pos hc]
      by_cases ht : τ ω ≤ l
      · tauto
      · constructor
        · intro h; exact absurd (hlt.le.trans h) ht
        · rintro (⟨⟨_, h⟩, _⟩ | ⟨_, h⟩) <;> exact absurd h ht
    · rw [if_neg hc]; tauto
  have hopt := hL.1.2 P1 hP1F
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓF (hmeasF _ hℓF)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
  set b : ℝ := ∫ ω, Cᶜ.indicator (fun ω => -(pt ω)) ω ∂M.P
  have hb : eExp M.P (Cᶜ.indicator (Φ τ)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hCm.compl
  have e1 : C.indicator (Φ P1) = C.indicator (Φ s) := by
    funext ω; by_cases h : ω ∈ C
    · simp only [indicator_of_mem h, Φ, P1, if_pos h]
    · simp only [indicator_of_notMem h]
  have e2 : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ τ) := by
    funext ω; by_cases h : ω ∈ Cᶜ
    · simp only [indicator_of_mem h, Φ, P1, if_neg (show ω ∉ C from h)]
    · simp only [indicator_of_notMem h]
  set x : ℝ := ∫ ω, C.indicator (fun ω => -ps' ω) ω ∂M.P
  have hx : eExp M.P (C.indicator (Φ s)) = (x : EReal) := by
    refine eExp_eq_coe_of_ae M.P (hps'I.neg.indicator hCm) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, ps', indicator_of_mem (hCA h)]
      rw [(hv' ω (hCA h)).1, EReal.coe_neg]
    · rw [indicator_of_notMem h, indicator_of_notMem h, EReal.coe_zero]
  set y : ℝ := ∫ ω, C.indicator (fun _ => 2 * n) ω ∂M.P
  have hy : eExp M.P (C.indicator (Φ ℓs)) ≤ (y : EReal) := by
    rw [← eExp_indicator_coe M.P (integrable_const (2 * n)) (X := fun _ => ((2 * n : ℝ) : EReal))
      (ae_of_all _ fun _ => rfl) hCm]
    refine eExp_mono_ae M.P ?_
    filter_upwards [hon] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ]; rw [hω h]
      exact neg_le_two (hA' ω (hCA h)).2.2.1 ((hA' ω (hCA h)).2.2.2 (σ ω))
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hz : eExp M.P (Cᶜ.indicator (Φ ℓs)) = (b : EReal) := by
    rw [← hb]; refine eExp_congr_ae M.P ?_
    filter_upwards [hoff] with ω hω
    by_cases h : ω ∈ Cᶜ
    · rw [indicator_of_mem h, indicator_of_mem h]; simp only [Φ]; rw [hω h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [eExp_split M.P (Φ P1) hCm, e1, e2, hx, hb, eExp_split M.P (Φ ℓs) hCm, hz] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((x : EReal) + (b : EReal)) ≤
      ((J M u ℓs : ℝ) : EReal) + ((y : EReal) + (b : EReal)) :=
    hopt.trans (add_le_add le_rfl (add_le_add hy le_rfl))
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJu := J_diff_C M huW (measurable_stop hP1F) hℓm (ℓ1' := s) (ℓ2' := σ) (C := C)
    (by filter_upwards [hoff] with ω h hc; simp only [P1, if_neg hc]; exact (h hc).symm)
    (ae_of_all _ fun ω hc => by simp only [P1, if_pos hc]) hon
  set hfun : Ω → ℝ := fun ω => rv M u s ω - rv M u σ ω - 3 * n
  have hhi : Integrable hfun M.P :=
    ((integrable_rv M huW hsm).sub (integrable_rv M huW hσm)).sub (integrable_const (3 * n))
  have hagent : ∫ ω, C.indicator hfun ω ∂M.P ≤ 0 := by
    have hI1 : Integrable (C.indicator (fun ω => rv M u s ω - rv M u σ ω)) M.P :=
      ((integrable_rv M huW hsm).sub (integrable_rv M huW hσm)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -ps' ω)) M.P := hps'I.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun _ : Ω => 2 * n)) M.P := (integrable_const _).indicator hCm
    have hle : ∀ ω, C.indicator hfun ω ≤ C.indicator (fun ω => rv M u s ω - rv M u σ ω) ω +
        C.indicator (fun ω => -ps' ω) ω - C.indicator (fun _ => 2 * n) ω := by
      intro ω; by_cases h : ω ∈ C
      · simp only [indicator_of_mem h, hfun, ps', indicator_of_mem (hCA h)]
        linarith [(hv' ω (hCA h)).2.2.1]
      · simp only [indicator_of_notMem h]; norm_num
    calc ∫ ω, C.indicator hfun ω ∂M.P ≤ ∫ ω, (C.indicator (fun ω => rv M u s ω - rv M u σ ω) ω +
          C.indicator (fun ω => -ps' ω) ω - C.indicator (fun _ => 2 * n) ω) ∂M.P :=
          integral_mono (hhi.indicator hCm) ((hI1.add hI2).sub hI3) hle
      _ = (J M u P1 - J M u ℓs) + x - y := by
          have e1 := integral_sub (hI1.add hI2) hI3
          have e2 := integral_add hI1 hI2
          simp only [Pi.add_apply, Pi.sub_apply] at e1 e2
          rw [e1, e2, hJu]
      _ ≤ 0 := by linarith
  have hhm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] hfun :=
    ((measurable_rv_Mg S huW hsMg).sub (measurable_rv_Mg S huW hσMg)).sub_const (3 * n)
  have hIC := int_C S hξm hmap hind hA'G hηpos.le hη1 hhm hhi
  rw [← hCdef] at hIC
  rw [hIC] at hagent
  -- lower bound on the agent's gain
  set f1 : Ω → ℝ := A'.indicator (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω)))
  set f2 : Ω → ℝ := (A' ∩ H).indicator 1
  set f3 : Ω → ℝ := A'.indicator 1
  have hf1I : Integrable f1 M.P := by
    have hmeas : Measurable (fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (τ ω))) :=
      M.θ_meas.mul ((measurable_comp_lvl hsm hvW.1).sub (measurable_comp_lvl hτm hvW.1))
    refine ((integrable_const C1).mono' (hmeas.indicator hA'm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_))
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A'
    · simp only [f1, indicator_of_mem hω]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le))]
      calc |M.θ ω| * _ ≤ 1 * C1 := mul_le_mul (θ_abs_le M ω) (hC1 _ _)
            (sub_nonneg.2 (good_le M.hv (hA' ω hω).1.le)) zero_le_one
        _ = C1 := one_mul _
    · simp only [f1, indicator_of_notMem hω, abs_zero]; exact hC1pos.le
  have hf2I : Integrable f2 M.P := (integrable_const (1 : ℝ)).indicator hAH
  have hf3I : Integrable f3 M.P := (integrable_const (1 : ℝ)).indicator hA'm
  have hσH : ∀ ω, ω ∉ H → σ ω = τ ω := fun ω h => le_antisymm (not_lt.1 h) (hσge ω)
  have hαη' : η * α = κ := by rw [mul_comm]; exact hαη
  have hlow : ∀ ω, (κ / 2) * f1 ω - κ * C1 * f2 ω - (C0 + 3 * n) / 2 * f3 ω ≤
      A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω) ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · simp only [f1, f3, indicator_of_mem hA, hfun, hrvu, Pi.one_apply]
      refine agent_pt (M.θ_binary ω) hαη' hκ.le hη1 hn hC0n hC1pos.le (hC1 _ _) (hC1 _ _) (hC0 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl (by simp only [f2, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩), Pi.one_apply])
      · refine Or.inr ⟨by simp only [f2, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)], ?_⟩
        rw [hσH ω hH]
    · simp only [f1, f2, f3, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hlowI : ∫ ω, ((κ / 2) * f1 ω - κ * C1 * f2 ω - (C0 + 3 * n) / 2 * f3 ω) ∂M.P =
      (κ / 2) * g1 - κ * C1 * M.P.real (A' ∩ H) - (C0 + 3 * n) / 2 * M.P.real A' := by
    have e1 := integral_sub ((hf1I.const_mul (κ / 2)).sub (hf2I.const_mul (κ * C1)))
      (hf3I.const_mul ((C0 + 3 * n) / 2))
    have e2 := integral_sub (hf1I.const_mul (κ / 2)) (hf2I.const_mul (κ * C1))
    simp only [Pi.sub_apply] at e1 e2
    have i2 : ∫ ω, f2 ω ∂M.P = M.P.real (A' ∩ H) := integral_indicator_one hAH
    have i3 : ∫ ω, f3 ω ∂M.P = M.P.real A' := integral_indicator_one hA'm
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, i2, i3]
  have hwI : Integrable (A'.indicator
      (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * hfun ω)) M.P := by
    exact weight_int M hhi (hhm.mono hMg le_rfl) hA'm hηpos.le hη1
  have hag2 := (integral_mono (((hf1I.const_mul _).sub (hf2I.const_mul _)).sub (hf3I.const_mul _))
    hwI hlow).trans hagent
  simp only [Pi.sub_apply] at hag2
  rw [hlowI] at hag2
  have hPA : M.P.real A' ≤ 1 := measureReal_le_one
  have hc3 : (C0 + 3 * n) / 2 * M.P.real A' ≤ (C0 + 3 * n) / 2 :=
    mul_le_of_le_one_right (by positivity) hPA
  have hkg : κ / 2 * g1 = (C0 + 6 * n + 2) / 2 := by rw [div_mul_eq_mul_div, hκg]
  have hPH : 1 ≤ κ * C1 * M.P.real (A' ∩ H) := by linarith
  have hp0le : p0 ≤ M.P.real (A' ∩ H) := by
    rw [div_le_iff₀ (mul_pos hκ hC1pos)]; linarith
  -- the principal's loss
  set gfun : Ω → ℝ := fun ω => rv M M.v σ ω - rv M M.v τ ω
  have hJv := J_diff_C M hvW hℓm hτm (ℓ1' := σ) (ℓ2' := τ) (C := C) hoff hon
    (ae_of_all _ fun _ _ => rfl)
  have hgi : Integrable gfun M.P := (integrable_rv M hvW hσm).sub (integrable_rv M hvW hτm)
  have hgm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] gfun :=
    (measurable_rv_Mg S hvW hσMg).sub (measurable_rv_Mg S hvW hτMg)
  have hIC2 := int_C S hξm hmap hind hA'G hηpos.le hη1 hgm hgi
  rw [← hCdef] at hIC2
  rw [hIC2] at hJv
  set f4 : Ω → ℝ := (A' ∩ H).indicator (fun ω => 1 - M.θ ω)
  have hf4I : Integrable f4 M.P := (integrable_const (1 : ℝ)).sub
    (Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)) |>.indicator hAH
  have hup : ∀ ω, A'.indicator (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * gfun ω) ω ≤
      (η * C1 / 2) * f3 ω - (mg / 2) * f4 ω := by
    intro ω
    by_cases hA : ω ∈ A'
    · simp only [f3, indicator_of_mem hA, gfun, rv, StatePayoff.ind, Pi.one_apply]
      refine principal_pt (M.θ_binary ω) hηpos.le hC1pos.le (hC1 _ _) ?_
      by_cases hH : ω ∈ H
      · exact Or.inl ⟨by simp only [f4, indicator_of_mem (show ω ∈ A' ∩ H from ⟨hA, hH⟩)],
          hgap (τ ω) (σ ω) hH⟩
      · exact Or.inr ⟨by simp only [f4, indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hH h.2)],
          by rw [hσH ω hH], by rw [hσH ω hH]⟩
    · simp only [f3, f4, indicator_of_notMem hA,
        indicator_of_notMem (show ω ∉ A' ∩ H from fun h => hA h.1)]
      norm_num
  have hwI2 : Integrable (A'.indicator
      (fun ω => ((1 - M.θ ω) * (1 / 2) + M.θ ω * (η / 2)) * gfun ω)) M.P := by
    exact weight_int M hgi (hgm.mono hMg le_rfl) hA'm hηpos.le hη1
  have hup2 := integral_mono hwI2 ((hf3I.const_mul _).sub (hf4I.const_mul _)) hup
  have e3 := integral_sub (hf3I.const_mul (η * C1 / 2)) (hf4I.const_mul (mg / 2))
  simp only [Pi.sub_apply] at hup2 e3
  have i3' : ∫ ω, f3 ω ∂M.P = M.P.real A' := integral_indicator_one hA'm
  have i4 : ∫ ω, f4 ω ∂M.P = ∫ ω in A' ∩ H, (1 - M.θ ω) ∂M.P := integral_indicator hAH
  rw [e3, integral_const_mul, integral_const_mul, i3', i4] at hup2
  have hqH := hq (A' ∩ H) (hA'G.inter hHG) inter_subset_left
  have hpv := payVal_le_outcome_of_solvesD hℓbar hφ F hu
  rw [hout, payVal_eq M hτ hvW, payVal_eq M hℓF hvW] at hpv
  have m1 : (mg / 2) * (δ * M.P.real (A' ∩ H)) ≤ (mg / 2) * ∫ ω in A' ∩ H, (1 - M.θ ω) ∂M.P :=
    mul_le_mul_of_nonneg_left hqH (by positivity)
  have m2 : (mg / 2) * δ * p0 ≤ (mg / 2) * δ * M.P.real (A' ∩ H) :=
    mul_le_mul_of_nonneg_left hp0le (by positivity)
  have m3 : η * C1 / 2 * M.P.real A' ≤ η * C1 / 2 :=
    mul_le_of_le_one_right (by positivity) hPA
  linarith

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- Unless `ℓ̄` is a.s. the largest level, a dually-robust mechanism has a finite transfer at `ℓ̄`. -/
lemma fin_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩) :
    ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
  classical
  have hu : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) _ hu
  have hGe := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ _ hu ℓG hLG
  have hGm : IsStopLevel S.G ℓG := hLG.1.1
  have htopG : ∀ᵐ ω ∂M.P, φ (ℓG ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓG ω) ω = ⊤} :=
      phi_stop_measurable hφ.1.2.1 (noInfo S) hGm (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓG ω) ω = ⊤} ≠ 0 := by
      intro h0; apply hcon; rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simpa only [mem_setOf_eq, ne_eq, not_not] using hω
    have hbot : agentObj S (noInfo S) (M.v.comp (kink 1)) φ ℓG = ⊥ := by
      unfold agentObj
      refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
      simp only [mem_setOf_eq] at hω
      rw [hω]; exact EReal.sub_top _
    set cT : Ω → L.Lvl := fun _ => ⟨L.top, top_mem L⟩
    have hcT : IsStopLevel (noInfo S).F cT := isStopLevel_const _ _
    have hopt : IsOpt S (noInfo S) (M.v.comp (kink 1)) φ cT :=
      ⟨hcT, fun ℓ' hℓ' => (hLG.1.2 ℓ' hℓ').trans (by rw [hbot]; exact bot_le)⟩
    apply hnt
    filter_upwards [hLG.2 cT hopt, hGe] with ω h1 h2
    rw [← h2]
    exact le_antisymm (show ℓG ω ≤ ⟨L.top, top_mem L⟩ from le_top' (ℓG ω)) h1
  filter_upwards [htopG, hGe, hninf ℓbar hℓbar.1.1] with ω h1 h2 h3
  exact ⟨h2 ▸ h1, h3⟩

lemma add_const_measurable {m : MeasurableSpace Ω} {f : Ω → EReal} (hf : Measurable[m] f) (c : ℝ) :
    Measurable[m] (fun ω => f ω + (c : EReal)) :=
  (Monotone.measurable (fun a b h => add_le_add h le_rfl) : Measurable (fun x : EReal => x + c)).comp hf

/-- **The hard limit at `G`-stopping levels, finite technology space.** -/
theorem limit_G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ℓbar ω < s ω → φ (s ω) ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_cases hnt : ∀ᵐ ω ∂M.P, ℓbar ω = topL
  · filter_upwards [hnt] with ω h hlt
    rw [h] at hlt
    exact absurd hlt (not_lt.2 (le_top' (s ω)))
  have hτf := fin_bar hℓbar huniq hφ hninf hnt
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hℓbar.1.1⟩)
  by_contra hcon
  set B : Set Ω := {ω | ℓbar ω < s ω ∧ φ (s ω) ω ≠ ⊤}
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, _root_.not_imp] at hω
    exact hω
  have hτG := measurable_stop_G hℓbar.1.1
  have hsG := measurable_stop_G hs
  have hφs := phi_stop_meas_G hφ.1.2.1 hs
  have hφτ := phi_stop_meas_G hφ.1.2.1 hℓbar.1.1
  have hφl : ∀ l : L.Lvl, Measurable[S.G topL] (fun ω => φ l ω) := fun l =>
    phi_stop_meas_G hφ.1.2.1 (isStopLevel_const S.G l)
  set q : Ω → ℝ := M.P[M.θ | S.G topL]
  have hqm : Measurable[S.G topL] q := stronglyMeasurable_condExp.measurable
  have hθI : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hGle : S.G topL ≤ m0 := S.G.le topL
  have hsetq : ∀ E : Set Ω, MeasurableSet[S.G topL] E →
      ∫ ω in E, (1 - M.θ ω) ∂M.P = ∫ ω in E, (1 - q ω) ∂M.P := by
    intro E hE
    rw [integral_sub (integrable_const _) hθI.integrableOn,
      integral_sub (integrable_const _) integrable_condExp.integrableOn,
      setIntegral_condExp hGle hθI hE]
  -- the posterior of the good state stays below one
  have hq1 : ∀ᵐ ω ∂M.P, q ω < 1 := by
    set E : Set Ω := {ω | 1 ≤ q ω}
    have hE : MeasurableSet[S.G topL] E := measurableSet_le measurable_const hqm
    by_contra hc
    have hEpos : M.P E ≠ 0 := by
      intro h0; apply hc; rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simp only [mem_setOf_eq, not_lt] at hω ⊢; exact hω
    have h1 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hE) hEpos
    have hle : ∫ ω in E, (1 - q ω) ∂M.P ≤ 0 :=
      setIntegral_nonpos (hGle _ hE) (fun ω hω => by simp only [E, mem_setOf_eq] at hω; linarith)
    have hge : 0 < ∫ ω in E, (1 - M.θ ω) ∂M.P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun ω => sub_nonneg.2 (θ_le_one M ω)) ((integrable_const 1).sub hθI).integrableOn]
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 h1) (measure_mono fun ω hω => ⟨?_, hω.1⟩)
      have : M.θ ω = 0 := hω.2
      simp [Function.mem_support, this]
    rw [hsetq E hE] at hge
    linarith
  -- a positive-probability event with bounded transfers and posterior bounded away from one
  set A : ℕ → Set Ω := fun k => B ∩ {ω | φ (s ω) ω ≤ (((k : ℝ)) : EReal)} ∩
    {ω | ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω} ∩
    (⋂ l : L.Lvl, {ω | φ (ℓbar ω) ω ≤ φ l ω + (((k : ℝ)) : EReal)}) ∩
    {ω | q ω ≤ 1 - 1 / ((k : ℝ) + 1)}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    refine (((((measurableSet_lt hτG hsG).inter (hφs (measurableSet_singleton ⊤).compl)).inter
      (measurableSet_le hφs measurable_const)).inter (measurableSet_le measurable_const hφτ)).inter
      (MeasurableSet.iInter fun l => measurableSet_le hφτ (add_const_measurable (hφl l) _))).inter
      (measurableSet_le hqm measurable_const)
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ k, ω ∈ A k := by
    have hl : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
      ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
    filter_upwards [hτf, hl, hq1] with ω hτ hl hq hB
    obtain ⟨hlt, hst⟩ := hB
    set a := (φ (s ω) ω).toReal
    set t := (φ (ℓbar ω) ω).toReal
    obtain ⟨k, hk⟩ := exists_nat_ge (|a| + |t| + ∑ l : L.Lvl, |t - (φ l ω).toReal| + 1 / (1 - q ω))
    have h1q : 0 < 1 - q ω := by linarith
    have hS : 0 ≤ ∑ l : L.Lvl, |t - (φ l ω).toReal| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdq : 0 ≤ 1 / (1 - q ω) := by positivity
    have ha := le_abs_self a
    have ht := neg_abs_le t
    have hτe : φ (ℓbar ω) ω = (t : EReal) := (EReal.coe_toReal hτ.1 hτ.2).symm
    refine ⟨k, ⟨⟨⟨⟨⟨hlt, hst⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · show φ (s ω) ω ≤ (((k : ℝ)) : EReal)
      refine (EReal.le_coe_toReal hst).trans ?_
      rw [EReal.coe_le_coe_iff]; linarith [abs_nonneg t]
    · show ((-(k : ℝ) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
      rw [hτe, EReal.coe_le_coe_iff]; linarith [abs_nonneg a]
    · refine mem_iInter.2 fun l => ?_
      show φ (ℓbar ω) ω ≤ φ l ω + (((k : ℝ)) : EReal)
      by_cases htl : φ l ω = ⊤
      · rw [htl, EReal.top_add_coe]; exact le_top
      · rw [hτe, ← EReal.coe_toReal htl (hl l), ← EReal.coe_add, EReal.coe_le_coe_iff]
        have h1 := Finset.single_le_sum (f := fun l : L.Lvl => |t - (φ l ω).toReal|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ l)
        have h2 := le_abs_self (t - (φ l ω).toReal)
        linarith [abs_nonneg a, abs_nonneg t]
    · show q ω ≤ 1 - 1 / ((k : ℝ) + 1)
      have hk1 : 1 / (1 - q ω) ≤ k := by linarith [abs_nonneg a, abs_nonneg t]
      rw [div_le_iff₀ h1q] at hk1
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : 1 / ((k : ℝ) + 1) ≤ 1 - q ω := by
        rw [div_le_iff₀ hk0]; nlinarith
      linarith
  have hex : ∃ k, M.P (A k) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hBpos
    have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hall
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hAsub) hU)
    by_cases h : ∃ k, ω ∈ A k
    · exact Or.inr (mem_iUnion.2 h)
    · exact Or.inl fun h' => h (h' hω)
  obtain ⟨k, hk⟩ := hex
  refine core_contra hℓbar huniq hp0 hfin hφ hninf hs hτI hτf (hAG k) hk (n := (k : ℝ))
    (δ := 1 / ((k : ℝ) + 1)) (Nat.cast_nonneg k) (by positivity) ?_ ?_
  · intro ω hω
    obtain ⟨⟨⟨⟨⟨hlt, _⟩, h1⟩, h2⟩, h3⟩, _⟩ := hω
    exact ⟨hlt, h1, h2, fun l => mem_iInter.1 h3 l⟩
  · intro B' hB' hsub
    rw [hsetq B' hB']
    have h := setIntegral_mono_on (integrable_const (1 / ((k : ℝ) + 1))).integrableOn
      ((integrable_const 1).sub integrable_condExp).integrableOn (hGle _ hB')
      (fun ω hω => by
        have := (hsub hω).2
        simp only [mem_setOf_eq] at this
        show 1 / ((k : ℝ) + 1) ≤ 1 - q ω
        linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

/-- **Corollary 1 for a finite technology space**: pathwise hard limit, and the agent never
develops past `ℓ̄`. -/
theorem corollary1_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) :
    (∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
      ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
        ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
    refine ae_all_iff.2 fun l => ?_
    have hsl := isStopLevel_max hℓbar.1.1 (isStopLevel_const S.G l)
    filter_upwards [limit_G hℓbar huniq hp0 hp1 hfin hφ hninf hsl] with ω h hlt
    have e : max (ℓbar ω) l = l := max_eq_right hlt.le
    rw [e] at h
    exact h hlt
  refine ⟨hpath, fun F u hu => ?_⟩
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  by_cases hnt : ∀ᵐ ω ∂M.P, ℓbar ω = topL
  · filter_upwards [hnt] with ω h
    rw [h]; exact le_top' _
  have hτf := fin_bar hℓbar huniq hφ hninf hnt
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hℓbar.1.1⟩)
  by_contra hcon
  set ℓs := lstar S F u φ
  set B : Set Ω := {ω | ℓbar ω < ℓs ω}
  have hBm : MeasurableSet B := measurableSet_lt (measurable_stop hℓbar.1.1) (measurable_stop hL.1.1)
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, not_le] at hω ⊢; exact hω
  have hbot : agentObj S F u φ ℓs = ⊥ := by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hBm hBpos ?_
    filter_upwards [hpath] with ω h hω
    rw [h _ hω]; exact EReal.sub_top _
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar.1.1 i)
  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hne : agentObj S F u φ ℓbar ≠ ⊥ := by
    rw [agentObj_eq F (contW_of_prefs L M.hv hu) hτF (phi_stop_measurable hφ.1.2.1 F hτF),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have h := hL.1.2 ℓbar hτF
  rw [hbot] at h
  exact hne (le_bot_iff.1 h)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma J_le_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) : J M M.v t ≤ J M M.v ℓbar := by
  have hvW := contW_of_principal L M.hv
  have h := hℓbar.1.2 t ht
  rwa [payVal_eq M ht hvW, payVal_eq M hℓbar.1.1 hvW] at h

lemma eq_bar_of_opt {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {t : Ω → L.Lvl} (ht : IsStopLevel S.G t)
    (hJ : J M M.v ℓbar ≤ J M M.v t) : t =ᵐ[M.P] ℓbar := by
  have hvW := contW_of_principal L M.hv
  refine huniq t ℓbar ⟨ht, fun ℓ' hℓ' => ?_⟩ hℓbar.1
  rw [payVal_eq M hℓ' hvW, payVal_eq M ht hvW]
  exact (J_le_bar hℓbar hℓ').trans hJ

lemma isMin_or_cover (hfin : L.carrier.Finite) (l : L.Lvl) :
    IsMin l ∨ ∃ j < l, Set.Ioo j l = ∅ := by
  haveI : Finite L.Lvl := hfin.to_subtype
  by_cases h : IsMin l
  · exact Or.inl h
  · right
    rw [not_isMin_iff] at h
    obtain ⟨j, hj, hmax⟩ := (Set.toFinite {x : L.Lvl | x < l}).exists_maximal h
    refine ⟨j, hj, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
    exact absurd (hmax hx.2 hx.1.le) (not_le.2 hx.1)

lemma lt_linf (hfin : L.carrier.Finite) {ℓs : ℕ → Ω → L.Lvl} {x : L.Lvl} {ω : Ω}
    (h : ∀ m, x < ℓs m ω) : x < linf ℓs ω := by
  rcases isMax_or_cover hfin x with hx | ⟨j, hj, hIoo⟩
  · exact absurd (hx (h 0).le) (not_le.2 (h 0))
  · have hjle : ∀ m, j ≤ ℓs m ω := fun m => by
      by_contra hc
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) (ℓs m ω) ⟨h m, not_le.1 hc⟩
    refine lt_of_lt_of_le hj ?_
    rw [lvl_le_iff, linf_val]
    exact le_ciInf fun m => (lvl_le_iff _ _).1 (hjle m)

lemma lsup_lt (hfin : L.carrier.Finite) {ℓs : ℕ → Ω → L.Lvl} {x : L.Lvl} {ω : Ω}
    (h : ∀ m, ℓs m ω < x) : lsup ℓs ω < x := by
  rcases isMin_or_cover hfin x with hx | ⟨j, hj, hIoo⟩
  · exact absurd (hx (h 0).le) (not_le.2 (h 0))
  · have hjle : ∀ m, ℓs m ω ≤ j := fun m => by
      by_contra hc
      exact (Set.eq_empty_iff_forall_notMem.1 hIoo) (ℓs m ω) ⟨not_le.1 hc, h m⟩
    refine lt_of_le_of_lt ?_ hj
    rw [lvl_le_iff, lsup_val]
    exact ciSup_le fun m => (lvl_le_iff _ _).1 (hjle m)

/-- Running minimum `min (ℓs m, …, ℓs (m+n))`. -/
noncomputable def rmin (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => min (rmin ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmin_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmin ℓs m (n + 1) ω = min (rmin ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmin_anti (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Antitone fun n => rmin ℓs m n ω :=
  antitone_nat_of_succ_le fun n => by rw [rmin_succ]; exact min_le_left _ _

lemma rmin_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → rmin ℓs m n ω ≤ ℓs (m + k) ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmin_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (min_le_left _ _) (ih k (Nat.lt_succ_iff.mp h))
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact min_le_right _ _

lemma le_rmin (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → x ≤ ℓs (m + k) ω) → x ≤ rmin ℓs m n ω := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmin_succ]
    exact le_min (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmin_stop {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, IsStopLevel F (ℓs n))
    (m : ℕ) : ∀ n, IsStopLevel F (rmin ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact isStopLevel_min ih (h _)

lemma rmax_stop {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, IsStopLevel F (ℓs n))
    (m : ℕ) : ∀ n, IsStopLevel F (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact isStopLevel_max ih (h _)

lemma half_lim : Tendsto (fun m : ℕ => (2 : ℝ) * (1/2:ℝ)^m) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul 2
  simpa using this

/-- Nearly optimal stopping levels above `ℓ̄` eventually coincide with `ℓ̄`. -/
lemma near_opt_above {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {a : ℕ → Ω → L.Lvl}
    (ha : ∀ n, IsStopLevel S.G (a n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (a n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → a n ω ≤ ℓbar ω := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set V := J M M.v ℓbar
  have hle : ∀ t, IsStopLevel S.G t → J M M.v t ≤ V := fun t ht => J_le_bar hℓbar ht
  have hmax : ∀ x y, IsStopLevel S.G x → IsStopLevel S.G y →
      J M M.v x + J M M.v y - V ≤ J M M.v (fun ω => max (x ω) (y ω)) := by
    intro x y hx hy
    have h1 := J_max_min M hvW (measurable_stop hx) (measurable_stop hy)
    have h2 := hle _ (isStopLevel_min hx hy)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M M.v (rmax a m n) := by
    intro m n
    induction n with
    | zero =>
      have := hJ m
      show _ ≤ J M M.v (a m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_stop ha m n) (ha (m + n + 1))
      have h2 := hJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M M.v (fun ω => max (rmax a m n ω) (a (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax a m) with hσ
  have hσG : ∀ m, IsStopLevel S.G (σ m) := fun m => isStopLevel_lsup (rmax_stop ha m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M M.v (σ m) := by
    intro m
    have ht := J_tendsto M hvW (fun n => measurable_stop (rmax_stop ha m n))
      (tendsto_lsup_of_monotone (rmax_mono a m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax a (m+1)) ω ≤ lsup (rmax a m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le a (m+1) ω (lsup (rmax a m) ω) n fun k _ => ?_)
    have h1 := le_rmax a m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  set t := linf σ
  have htG : IsStopLevel S.G t := isStopLevel_linf S.G_rc hσG
  have htJ : V ≤ J M M.v t := by
    have ht := J_tendsto M hvW (fun m => measurable_stop (hσG m)) (tendsto_linf_of_antitone hσanti)
    have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.sub half_lim
    exact le_of_tendsto_of_tendsto' hlim ht hσJ
  have heq := eq_bar_of_opt hℓbar huniq htG htJ
  filter_upwards [heq] with ω hω
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, ℓbar ω < σ m ω := fun m => by
    obtain ⟨n, hmn, hlt⟩ := hcon m
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact lt_of_lt_of_le hlt ((le_rmax a m ω k k le_rfl).trans (le_lsup _ k ω))
  have h2 := lt_linf hfin hall
  change ℓbar ω < t ω at h2
  rw [hω] at h2
  exact lt_irrefl _ h2

/-- Nearly optimal stopping levels below `ℓ̄` eventually coincide with `ℓ̄`. -/
lemma near_opt_below {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {b : ℕ → Ω → L.Lvl}
    (hb : ∀ n, IsStopLevel S.G (b n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (b n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → ℓbar ω ≤ b n ω := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set V := J M M.v ℓbar
  have hle : ∀ t, IsStopLevel S.G t → J M M.v t ≤ V := fun t ht => J_le_bar hℓbar ht
  have hmin : ∀ x y, IsStopLevel S.G x → IsStopLevel S.G y →
      J M M.v x + J M M.v y - V ≤ J M M.v (fun ω => min (x ω) (y ω)) := by
    intro x y hx hy
    have h1 := J_max_min M hvW (measurable_stop hx) (measurable_stop hy)
    have h2 := hle _ (isStopLevel_max hx hy)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M M.v (rmin b m n) := by
    intro m n
    induction n with
    | zero =>
      have := hJ m
      show _ ≤ J M M.v (b m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmin _ _ (rmin_stop hb m n) (hb (m + n + 1))
      have h2 := hJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M M.v (fun ω => min (rmin b m n ω) (b (m + n + 1) ω))
      rw [e]; linarith
  set τ : ℕ → Ω → L.Lvl := fun m => linf (rmin b m) with hτ
  have hτG : ∀ m, IsStopLevel S.G (τ m) := fun m => isStopLevel_linf S.G_rc (rmin_stop hb m)
  have hτJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M M.v (τ m) := by
    intro m
    have ht := J_tendsto M hvW (fun n => measurable_stop (rmin_stop hb m n))
      (tendsto_linf_of_antitone (rmin_anti b m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hτmono : ∀ ω, Monotone fun m => τ m ω := by
    intro ω
    refine monotone_nat_of_le_succ fun m => ?_
    show linf (rmin b m) ω ≤ linf (rmin b (m+1)) ω
    rw [lvl_le_iff, linf_val, linf_val]
    refine le_ciInf fun n => ?_
    refine (lvl_le_iff _ _).1 (le_rmin b (m+1) ω (linf (rmin b m) ω) n fun k _ => ?_)
    have h1 := rmin_le b m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans (linf_le _ (k+1) ω) h1
  set t := lsup τ
  have htG : IsStopLevel S.G t := isStopLevel_lsup hτG
  have htJ : V ≤ J M M.v t := by
    have ht := J_tendsto M hvW (fun m => measurable_stop (hτG m)) (tendsto_lsup_of_monotone hτmono)
    have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.sub half_lim
    exact le_of_tendsto_of_tendsto' hlim ht hτJ
  have heq := eq_bar_of_opt hℓbar huniq htG htJ
  filter_upwards [heq] with ω hω
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, τ m ω < ℓbar ω := fun m => by
    obtain ⟨n, hmn, hlt⟩ := hcon m
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact lt_of_le_of_lt ((linf_le _ k ω).trans (rmin_le b m ω k k le_rfl)) hlt
  have h2 := lsup_lt hfin hall
  change t ω < ℓbar ω at h2
  rw [hω] at h2
  exact lt_irrefl _ h2

/-- Nearly optimal stopping levels eventually coincide with the unique optimum `ℓ̄`. -/
lemma near_opt {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {s : ℕ → Ω → L.Lvl}
    (hs : ∀ n, IsStopLevel S.G (s n)) (hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (s n)) :
    ∀ᵐ ω ∂M.P, ∃ m, ∀ n, m ≤ n → s n ω = ℓbar ω := by
  have hvW := contW_of_principal L M.hv
  have hbarG := hℓbar.1.1
  have hJa : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (fun ω => max (s n ω) (ℓbar ω)) := by
    intro n
    have h1 := J_max_min M hvW (measurable_stop (hs n)) (measurable_stop hbarG)
    have h2 := J_le_bar hℓbar (isStopLevel_min (hs n) hbarG)
    linarith [hJ n]
  have hJb : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (fun ω => min (s n ω) (ℓbar ω)) := by
    intro n
    have h1 := J_max_min M hvW (measurable_stop (hs n)) (measurable_stop hbarG)
    have h2 := J_le_bar hℓbar (isStopLevel_max (hs n) hbarG)
    linarith [hJ n]
  have hA := near_opt_above hℓbar huniq hfin (fun n => isStopLevel_max (hs n) hbarG) hJa
  have hB := near_opt_below hℓbar huniq hfin (fun n => isStopLevel_min (hs n) hbarG) hJb
  filter_upwards [hA, hB] with ω ⟨m1, h1⟩ ⟨m2, h2⟩
  refine ⟨max m1 m2, fun n hn => le_antisymm ?_ ?_⟩
  · exact (le_max_left _ _).trans (h1 n ((le_max_left _ _).trans hn))
  · exact (h2 n ((le_max_right _ _).trans hn)).trans (min_le_left _ _)

/-- **Envelope estimate** for the direct experimentation problem on a finite technology space:
perturbing the objective by `-η K(s)` changes the optimal value by `-η K(ℓ̄) + o(η)`. -/
theorem envelope {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {B : Set Ω} (hB : MeasurableSet B)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ η0 > 0, ∀ η, 0 < η → η < η0 → ∀ s, IsStopLevel S.G s →
      J M M.v s - η * ∫ ω, B.indicator (fun ω => M.v.good (s ω)) ω ∂M.P ≤
        J M M.v ℓbar - η * ∫ ω, B.indicator (fun ω => M.v.good (ℓbar ω)) ω ∂M.P + γ * η := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  obtain ⟨Cg, hCg⟩ := exists_bound _ hvW.1
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg ⟨L.top, top_mem L⟩)
  set K : (Ω → L.Lvl) → ℝ := fun s => ∫ ω, B.indicator (fun ω => M.v.good (s ω)) ω ∂M.P with hKdef
  have hbd : ∀ (s : Ω → L.Lvl) ω, |B.indicator (fun ω => M.v.good (s ω)) ω| ≤ Cg := by
    intro s ω
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h]; exact hCg _
    · rw [indicator_of_notMem h, abs_zero]; exact hCg0
  have hKb : ∀ s, |K s| ≤ Cg := by
    intro s
    calc |K s| ≤ ∫ ω, |B.indicator (fun ω => M.v.good (s ω)) ω| ∂M.P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, Cg ∂M.P := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun ω => hbd s ω)
      _ = Cg := by simp
  by_contra hcon
  push Not at hcon
  have hpick : ∀ n : ℕ, ∃ η, 0 < η ∧ η < (1/2:ℝ)^n / (2 * Cg + 1) ∧ ∃ s, IsStopLevel S.G s ∧
      J M M.v ℓbar - η * K ℓbar + γ * η < J M M.v s - η * K s := fun n =>
    hcon _ (by positivity)
  choose η hη0 hηlt s hs hgt using hpick
  have hJ : ∀ n, J M M.v ℓbar - (1/2:ℝ)^n ≤ J M M.v (s n) := by
    intro n
    have k1 := hKb (s n); have k2 := hKb ℓbar
    rw [abs_le] at k1 k2
    have h1 : η n * (K ℓbar - K (s n)) ≤ η n * (2 * Cg) :=
      mul_le_mul_of_nonneg_left (by linarith) (hη0 n).le
    have h2 : η n * (2 * Cg) ≤ (1/2:ℝ)^n := by
      have := hηlt n
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith [hη0 n]
    have h3 := mul_pos hγ (hη0 n)
    have := hgt n
    nlinarith
  have hK : ∀ n, γ ≤ K ℓbar - K (s n) := by
    intro n
    by_contra hc
    push Not at hc
    have h1 : η n * (K ℓbar - K (s n)) ≤ η n * γ := mul_le_mul_of_nonneg_left hc.le (hη0 n).le
    have h2 := J_le_bar hℓbar (hs n)
    have := hgt n
    nlinarith
  have hev := near_opt hℓbar huniq hfin hs hJ
  have hKt : Tendsto (fun n => K (s n)) atTop (𝓝 (K ℓbar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Cg)
      (fun n => ((measurable_comp_lvl (measurable_stop (hs n)) hvW.1).indicator hB).aestronglyMeasurable)
      (integrable_const Cg) (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd _ ω) ?_
    filter_upwards [hev] with ω ⟨m, hm⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
    simp only [Set.indicator_apply, hm n hn]
  have hlim := (tendsto_const_nhds (x := K ℓbar)).sub hKt
  rw [sub_self] at hlim
  have := ge_of_tendsto' hlim hK
  linarith

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma good_gap (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a < b → m ≤ v.good b - v.good a := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set T : Finset (L.Lvl × L.Lvl) := Finset.univ.filter (fun p => p.1 < p.2)
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun p => v.good p.2 - v.good p.1) hT
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨v.good p.2 - v.good p.1, sub_pos.2 (good_lt hv hp'), fun a b hab => hmin (a, b) ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩ hT⟩

open Classical in
/-- If continuing from `τ₀` to `τ₁ ≥ τ₀` is optimal on the principal's information, the agent's
largest optimal level is at least `τ₀`. -/
lemma ge_of_lstar2 {S : Setting M L} {F : Learning S} {u : StatePayoff} (hu : ContW L u)
    (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} {τ0 τ1 ℓ : Ω → L.Lvl} (hℓ : IsLStar S F u φ ℓ)
    (hτ0F : IsStopLevel F.F τ0) (hτ1F : IsStopLevel F.F τ1) (h01 : ∀ ω, τ0 ω ≤ τ1 ω)
    (hmeas : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω))
    (hτI : Integrable (fun ω => (φ (τ1 ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ ∧ φ (τ1 ω) ω ≠ ⊥)
    (hopt : ∀ B : Set Ω, B = {ω | ℓ ω < τ0 ω} →
      ((J M u (fun ω => if ω ∈ B then ℓ ω else τ1 ω) : ℝ) : EReal) +
        eExp M.P (fun ω => -φ ((fun ω => if ω ∈ B then ℓ ω else τ1 ω) ω) ω) ≤
      ((J M u τ1 : ℝ) : EReal) + eExp M.P (fun ω => -φ (τ1 ω) ω)) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ ℓ ω := by
  classical
  haveI := M.isProb
  have hℓF := hℓ.1.1
  have hℓm := measurable_stop hℓF
  have hτm := measurable_stop hτ1F
  set B : Set Ω := {ω | ℓ ω < τ0 ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt hℓm (measurable_stop hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ1 ω else ℓ ω
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ ω else τ1 ω
  have h1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece hℓF hτ1F (lt_mem_stopSigma hfin hℓF hτ0F)
      (fun ω hω => (le_of_lt hω).trans (h01 ω))
  have h'm : Measurable ℓ' := Measurable.ite hBm hℓm hτm
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hτc : ∀ᵐ ω ∂M.P, Φ τ1 ω = ((-(φ (τ1 ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h
    simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  set a : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  set b : ℝ := ∫ ω, Bᶜ.indicator (fun ω => -(φ (τ1 ω) ω).toReal) ω ∂M.P
  have ha : eExp M.P (B.indicator (Φ τ1)) = (a : EReal) := eExp_indicator_coe M.P hτI.neg hτc hBm
  have hb : eExp M.P (Bᶜ.indicator (Φ τ1)) = (b : EReal) :=
    eExp_indicator_coe M.P hτI.neg hτc hBm.compl
  have e1 : B.indicator (Φ ℓ') = B.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ', if_pos h]
    · simp only [indicator_of_notMem h]
  have e2 : Bᶜ.indicator (Φ ℓ') = Bᶜ.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ', if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  have e3 : B.indicator (Φ ℓ1) = B.indicator (Φ τ1) := by
    funext ω; by_cases h : ω ∈ B
    · simp only [indicator_of_mem h, Φ, ℓ1, if_pos h]
    · simp only [indicator_of_notMem h]
  have e4 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓ) := by
    funext ω; by_cases h : ω ∈ Bᶜ
    · simp only [indicator_of_mem h, Φ, ℓ1, if_neg (show ω ∉ B from h)]
    · simp only [indicator_of_notMem h]
  set x := eExp M.P (B.indicator (Φ ℓ))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓ))
  have s' : eExp M.P (Φ ℓ') = x + (b : EReal) := by rw [eExp_split M.P _ hBm, e1, e2, hb]
  have sτ : eExp M.P (Φ τ1) = (a : EReal) + (b : EReal) := by rw [eExp_split M.P _ hBm, ha, hb]
  have s1 : eExp M.P (Φ ℓ1) = (a : EReal) + y := by rw [eExp_split M.P _ hBm, e3, e4, ha]
  have sℓ : eExp M.P (Φ ℓ) = x + y := eExp_split M.P _ hBm
  have hJ : J M u ℓ + J M u τ1 = J M u ℓ1 + J M u ℓ' := by
    unfold J
    rw [← integral_add (integrable_rv M hu hℓm) (integrable_rv M hu hτm),
      ← integral_add (integrable_rv M hu (measurable_stop h1F)) (integrable_rv M hu h'm)]
    congr 1; funext ω
    by_cases h : ω ∈ B
    · simp only [rv, ℓ1, ℓ', if_pos h]; try ring
    · simp only [rv, ℓ1, ℓ', if_neg h]; try ring
  have hopt' := hopt B rfl
  change ((J M u ℓ' : ℝ) : EReal) + eExp M.P (Φ ℓ') ≤ ((J M u τ1 : ℝ) : EReal) + eExp M.P (Φ τ1)
    at hopt'
  rw [s', sτ, ← add_assoc, ← add_assoc, ereal_add_coe_le_iff] at hopt'
  have hbetter : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F hu hℓF (hmeas _ hℓF), agentObj_eq F hu h1F (hmeas _ h1F)]
    change ((J M u ℓ : ℝ) : EReal) + eExp M.P (Φ ℓ) ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [sℓ, s1, ← add_assoc, ← add_assoc]
    refine add_le_add_left ?_ y
    have := add_le_add_right hopt' (((J M u ℓ - J M u ℓ' : ℝ)) : EReal)
    rw [← add_assoc, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add] at this
    have e5 : J M u ℓ - J M u ℓ' + J M u ℓ' = J M u ℓ := by ring
    have e6 : J M u ℓ - J M u ℓ' + J M u τ1 = J M u ℓ1 := by linarith
    rwa [e5, e6] at this
  have hopt1 : IsOpt S F u φ ℓ1 := ⟨h1F, fun ℓ'' hℓ'' => (hℓ.1.2 ℓ'' hℓ'').trans hbetter⟩
  filter_upwards [hℓ.2 ℓ1 hopt1] with ω hω
  by_cases h : ω ∈ B
  · have : ℓ1 ω = τ1 ω := if_pos h
    exact (h01 ω).trans (this ▸ hω)
  · exact not_lt.1 h

lemma neg_le_coe_neg_toReal {x : EReal} (hx : x ≠ ⊥) : -x ≤ ((-x.toReal : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top => simp
  | coe x => simp

open Classical in
/-- The core of the finite-level option property. -/
theorem option_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ)
    (hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P)
    (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {ℓ0 : Ω → L.Lvl} (hℓ0 : IsStopLevel S.G ℓ0) (h0b : ∀ ω, ℓ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {n d : ℝ} (hn : 0 ≤ n) (hd : 0 < d)
    (hA' : ∀ ω ∈ A', ℓ0 ω < ℓbar ω ∧ φ (ℓ0 ω) ω = (((φ (ℓ0 ω) ω).toReal : ℝ) : EReal) ∧
      (φ (ℓ0 ω) ω).toReal ≤ n ∧ (φ (ℓ0 ω) ω).toReal + d ≤ (φ (ℓbar ω) ω).toReal ∧
      φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ∀ l : L.Lvl, ((-n : ℝ) : EReal) ≤ φ l ω) :
    False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hθMg := θ_meas_Mg S
  have hGMg : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t →
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] t :=
    fun ht => (measurable_stop_G ht).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl
  -- the good-state part of `A'`
  set A1 : Set Ω := A' ∩ {ω | M.θ ω = 1}
  have hA1Mg : MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] A1 :=
    (set_Mg S hA'G).inter (hθMg (measurableSet_singleton 1))
  have hA1m : MeasurableSet A1 := hMg _ hA1Mg
  have hA1pos : 0 < M.P.real A1 := by
    have := pos_good (S := S) hp0 (Gtop_le_top' S _ hA'G) hA'pos
    rw [measureReal_def]; exact ENNReal.toReal_pos this (measure_ne_top _ _)
  -- constants
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m1, hm1, hgap⟩ := good_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hug : ∀ l, u.good l = ε * M.v.good l := fun _ => rfl
  set c0 : ℝ := d / (2 * (d + 2 * n))
  have hc0 : 0 < c0 := by positivity
  set γ : ℝ := m1 * c0 * M.P.real A1 / 2
  have hγ : 0 < γ := by positivity
  obtain ⟨η0, hη0, henv⟩ := envelope hℓbar huniq hfin hA1m hγ
  set η : ℝ := min (η0 / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηlt : η < η0 := (min_le_left _ _).trans_lt (by linarith)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  -- the revealed event
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  set C : Set Ω := A1 ∩ {ω | ξ ω < η} with hCdef
  have hCm : MeasurableSet C := hA1m.inter (hξm measurableSet_Iio)
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 1 := fun ω h => h.1.2
  have hKC : ∀ t : Ω → L.Lvl,
      Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] t →
      ∫ ω, C.indicator (fun ω => M.v.good (t ω)) ω ∂M.P =
        η * ∫ ω, A1.indicator (fun ω => M.v.good (t ω)) ω ∂M.P := by
    intro t ht
    have hm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G]
        (A1.indicator (fun ω => M.v.good (t ω))) := (measurable_comp_lvl ht hvW.1).indicator hA1Mg
    have e : C.indicator (fun ω => M.v.good (t ω)) =
        fun ω => A1.indicator (fun ω => M.v.good (t ω)) ω * {ω | ξ ω < η}.indicator 1 ω := by
      funext ω
      by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ {ω | ξ ω < η} <;>
        simp [Set.indicator_apply, h1, h2, hCdef]
    rw [e, integral_mul_xi S hξm hind hm η, realMeas_xi M hξm hmap hηpos.le hη1]; ring
  have hPC : M.P.real C = η * M.P.real A1 := by
    have hm : Measurable[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G]
        (A1.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA1Mg
    have e : C.indicator (fun _ => (1 : ℝ)) =
        fun ω => A1.indicator (fun _ => (1 : ℝ)) ω * {ω | ξ ω < η}.indicator 1 ω := by
      funext ω
      by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ {ω | ξ ω < η} <;>
        simp [Set.indicator_apply, h1, h2, hCdef]
    have h1 := integral_mul_xi S hξm hind hm η
    rw [← e, realMeas_xi M hξm hmap hηpos.le hη1, integral_indicator_const _ hCm,
      integral_indicator_const _ hA1m] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1]; ring
  -- the agent's learning process and choice
  set F : Learning S := revealL S hfin hℓ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  obtain ⟨hL, hout⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓs := lstar S F u φ with hℓs
  have hℓF := hL.1.1
  have hℓm := measurable_stop hℓF
  obtain ⟨⟨s', hs'G, hs'eq⟩, -, hminG⟩ := reveal_decomp S hfin hℓ0 hCm hℓF
  -- optimality of `ℓ̄` on the principal's information
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1
  -- the agent does not stop before `ℓ₀`
  have hge : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓs ω := by
    refine ge_of_lstar2 huW hfin hL (hFG hℓ0) (hFG hbarG) h0b hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓs ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hℓ0).compl)
        (fun ω _ => (min_le_right _ _).trans (h0b ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h : ℓs ω < ℓ0 ω
      · have hmm : min (ℓs ω) (ℓ0 ω) = ℓs ω := min_eq_left h.le
        simp [h, hmm]
      · have hmm : min (ℓs ω) (ℓ0 ω) = ℓ0 ω := min_eq_right (not_lt.1 h)
        simp [h, hmm]
    exact hGopt _ hstop
  -- nor after `ℓ̄`
  have hle : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2 F u hu
  -- the agent's deviation: stop at `ℓ₀` on `C`
  set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then min (ℓ0 ω) (ℓs ω) else ℓs ω
  have hP1F : IsStopLevel F.F P1 := by
    refine isStopLevel_iff.2 fun l => ?_
    have e : {ω | P1 ω ≤ l} = {ω | ℓs ω ≤ l} ∪ (C ∩ {ω | ℓ0 ω ≤ l}) := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, P1]
      by_cases h : ω ∈ C
      · rw [if_pos h, min_le_iff]; tauto
      · rw [if_neg h]; tauto
    rw [e]; exact (measurableSet_stop_le hℓF l).union (reveal_C S (τ := ℓ0) C l)
  have hP1m := measurable_stop hP1F
  have hopt := hL.1.2 P1 hP1F
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓF (hmeasF _ hℓF)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
  set p0 : Ω → ℝ := fun ω => (φ (ℓ0 ω) ω).toReal
  set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
  have hp0m : Measurable p0 :=
    measurable_ereal_toReal.comp (phi_stop_measurable hφ.1.2.1 (noInfo S) hℓ0)
  have hp0b : ∀ ω ∈ A', |p0 ω| ≤ n := by
    intro ω hω
    obtain ⟨_, he, h1, _, _, hl⟩ := hA' ω hω
    have h2 := hl (ℓ0 ω)
    rw [he, EReal.coe_le_coe_iff] at h2
    rw [abs_le]; exact ⟨h2, h1⟩
  have hp0I : Integrable (C.indicator (fun ω => -p0 ω)) M.P := by
    refine Integrable.of_bound (hp0m.neg.indicator hCm).aestronglyMeasurable n
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, abs_neg]; exact hp0b ω (hCA ω h)
    · rw [indicator_of_notMem h, abs_zero]; exact hn
  -- the part off `C` is identical and finite
  have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
    funext ω; by_cases h : ω ∈ Cᶜ
    · simp only [indicator_of_mem h, Φ, P1, if_neg (show ω ∉ C from h)]
    · simp only [indicator_of_notMem h]
  set y := eExp M.P (Cᶜ.indicator (Φ ℓs))
  have hs'I : Integrable (fun ω => (φ (s' ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨s', hs'G⟩)
  set yr : ℝ := ∫ ω, Cᶜ.indicator (fun ω => -(φ (s' ω) ω).toReal) ω ∂M.P
  have hytop : y ≤ (yr : EReal) := by
    refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_indicator_coe M.P
      (f := fun ω => -(φ (s' ω) ω).toReal) hs'I.neg
      (X := fun ω => ((-(φ (s' ω) ω).toReal : ℝ) : EReal)) (ae_of_all _ fun _ => rfl) hCm.compl))
    filter_upwards [hninf s' hs'G] with ω hω
    by_cases h : ω ∈ Cᶜ
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ]; rw [← hs'eq ω h]
      exact neg_le_coe_neg_toReal hω
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  -- the objective at `ℓ̄` is finite
  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(pb ω) : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h; rw [EReal.coe_neg, EReal.coe_toReal h.1 h.2]
  have hobjbar : agentObj S F u φ ℓbar ≠ ⊥ := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have hybot : y ≠ ⊥ := by
    intro hy
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [agentObj_eq F huW hℓF (hmeasF _ hℓF), eExp_split M.P (Φ ℓs) hCm] at h1
    change _ ≤ ((J M u ℓs : ℝ) : EReal) + (eExp M.P (C.indicator (Φ ℓs)) + y) at h1
    rw [hy, EReal.add_bot, EReal.add_bot] at h1
    exact hobjbar (le_bot_iff.1 h1)
  have hyc : y = ((y.toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hytop) hybot).symm
  -- the part on `C`
  set x1 : ℝ := ∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P
  have hx1 : eExp M.P (C.indicator (Φ P1)) = (x1 : EReal) := by
    refine eExp_eq_coe_of_ae M.P hp0I ?_
    filter_upwards [hge] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, P1, if_pos h, min_eq_left hω]
      rw [(hA' ω (hCA ω h)).2.1, EReal.coe_neg]
    · rw [indicator_of_notMem h, indicator_of_notMem h, EReal.coe_zero]
  set E : Set Ω := {ω | ℓbar ω ≤ ℓs ω}
  have hEm : MeasurableSet E := measurableSet_le (measurable_stop hbarG) hℓm
  set hh : Ω → ℝ := fun ω => E.indicator (fun ω => -(pb ω)) ω + Eᶜ.indicator (fun _ => n) ω
  have hhI : Integrable hh M.P :=
    (hτI.neg.indicator hEm).add ((integrable_const n).indicator hEm.compl)
  set x2 : ℝ := ∫ ω, C.indicator hh ω ∂M.P
  have hx2 : eExp M.P (C.indicator (Φ ℓs)) ≤ (x2 : EReal) := by
    rw [← eExp_indicator_coe M.P hhI (X := fun ω => ((hh ω : ℝ) : EReal)) (ae_of_all _ fun _ => rfl) hCm]
    refine eExp_mono_ae M.P ?_
    filter_upwards [hle] with ω hω
    by_cases h : ω ∈ C
    · rw [indicator_of_mem h, indicator_of_mem h]
      simp only [Φ, hh]
      by_cases hE : ω ∈ E
      · have heq : ℓs ω = ℓbar ω := le_antisymm hω hE
        rw [indicator_of_mem hE, indicator_of_notMem (show ω ∉ Eᶜ from fun h' => h' hE), add_zero,
          heq, (hA' ω (hCA ω h)).2.2.2.2.1, EReal.coe_neg]
      · rw [indicator_of_notMem hE, indicator_of_mem (show ω ∈ Eᶜ from hE), zero_add]
        have h2 := (hA' ω (hCA ω h)).2.2.2.2.2 (ℓs ω)
        rw [EReal.coe_neg] at h2
        exact EReal.neg_le.2 h2
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((x1 : EReal) + y) ≤
      ((J M u ℓs : ℝ) : EReal) + ((x2 : EReal) + y) :=
    hopt.trans (add_le_add le_rfl (add_le_add hx2 le_rfl))
  rw [hyc, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJu := J_diff_C M huW hP1m hℓm (ℓ1' := ℓ0) (ℓ2' := ℓs) (C := C)
    (ae_of_all _ fun ω hc => by simp only [P1, if_neg hc])
    (by filter_upwards [hge] with ω hω hc; simp only [P1, if_pos hc, min_eq_left hω])
    (ae_of_all _ fun _ _ => rfl)
  -- the agent's inequality
  set Xm : ℝ := M.P.real (C ∩ Eᶜ)
  have hCE : MeasurableSet (C ∩ Eᶜ) := hCm.inter hEm.compl
  have hstar : d / 2 * M.P.real C - (d + 2 * n) * Xm ≤ 0 := by
    have hI1 : Integrable (C.indicator (fun ω => rv M u ℓ0 ω - rv M u ℓs ω)) M.P :=
      ((integrable_rv M huW (measurable_stop hℓ0)).sub (integrable_rv M huW hℓm)).indicator hCm
    have hI2 : Integrable (C.indicator hh) M.P := hhI.indicator hCm
    have hlo : ∀ᵐ ω ∂M.P, d / 2 * C.indicator (fun _ => (1:ℝ)) ω -
        (d + 2 * n) * (C ∩ Eᶜ).indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u ℓ0 ω - rv M u ℓs ω) ω + C.indicator (fun ω => -p0 ω) ω -
          C.indicator hh ω := by
      filter_upwards [hle] with ω hω
      by_cases h : ω ∈ C
      · have hθ := hCθ ω h
        obtain ⟨_, _, h1, h2, _, _⟩ := hA' ω (hCA ω h)
        simp only [indicator_of_mem h, rv, StatePayoff.ind, hθ, hug, hh]
        by_cases hE : ω ∈ E
        · rw [indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h'.2 hE), indicator_of_mem hE,
            indicator_of_notMem (show ω ∉ Eᶜ from fun h' => h' hE)]
          have k := mul_le_mul_of_nonneg_left (hC1 (ℓs ω) (ℓ0 ω)) hεpos.le
          have heq : ℓs ω = ℓbar ω := le_antisymm hω hE
          rw [heq] at k ⊢
          simp only [pb, p0] at h2 ⊢
          linarith
        · rw [indicator_of_mem (show ω ∈ C ∩ Eᶜ from ⟨h, hE⟩), indicator_of_notMem hE,
            indicator_of_mem (show ω ∈ Eᶜ from hE)]
          have k := mul_le_mul_of_nonneg_left (hC1 (ℓs ω) (ℓ0 ω)) hεpos.le
          simp only [p0] at h1 ⊢
          linarith
      · simp only [indicator_of_notMem h,
          indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h h'.1)]
        norm_num
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hc2 : Integrable ((C ∩ Eᶜ).indicator (fun _ => (1:ℝ))) M.P :=
      (integrable_const _).indicator hCE
    have hint := integral_mono_ae ((hc1.const_mul (d / 2)).sub (hc2.const_mul (d + 2 * n)))
      ((hI1.add hp0I).sub hI2) hlo
    have e1 := integral_sub (hc1.const_mul (d / 2)) (hc2.const_mul (d + 2 * n))
    have e2 := integral_sub (hI1.add hp0I) hI2
    have e3 := integral_add hI1 hp0I
    simp only [Pi.sub_apply, Pi.add_apply] at hint e1 e2 e3
    rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_indicator_const _ hCm,
      integral_indicator_const _ hCE, ← hJu] at hint
    simp only [smul_eq_mul, mul_one] at hint
    linarith
  -- the principal's payoff
  have hpv := payVal_le_outcome_of_solvesD hℓbar hφ F hu
  rw [hout, payVal_eq M hbarG hvW, payVal_eq M hℓF hvW] at hpv
  have hs'm := measurable_stop hs'G
  have hbm := measurable_stop hbarG
  have hrvC : ∀ (t : Ω → L.Lvl), C.indicator (rv M M.v t) = C.indicator (fun ω => M.v.good (t ω)) := by
    intro t; funext ω
    by_cases h : ω ∈ C
    · simp only [indicator_of_mem h, rv, StatePayoff.ind, hCθ ω h]; ring
    · simp only [indicator_of_notMem h]
  have hsplit : ∀ (f : Ω → ℝ), Integrable f M.P →
      ∫ ω, f ω ∂M.P = ∫ ω, C.indicator f ω ∂M.P + ∫ ω, Cᶜ.indicator f ω ∂M.P := by
    intro f hf
    rw [← integral_add (hf.indicator hCm) (hf.indicator hCm.compl)]
    congr 1; funext ω; exact (indicator_self_add_compl_apply C f ω).symm
  have hJs : J M M.v ℓs = ∫ ω, C.indicator (fun ω => M.v.good (ℓs ω)) ω ∂M.P +
      (J M M.v s' - ∫ ω, C.indicator (fun ω => M.v.good (s' ω)) ω ∂M.P) := by
    have h1 := hsplit _ (integrable_rv M hvW hℓm)
    have h2 := hsplit _ (integrable_rv M hvW hs'm)
    have e : Cᶜ.indicator (rv M M.v ℓs) = Cᶜ.indicator (rv M M.v s') := by
      funext ω; by_cases h : ω ∈ Cᶜ
      · simp only [indicator_of_mem h, rv, hs'eq ω h]
      · simp only [indicator_of_notMem h]
    unfold J
    rw [h1, e, h2, hrvC, hrvC]; ring
  -- on `C` the agent stops short of `ℓ̄` with probability at least `Xm`
  have hgC : ∫ ω, C.indicator (fun ω => M.v.good (ℓs ω)) ω ∂M.P ≤
      ∫ ω, C.indicator (fun ω => M.v.good (ℓbar ω)) ω ∂M.P - m1 * Xm := by
    have hg1 : Integrable (C.indicator (fun ω => M.v.good (ℓs ω))) M.P := by
      have := (integrable_rv M hvW hℓm).indicator hCm; rwa [hrvC] at this
    have hg2 : Integrable (C.indicator (fun ω => M.v.good (ℓbar ω))) M.P := by
      have := (integrable_rv M hvW hbm).indicator hCm; rwa [hrvC] at this
    have hc2 : Integrable ((C ∩ Eᶜ).indicator (fun _ => (1:ℝ))) M.P :=
      (integrable_const _).indicator hCE
    have hpt : ∀ᵐ ω ∂M.P, C.indicator (fun ω => M.v.good (ℓs ω)) ω ≤
        C.indicator (fun ω => M.v.good (ℓbar ω)) ω - m1 * (C ∩ Eᶜ).indicator (fun _ => (1:ℝ)) ω := by
      filter_upwards [hle] with ω hω
      by_cases h : ω ∈ C
      · simp only [indicator_of_mem h]
        by_cases hE : ω ∈ E
        · rw [indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h'.2 hE),
            le_antisymm hω hE]; simp
        · rw [indicator_of_mem (show ω ∈ C ∩ Eᶜ from ⟨h, hE⟩)]
          have := hgap (ℓs ω) (ℓbar ω) (lt_of_le_of_ne hω (fun h' => hE (le_of_eq h'.symm)))
          linarith
      · simp only [indicator_of_notMem h,
          indicator_of_notMem (show ω ∉ C ∩ Eᶜ from fun h' => h h'.1)]
        norm_num
    have := integral_mono_ae hg1 (hg2.sub (hc2.const_mul m1)) hpt
    have e := integral_sub hg2 (hc2.const_mul m1)
    simp only [Pi.sub_apply] at this e
    rw [e, integral_const_mul, integral_indicator_const _ hCE] at this
    simp only [smul_eq_mul, mul_one] at this
    exact this
  have hK1 := hKC s' (hGMg hs'G)
  have hK2 := hKC ℓbar (hGMg hbarG)
  have hen := henv η hηpos hηlt s' hs'G
  have hXm : c0 * M.P.real C ≤ Xm := by
    have hd2 : 0 < d + 2 * n := by positivity
    have : c0 * M.P.real C = (d / 2 * M.P.real C) / (d + 2 * n) := by
      simp only [c0]; field_simp
    rw [this, div_le_iff₀ hd2]; linarith
  rw [hPC] at hXm
  have hpos : 0 < m1 * c0 * M.P.real A1 * η := by positivity
  have hγη : γ * η = m1 * c0 * M.P.real A1 * η / 2 := by simp only [γ]; ring
  have hmX : m1 * (c0 * (η * M.P.real A1)) ≤ m1 * Xm := mul_le_mul_of_nonneg_left hXm hm1.le
  nlinarith [hpv, hJs, hgC, hK1, hK2, hen, hγη, hmX, hpos]

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma measurable_top_of_stop' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[F ⟨L.top, top_mem L⟩] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
  · rw [heq]; exact F.mono (le_top' j) _ (measurableSet_stop_le hℓ j)
  · rw [heq]; exact @MeasurableSet.empty _ (F _)

/-- A strongly progressive mechanism evaluated at a `G`-stopping level is `G_top`-measurable. -/
lemma phi_stop_measG {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) :
    Measurable[S.G ⟨L.top, top_mem L⟩] (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[S.G topL, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ measurable_id
    exact (measurable_top_of_stop' hℓ).subtype_mk
  exact h.comp hg

/-- **Option property** (Lemma 5, finite `L`): if `ℓ̄` is not a.s. the top level, then for every
`G`-stopping level `ℓ₀`, a.s. on `{ℓ₀ ≤ ℓ̄}` one has `φ_{ℓ̄} ≤ φ_{ℓ₀}`. -/
theorem option_G {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {ℓ0 : Ω → L.Lvl} (hℓ0 : IsStopLevel S.G ℓ0) :
    ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ (ℓ0 ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  set m : Ω → L.Lvl := fun ω => min (ℓ0 ω) (ℓbar ω) with hmdef
  have hmG : IsStopLevel S.G m := isStopLevel_min hℓ0 hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hφp : IsStronglyProgressive S.G φ := hφ.1.2.1
  have hfm := phi_stop_measG hφp hmG
  have hfb := phi_stop_measG hφp hbarG
  have hfl : ∀ l : L.Lvl, Measurable[S.G topL] (φ l) := fun l =>
    (hφ.1.1.1 l).mono (S.G.mono (le_top' l)) le_rfl
  -- the cover
  set A : ℕ → Set Ω := fun k => {ω | φ (m ω) ω < φ (ℓbar ω) ω} ∩
    {ω | φ (m ω) ω ≠ ⊤ ∧ φ (m ω) ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
    {ω | (φ (m ω) ω).toReal ≤ k} ∩
    {ω | (φ (m ω) ω).toReal + 1 / ((k : ℝ) + 1) ≤ (φ (ℓbar ω) ω).toReal} ∩
    ⋂ l : L.Lvl, {ω | (((-(k : ℝ)) : ℝ) : EReal) ≤ φ l ω} with hAdef
  have hfin2 : ∀ {f : Ω → EReal}, Measurable[S.G topL] f →
      MeasurableSet[S.G topL] {ω | f ω ≠ ⊤ ∧ f ω ≠ ⊥} := fun {f} hf =>
    (hf (measurableSet_singleton ⊤).compl).inter (hf (measurableSet_singleton ⊥).compl)
  have hAm : ∀ k, MeasurableSet[S.G topL] (A k) := by
    intro k
    refine ((((measurableSet_lt hfm hfb).inter (hfin2 hfm)).inter (hfin2 hfb)).inter ?_).inter
      ?_ |>.inter (MeasurableSet.iInter fun l => measurableSet_le measurable_const (hfl l))
    · exact measurableSet_le hfm.ereal_toReal measurable_const
    · exact measurableSet_le (hfm.ereal_toReal.add measurable_const) hfb.ereal_toReal
  have hA0 : ∀ k, M.P (A k) = 0 := by
    intro k
    by_contra hpos
    refine option_core hℓbar huniq hp0 hp1 hfin hφ hninf hτI hτf hmG (fun ω => min_le_right _ _)
      (hAm k) hpos (n := k) (d := 1 / ((k : ℝ) + 1)) (Nat.cast_nonneg k) (by positivity) ?_
    rintro ω ⟨⟨⟨⟨⟨hlt, hmf⟩, hbf⟩, hk⟩, hd⟩, hall⟩
    refine ⟨?_, (EReal.coe_toReal hmf.1 hmf.2).symm, hk, hd,
      (EReal.coe_toReal hbf.1 hbf.2).symm, fun l => mem_iInter.1 hall l⟩
    refine lt_of_le_of_ne (min_le_right _ _) fun h => ?_
    simp only [mem_setOf_eq] at hlt
    rw [h] at hlt; exact lt_irrefl _ hlt
  -- a.e. the bad event is covered
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
    ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
  have hcov : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (m ω) ω ∨ ω ∈ ⋃ k, A k := by
    filter_upwards [hall, hτf] with ω hω hb
    by_cases hle : φ (ℓbar ω) ω ≤ φ (m ω) ω
    · exact Or.inl hle
    right
    push Not at hle
    have hmt : φ (m ω) ω ≠ ⊤ := ne_top_of_lt hle
    have hmb := hω (m ω)
    set x := (φ (m ω) ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ (m ω) ω = (x : EReal) := (EReal.coe_toReal hmt hmb).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hb.1 hb.2).symm
    have hxy : x < y := by rw [hx, hy] at hle; exact EReal.coe_lt_coe_iff.1 hle
    obtain ⟨b, hbd⟩ := (Set.finite_range fun l : L.Lvl => (φ l ω).toReal).bddBelow
    obtain ⟨k, hk⟩ := exists_nat_gt (max x (max (-b) (1 / (y - x))))
    have hk1 := (le_max_left _ _).trans_lt hk
    have hk2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
    have hk3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨⟨⟨hle, hmt, hmb⟩, hb⟩, hk1.le⟩, ?_⟩, ?_⟩⟩
    · show x + 1 / ((k : ℝ) + 1) ≤ y
      have hyx : 0 < y - x := sub_pos.2 hxy
      have : 1 / ((k : ℝ) + 1) ≤ y - x := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hyx] at hk3
        nlinarith
      linarith
    · refine mem_iInter.2 fun l => ?_
      show (((-(k : ℝ)) : ℝ) : EReal) ≤ φ l ω
      have hbl : b ≤ (φ l ω).toReal := hbd ⟨l, rfl⟩
      induction h : φ l ω using EReal.rec with
      | bot => exact absurd h (hω l)
      | top => exact le_top
      | coe z =>
        rw [h, EReal.toReal_coe] at hbl
        exact EReal.coe_le_coe_iff.2 (by linarith)
  have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hA0
  have hU' : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, A k := measure_eq_zero_iff_ae_notMem.1 hU
  filter_upwards [hcov, hU'] with ω h1 h2 hle
  have hm : m ω = ℓ0 ω := min_eq_left hle
  rcases h1 with h | h
  · rwa [hm] at h
  · exact absurd h h2

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- Feasible continuation levels: `F`-stopping levels between `h` and `τ` almost surely. -/
def FeasC (M : Model Ω) (F : Filtration L.Lvl m0) (h τ ℓ : Ω → L.Lvl) : Prop :=
  Feas M F τ ℓ ∧ ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω

lemma feasC_max {F : Filtration L.Lvl m0} {h τ a b : Ω → L.Lvl} (ha : FeasC M F h τ a)
    (hb : FeasC M F h τ b) : FeasC M F h τ (fun ω => max (a ω) (b ω)) :=
  ⟨feas_max ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact h1.trans (le_max_left _ _)⟩

lemma feasC_min {F : Filtration L.Lvl m0} {h τ a b : Ω → L.Lvl} (ha : FeasC M F h τ a)
    (hb : FeasC M F h τ b) : FeasC M F h τ (fun ω => min (a ω) (b ω)) :=
  ⟨feas_min ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact le_min h1 h2⟩

lemma feasC_lsup {F : Filtration L.Lvl m0} {h τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (hs : ∀ n, FeasC M F h τ (ℓs n)) : FeasC M F h τ (lsup ℓs) :=
  ⟨feas_lsup fun n => (hs n).1, by
    filter_upwards [(hs 0).2] with ω h1; exact h1.trans (le_lsup _ 0 ω)⟩

lemma feasC_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {h τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (hs : ∀ n, FeasC M F h τ (ℓs n)) : FeasC M F h τ (linf ℓs) := by
  refine ⟨feas_linf hrc fun n => (hs n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, h ω ≤ ℓs n ω := ae_all_iff.mpr fun n => (hs n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, linf_val]
  exact le_ciInf fun n => hω n

lemma rmax_feasC {F : Filtration L.Lvl m0} {h τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (hs : ∀ n, FeasC M F h τ (ℓs n)) (m : ℕ) : ∀ n, FeasC M F h τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact hs m
  | succ n ih => exact feasC_max ih (hs _)

theorem exists_optC (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {h τ : Ω → L.Lvl} (hh : IsStopLevel F h) (hhτ : ∀ᵐ ω ∂M.P, h ω ≤ τ ω) {w : StatePayoff}
    (hw : ContW L w) :
    ∃ ℓ, FeasC M F h τ ℓ ∧ ∀ ℓ', FeasC M F h τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, FeasC M F h τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : FeasC M F h τ h := ⟨⟨hh, hhτ⟩, ae_of_all _ fun ω => le_rfl⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, FeasC M F h τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, FeasC M F h τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, FeasC M F h τ ℓ → Measurable ℓ := fun hf => measurable_stop hf.1.1
  have hmax : ∀ a b, FeasC M F h τ a → FeasC M F h τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feasC_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feasC hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, FeasC M F h τ (σ m) := fun m => feasC_lsup (rmax_feasC hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feasC hℓsF m n))
      (tendsto_lsup_of_monotone (rmax_mono ℓs m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax ℓs (m+1)) ω ≤ lsup (rmax ℓs m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le ℓs (m+1) ω (lsup (rmax ℓs m) ω) n fun k _ => ?_)
    have h1 := le_rmax ℓs m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  refine ⟨linf σ, feasC_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ



theorem exists_largestC (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {h τ : Ω → L.Lvl} (hh : IsStopLevel F h) (hhτ : ∀ᵐ ω ∂M.P, h ω ≤ τ ω) {w : StatePayoff}
    (hw : ContW L w) :
    ∃ ρ, (FeasC M F h τ ρ ∧ ∀ ℓ', FeasC M F h τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (FeasC M F h τ ℓ' ∧ ∀ ℓ'', FeasC M F h τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_optC M hrc hh hhτ hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, FeasC M F h τ ℓ → Measurable ℓ := fun hf => measurable_stop hf.1.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => FeasC M F h τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feasC_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feasC_min ha.1 hb.1)
    linarith [ha.2, hb.2]
  let E : (Ω → L.Lvl) → ℝ := fun ℓ => ∫ ω, ((ℓ ω : L.Lvl) : ℝ) ∂M.P
  have hEle : ∀ ℓ : Ω → L.Lvl, Measurable ℓ → E ℓ ≤ L.top := by
    intro ℓ hℓ
    calc E ℓ ≤ ∫ _ω, L.top ∂M.P :=
          integral_mono (integrable_val M hℓ) (integrable_const _) fun ω => le_top' (ℓ ω)
      _ = L.top := by simp
  have hEmono : ∀ a b : Ω → L.Lvl, Measurable a → Measurable b → (∀ ω, a ω ≤ b ω) → E a ≤ E b :=
    fun a b ha hb hab => integral_mono (integrable_val M ha) (integrable_val M hb) fun ω => hab ω
  set Es : Set ℝ := {x | ∃ ℓ, Opt ℓ ∧ E ℓ = x} with hEs
  have hEne : Es.Nonempty := ⟨_, ℓ0, ⟨hℓ0F, le_rfl⟩, rfl⟩
  have hEbdd : BddAbove Es := ⟨L.top, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hEle ℓ (hmeas hℓ.1)⟩
  set s := sSup Es with hs
  have happ : ∀ n : ℕ, ∃ ℓ, Opt ℓ ∧ s - 1 / ((n : ℝ) + 1) < E ℓ := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hEne (show s - 1 / ((n:ℝ) + 1) < s by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ρs hρsO hρsE using happ
  have hRO : ∀ n, Opt (rmax ρs 0 n) := by
    intro n
    induction n with
    | zero => exact hρsO 0
    | succ n ih => exact hOptmax _ _ ih (hρsO _)
  have hρF : FeasC M F h τ (lsup (rmax ρs 0)) := feasC_lsup fun n => (hRO n).1
  have hρJ : V ≤ J M w (lsup (rmax ρs 0)) :=
    ge_of_tendsto (J_tendsto M hw (fun n => hmeas (hRO n).1) (tendsto_lsup_of_monotone (rmax_mono ρs 0)))
      (Eventually.of_forall fun n => (hRO n).2)
  have hρE : s ≤ E (lsup (rmax ρs 0)) := by
    have hlim : Tendsto (fun n : ℕ => E (lsup (rmax ρs 0)) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (E (lsup (rmax ρs 0)))) := by
      have := (tendsto_const_nhds (x := E (lsup (rmax ρs 0)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 : E (ρs n) ≤ E (rmax ρs 0 n) := hEmono _ _ (hmeas (hρsO n).1) (hmeas (hRO n).1)
      fun ω => by have := le_rmax ρs 0 ω n n le_rfl; rwa [Nat.zero_add] at this
    have h2 : E (rmax ρs 0 n) ≤ E (lsup (rmax ρs 0)) := hEmono _ _ (hmeas (hRO n).1)
      (hmeas hρF) fun ω => le_lsup _ n ω
    have h3 := hρsE n
    linarith
  refine ⟨lsup (rmax ρs 0), ⟨hρF, fun ℓ' hℓ' => le_trans (hℓ0 ℓ' hℓ') hρJ⟩, ?_⟩
  rintro ℓ' ⟨hF', hopt'⟩
  set ρ := lsup (rmax ρs 0) with hρ
  have hO' : Opt ℓ' := ⟨hF', hopt' ℓ0 hℓ0F⟩
  have hOm : Opt (fun ω => max (ℓ' ω) (ρ ω)) := hOptmax _ _ hO' ⟨hρF, hρJ⟩
  have hEm : E (fun ω => max (ℓ' ω) (ρ ω)) ≤ E ρ := le_trans (le_csSup hEbdd ⟨_, hOm, rfl⟩) hρE
  have hmm : Measurable (fun ω => max (ℓ' ω) (ρ ω)) := (hmeas hF').max (hmeas hρF)
  have hnn : 0 ≤ᵐ[M.P] fun ω => ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ) :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((lvl_le_iff _ _).1 (le_max_right _ _))
  have hint := (integrable_val M hmm).sub (integrable_val M (hmeas hρF))
  have hzero : ∫ ω, (((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ)) ∂M.P = 0 := by
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))]
    have := integral_nonneg_of_ae hnn
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))] at this
    exact le_antisymm (by linarith) this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω
  have : ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) = ((ρ ω : L.Lvl) : ℝ) := by
    simpa [sub_eq_zero] using hω
  have h2 : max (ℓ' ω) (ρ ω) = ρ ω := Subtype.ext this
  rw [← h2]; exact le_max_left _ _



open Classical in
/-- The sandbox's continuation problems are well posed: for every learning process `F`, agent
preference `u` and `G`-stopping level `h`, the continuation problem from `h` has a largest
solution. -/
theorem sandbox_contWellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel S.G ℓbar) : ContWellPosed S (sandbox ℓbar) := by
  intro F u hu h hh
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  by_cases hhτ : ∀ᵐ ω ∂M.P, h ω ≤ ℓbar ω
  · obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largestC M F.rc hhF hhτ huW
    refine ⟨ρ, ⟨hρF.1.1, hρF.2, fun ℓ' h' hh' => ?_⟩, fun ℓ' h' => ?_⟩
    · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1.1, if_pos hρF.1.2]
      split_ifs with hc
      · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨⟨h', hc⟩, hh'⟩)
      · exact bot_le
    · obtain ⟨hs, hsh, hopt⟩ := h'
      have h1 := hopt ρ hρF.1.1 hρF.2
      rw [agentObj_sandbox F huW hτm hρF.1.1, if_pos hρF.1.2, agentObj_sandbox F huW hτm hs] at h1
      split_ifs at h1 with hc
      · exact hρlarg ℓ' ⟨⟨⟨hs, hc⟩, hsh⟩, fun ℓ'' h'' =>
          le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
      · exact absurd h1 ereal_coe_le_bot
  · set topL : L.Lvl := ⟨L.top, top_mem L⟩
    have hle : ∀ l : L.Lvl, l ≤ topL := fun l => le_top' l
    refine ⟨fun _ => topL, ⟨isStopLevel_const F.F topL, ae_of_all _ fun ω => hle _,
      fun ℓ' h' hh' => ?_⟩, fun ℓ' _ => ae_of_all _ fun ω => hle _⟩
    rw [agentObj_sandbox F huW hτm h', if_neg]
    · exact bot_le
    · intro hc
      apply hhτ
      filter_upwards [hc, hh'] with ω h1 h2 using h2.trans h1

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `min(ℓ, i)` is `F_i`-measurable. -/
lemma measurable_min_val' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : Measurable[F i] (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) := by
  suffices H : ∀ r : ℝ, MeasurableSet[F i] ((fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic H
  intro r
  have e : (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} ∪ {_ω | (i : ℝ) ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, min_le_iff,
      le_min_iff]
    constructor
    · rintro (h | h)
      · by_cases hi : (i : ℝ) ≤ r
        · exact Or.inr hi
        · push Not at hi; exact Or.inl ⟨h, le_trans h hi.le⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
  rw [e]
  exact (measurableSet_stop_real_le hℓ _ i (min_le_right _ _)).union (MeasurableSet.const _)

/-- If `A ∈ F_m` then `A ∩ {m ≤ p} ∈ F_p`. -/
lemma measurableSet_stopSigma_inter_le' {F : Filtration L.Lvl m0} {m p : Ω → L.Lvl}
    (hm : IsStopLevel F m) (hp : IsStopLevel F p) {A : Set Ω}
    (hA : MeasurableSet[stopSigma F m] A) :
    MeasurableSet[stopSigma F p] (A ∩ {ω | m ω ≤ p ω}) := by
  refine measurableSet_stopSigma_of ?_ fun i => ?_
  · have h1 := (measurableSet_stopSigma_iff_aux hm hA).1
    have hmT : Measurable[⨆ t, F t] (fun ω => ((m ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le m r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hm j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hpT : Measurable[⨆ t, F t] (fun ω => ((p ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le p r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hp j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hle' : MeasurableSet[⨆ t, F t] {ω | ((m ω : L.Lvl) : ℝ) ≤ ((p ω : L.Lvl) : ℝ)} := by
      letI : MeasurableSpace Ω := ⨆ t, F t
      exact measurableSet_le hmT hpT
    exact h1.inter hle'
  · have e : A ∩ {ω | m ω ≤ p ω} ∩ {ω | p ω ≤ i} =
        (A ∩ {ω | m ω ≤ i}) ∩ {ω | p ω ≤ i} ∩
          {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hA, hmp⟩, hpi⟩
        have hmi : m ω ≤ i := le_trans hmp hpi
        refine ⟨⟨⟨hA, hmi⟩, hpi⟩, ?_⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)]
        exact (lvl_le_iff _ _).1 hmp
      · rintro ⟨⟨⟨hA, hmi⟩, hpi⟩, h⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)] at h
        exact ⟨⟨hA, (lvl_le_iff _ _).2 h⟩, hpi⟩
    rw [e]
    have hle' : MeasurableSet[F i]
        {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      have h1 := measurable_min_val' hm i
      have h2 := measurable_min_val' hp i
      letI : MeasurableSpace Ω := F i
      exact measurableSet_le h1 h2
    exact ((measurableSet_stopSigma_inter hm hA i).inter (measurableSet_stop_le hp i)).inter hle'


lemma stopSigma_mono' {F : Filtration L.Lvl m0} {σ τ : Ω → L.Lvl} (hσ : IsStopLevel F σ)
    (hτ : IsStopLevel F τ) (hle : ∀ ω, σ ω ≤ τ ω) {A : Set Ω}
    (hA : MeasurableSet[stopSigma F σ] A) : MeasurableSet[stopSigma F τ] A := by
  have := measurableSet_stopSigma_inter_le' hσ hτ hA
  have e : A ∩ {ω | σ ω ≤ τ ω} = A := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]; exact fun _ => hle ω
  rwa [e] at this

/-- Localized tower property: on an `F_ℓ`-measurable event, the realized indirect payoff
`w(µ_ℓ, ℓ)` and the state payoff `w(θ, ℓ)` have the same integral. -/
lemma setIntegral_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) {B : Set Ω}
    (hB : MeasurableSet[stopSigma F ℓ] B) :
    ∫ ω in B, w.ind (belief M F ℓ ω) (ℓ ω) ∂M.P = ∫ ω in B, rv M w ℓ ω ∂M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω in B, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω in B, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← setIntegral_condExp hm hdθ hB]
    exact setIntegral_congr_ae (hm _ hB) (h1.mono fun ω h _ => h.symm)
  have e1 : ∫ ω in B, w.ind (belief M F ℓ ω) (ℓ ω) ∂M.P = ∫ ω in B, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω in B, rv M w ℓ ω ∂M.P =
      ∫ ω in B, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb.integrableOn hdc.integrableOn,
    integral_add hb.integrableOn hdθ.integrableOn, key]

/-- **Stopping immediately is optimal for the principal**, continuation version: if `ρ` is the
largest maximiser of `E[u(θ,ℓ)]` over `F`-stopping levels between `h₀` and `ℓ̄`, then continuing
from `ρ` to any later `F`-stopping level `τ ≤ ℓ̄` never raises the principal's expected payoff. -/
theorem stop_bound_gen {F : Filtration L.Lvl m0} {ℓbar h0 : Ω → L.Lvl}
    (hℓbar : Measurable ℓbar) {g : ℝ → ℝ} (_hgm : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    {ℓs : Ω → L.Lvl} (hsF : IsStopLevel F ℓs) (hsh : ∀ᵐ ω ∂M.P, h0 ω ≤ ℓs ω)
    (hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω)
    (hlarg : ∀ ℓ', IsStopLevel F ℓ' → (∀ᵐ ω ∂M.P, h0 ω ≤ ℓ' ω) → (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) →
      J M (M.v.comp g) ℓs ≤ J M (M.v.comp g) ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓs ω)
    {τ : Ω → L.Lvl} (hτF : IsStopLevel F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    J M M.v τ ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτm : Measurable ℓbar := hℓbar
  have hτm' : Measurable τ := measurable_stop hτF
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (τ ω) with hm_def
  have hmF : IsStopLevel F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hlo.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ τ ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v τ ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then τ ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | τ ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω := hhi.mono fun ω h => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h
    · simp only [hℓ'_def, if_neg hω]; exact le_trans (hmle ω) h
  -- the multiplier `c = g'₊(v(1, m))`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm').sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hℓ'h : ∀ᵐ ω ∂M.P, h0 ω ≤ ℓ' ω := by
    filter_upwards [hsh, hlo] with ω h1 h2
    have hm0 : h0 ω ≤ m ω := le_min h1 (h1.trans h2)
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h1.trans h2
    · simp only [hℓ'_def, if_neg hω]; exact hm0
  have hle' := hlarg ℓ' hℓ'F hℓ'h hℓ'le (by rw [← hJm]; exact hJu)
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : τ ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = τ ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v τ - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm') (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith




lemma isStopLevel_piece2 {F : Filtration L.Lvl m0} {ℓ s : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (hs : IsStopLevel F s) {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[stopSigma F ℓ] A) (hAs : ∀ ω ∈ A, ℓ ω ≤ s ω) :
    IsStopLevel F (fun ω => if ω ∈ A then s ω else ℓ ω) := by
  convert isStopLevel_piece hℓ hs hA hAs using 3

lemma stopSigma_le_of_le {G F : Filtration L.Lvl m0} (hGF : ∀ i, G i ≤ F i) (ℓ : Ω → L.Lvl) :
    stopSigma G ℓ ≤ stopSigma F ℓ := by
  refine MeasurableSpace.generateFrom_mono fun s hs => ⟨?_, fun i => hGF i _ (hs.2 i)⟩
  exact (iSup_mono hGF : (⨆ t, G t) ≤ ⨆ t, F t) s hs.1

lemma isLStar_lstar {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) : IsLStar S F u φ (lstar S F u φ) := by
  classical
  unfold lstar; rw [dif_pos h]; exact h.choose_spec

lemma isContLStar_contLStar {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl} (hh : ∃ ℓ, IsContLStar S F u φ h ℓ) :
    IsContLStar S F u φ h (contLStar S F u φ h) := by
  classical
  unfold contLStar; rw [dif_pos hh]; exact hh.choose_spec

open Classical in
theorem cond_weak_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) (A : Set Ω)
    (hA_F : MeasurableSet[stopSigma F.F h] A) :
    ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (contLStar S F u (sandbox ℓbar) h) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hbel := hbelow F u hu
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hu : M.v.comp g ∈ AgentPrefs M.v := ⟨g, hgm, hgc, rfl⟩
  have hvW := contW_of_principal L M.hv
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  set u := M.v.comp g with hudef
  set ℓφ := lstar S F u φ with hℓφ
  have hL : IsLStar S F u φ ℓφ := isLStar_lstar (hwp F u hu)
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hℓbar F u hu h hh)
  have hφF := hL.1.1
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  -- `ρ ≤ ℓ̄` a.s.
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  have hρlarg : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ρ ≤ J M u ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
    intro ℓ' h1 h2 h3 h4
    refine hρ.2 ℓ' ⟨h1, h2, fun ℓ'' h5 h6 => (hρ.1.2.2 ℓ'' h5 h6).trans ?_⟩
    rw [agentObj_sandbox F huW hτm hρF, if_pos hρb, agentObj_sandbox F huW hτm h1, if_pos h3]
    exact EReal.coe_le_coe_iff.2 h4
  -- the regularized continuation level `ρ' = max ρ h`
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'h : ∀ ω, h ω ≤ ρ' ω := fun ω => le_max_right _ _
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  -- the continuation event
  set E : Set Ω := {ω | h ω < ℓφ ω} with hEdef
  have hE_h : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hφF
  have hE_φ : MeasurableSet[stopSigma F.F ℓφ] E := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E ∩ {ω | h ω ≤ ℓφ ω} = E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hEdef, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hE_h
  -- step 1: `ρ' ≤ ℓφ` on `E`
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ E then max (ℓφ ω) (ρ' ω) else ℓφ ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece2 hφF (isStopLevel_max hφF hρ'F) hE_φ fun ω _ => le_max_left _ _
  set mm : Ω → L.Lvl := fun ω => min (ℓφ ω) (ρ' ω) with hmmdef
  have hmmF : IsStopLevel F.F mm := isStopLevel_min hφF hρ'F
  have hE_m : MeasurableSet[stopSigma F.F mm] Eᶜ := by
    have h0F : IsStopLevel F.F (fun ω => min (h ω) (ℓφ ω)) := isStopLevel_min hhF hφF
    have h1 := lt_mem_stopSigma hfin h0F hφF
    have e : {ω | min (h ω) (ℓφ ω) < ℓφ ω} = E := by
      ext ω; simp only [mem_setOf_eq, hEdef, min_lt_iff, lt_irrefl, or_false]
    rw [e] at h1
    exact (stopSigma_mono' h0F hmmF (fun ω =>
      le_min (min_le_right _ _) ((min_le_left _ _).trans (hρ'h ω))) h1).compl
  set ℓ0 : Ω → L.Lvl := fun ω => if ω ∈ Eᶜ then ρ' ω else mm ω with hℓ0def
  have hℓ0F : IsStopLevel F.F ℓ0 := by
    exact isStopLevel_piece2 hmmF hρ'F hE_m fun ω _ => min_le_right _ _
  have hℓ0h : ∀ ω, h ω ≤ ℓ0 ω := by
    intro ω
    by_cases hω : ω ∈ Eᶜ
    · simp only [hℓ0def, if_pos hω]; exact hρ'h ω
    · simp only [hℓ0def, if_neg hω]
      exact le_min (le_of_lt (not_not.1 hω)) (hρ'h ω)
  have hℓ0b : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω := by
    filter_upwards [hρ'b] with ω h1
    by_cases hω : ω ∈ Eᶜ
    · simp only [hℓ0def, if_pos hω]; exact h1
    · simp only [hℓ0def, if_neg hω]; exact (min_le_right _ _).trans h1
  have hJ0 : J M u ℓ0 ≤ J M u ρ' := by
    rw [hJρ']; exact hρopt ℓ0 hℓ0F (ae_of_all _ hℓ0h) hℓ0b
  have hsum : J M u ℓ1 + J M u ℓ0 = J M u ℓφ + J M u ρ' := by
    unfold J
    rw [← integral_add (integrable_rv M huW (measurable_stop hℓ1F))
      (integrable_rv M huW (measurable_stop hℓ0F)),
      ← integral_add (integrable_rv M huW (measurable_stop hφF))
      (integrable_rv M huW (measurable_stop hρ'F))]
    congr 1; funext ω
    by_cases hω : ω ∈ E
    · have hc : ω ∉ Eᶜ := fun h' => h' hω
      have := rv_max_min M u ℓφ ρ' ω
      simp only [rv] at this ⊢
      simp only [hℓ1def, hℓ0def, if_pos hω, if_neg hc]
      exact this
    · have hc : ω ∈ Eᶜ := hω
      simp only [rv, hℓ1def, hℓ0def, if_neg hω, if_pos hc]
      try ring
  have hJ1 : J M u ℓφ ≤ J M u ℓ1 := by linarith
  have hφeq : ∀ᵐ ω ∂M.P, φ (ℓ1 ω) ω ≤ φ (ℓφ ω) ω := by
    filter_upwards [hdec, hρ'b] with ω hf h1
    by_cases hω : ω ∈ E
    · simp only [hℓ1def, if_pos hω]
      rcases le_total (ℓφ ω) (ρ' ω) with hc | hc
      · rw [max_eq_right hc]; exact hf _ _ hω hc h1
      · rw [max_eq_left hc]
    · rw [show ℓ1 ω = ℓφ ω from if_neg hω]
  have hobj : agentObj S F u φ ℓφ ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓ1F (phi_stop_measurable hφp F hℓ1F),
      agentObj_eq F huW hφF (phi_stop_measurable hφp F hφF),
]
    exact add_le_add (EReal.coe_le_coe_iff.2 hJ1)
      (eExp_mono_ae M.P (hφeq.mono fun ω h1 => EReal.neg_le_neg_iff.2 h1))
  have hle1 := hL.2 ℓ1 ⟨hℓ1F, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans hobj⟩
  have hρφ : ∀ᵐ ω ∂M.P, ω ∈ E → ρ' ω ≤ ℓφ ω := by
    filter_upwards [hle1] with ω h1 hω
    simp only [hℓ1def, if_pos hω] at h1
    exact (le_max_right _ _).trans h1
  -- step 2: the principal prefers stopping at `ρ'`
  set B : Set Ω := A ∩ E with hBdef
  have hB_h : MeasurableSet[stopSigma F.F h] B := hA_F.inter hE_h
  have hB_ρ' : MeasurableSet[stopSigma F.F ρ'] B := stopSigma_mono' hhF hρ'F hρ'h hB_h
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB_h
  set τ : Ω → L.Lvl := fun ω => if ω ∈ B then max (ρ' ω) (ℓφ ω) else ρ' ω with hτdef
  have hτF : IsStopLevel F.F τ := by
    exact isStopLevel_piece2 hρ'F (isStopLevel_max hρ'F hφF) hB_ρ' fun ω _ => le_max_left _ _
  have hτb : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω := by
    filter_upwards [hρ'b, hbel] with ω h1 h2
    by_cases hω : ω ∈ B
    · simp only [hτdef, if_pos hω]; exact max_le h1 h2
    · simp only [hτdef, if_neg hω]; exact h1
  have hstop := stop_bound_gen hτm hgm hgc hρ'F (ae_of_all _ hρ'h) hρ'b
    (fun ℓ' h1 h2 h3 h4 => by
      have := hρlarg ℓ' h1 h2 h3 (by rw [← hJρ']; exact h4)
      filter_upwards [this, hρ'eq] with ω a b; rw [b]; exact a)
    hτF (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ B
      · simp only [hτdef, if_pos hω]; exact le_max_left _ _
      · simp only [hτdef, if_neg hω]; exact le_rfl) hτb
  have hdiff := J_diff_C M hvW (measurable_stop hτF) (measurable_stop hρ'F) (C := B)
    (ℓ1' := ℓφ) (ℓ2' := ρ')
    (ae_of_all _ fun ω hω => by simp only [hτdef, if_neg hω])
    (by filter_upwards [hρφ] with ω h1 hω
        simp only [hτdef, if_pos hω]; exact max_eq_right (h1 hω.2))
    (ae_of_all _ fun _ _ => rfl)
  have hint : ∫ ω, B.indicator (fun ω => rv M M.v ℓφ ω - rv M M.v ρ' ω) ω ∂M.P ≤ 0 := by
    linarith
  rw [integral_indicator hBm, integral_sub (integrable_rv M hvW (measurable_stop hφF)).integrableOn
    (integrable_rv M hvW (measurable_stop hρ'F)).integrableOn] at hint
  -- step 3: back to realized payoffs
  have hBφ : MeasurableSet[stopSigma F.F ℓφ] B := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hA_F
    have e : (A ∩ {ω | h ω ≤ ℓφ ω}) ∩ E = B := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hBdef, hEdef]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, le_of_lt h1.2⟩, h1.2⟩⟩
    rw [← e]; exact this.inter hE_φ
  have hBρ : MeasurableSet[stopSigma F.F ρ] (B ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hB_h
  have hBae : (B ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P = ∫ ω in B, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hBφ
  have L2 : ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P = ∫ ω in B, rv M M.v ρ ω ∂M.P := by
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ,
      setIntegral_congr_set hBae]
  have e : ∫ ω in B, rv M M.v ρ ω ∂M.P = ∫ ω in B, rv M M.v ρ' ω ∂M.P :=
    setIntegral_congr_ae hBm (hρ'eq.mono fun ω h1 _ => by simp only [rv, h1])
  show ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P ≤
    ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P
  rw [L1, L2, e]; linarith

open Classical in
/-- **Conditional weak dominance by the sandbox** (the weak half of the inductive step in the
proof of Theorem 3, p. 71, following Lemma 8): if the agent never stops above `ℓ̄` under `φ` and
`φ` is pathwise nonincreasing on `(h, ℓ̄]`, then on the continuation event `{ℓ*(φ) > h}` the sandbox's continuation
from `h` yields the principal a weakly higher payoff on every `G_h`-event. -/
theorem cond_weak {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω) :
    CondWeakDom S φ (sandbox ℓbar) h (contEvent S φ h) :=
  fun F u hu A hA => cond_weak_core hℓbar hfin hφp hwp hbelow hh hhb hdec F u hu A
    (stopSigma_le_of_le F.finer h _ hA)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in
/-- **Conditional strict dominance by the sandbox** (the strict half of the inductive step in the
proof of Theorem 3, p. 71): if, in addition, the transfer at `h` exceeds the transfer at `ℓ̄` by
at least `d > 0` on a positive-probability `G`-event `D ⊆ {h < ℓ̄}`, then the sandbox conditionally
dominates `φ` at `h` on the continuation event. The adversary reveals `D ∩ {θ = 0}` at `h` to the
agent `U = εV`. -/
theorem cond_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDpos : M.P D ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hD : ∀ ω ∈ D, h ω < ℓbar ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ((((φ (ℓbar ω) ω).toReal + d : ℝ)) : EReal) ≤ φ (h ω) ω) :
    CondDom S φ (sandbox ℓbar) h (contEvent S φ h) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2
  refine ⟨cond_weak hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb hdec, ?_⟩
  -- constants
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by
    have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  -- the revealed event
  have hDm : MeasurableSet D := S.G.le topL _ hDG
  set C : Set Ω := D ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hDm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCD : ∀ ω ∈ C, ω ∈ D := fun ω h => h.1
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1
    ((le_iSup (fun l => S.G l) topL : S.G topL ≤ ⨆ l, S.G l) D hDG) hDpos
  set F : Learning S := revealL S hfin hh hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  have hhF := hFG hh
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hh hCm hφF
  -- optimality of `ℓ̄` on the principal's information
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1
  -- the agent does not stop before `h`
  have hge : ∀ᵐ ω ∂M.P, h ω ≤ ℓφ ω := by
    refine ge_of_lstar2 huW hfin hL hhF (hFG hbarG) hhb hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓφ ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hh).compl)
        (fun ω _ => (min_le_right _ _).trans (hhb ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h' : ℓφ ω < h ω
      · have hmm : min (ℓφ ω) (h ω) = ℓφ ω := min_eq_left h'.le
        simp [h', hmm]
      · have hmm : min (ℓφ ω) (h ω) = h ω := min_eq_right (not_lt.1 h')
        simp [h', hmm]
    exact hGopt _ hstop
  have hle : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := hbelow F u hu
  -- the agent continues past `h` on `C`
  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hB0h : MeasurableSet[stopSigma F.F h] (C ∩ {ω | h ω < ℓφ ω}ᶜ) := hC_h.inter hE_h.compl
  set B0 : Set Ω := (C ∩ {ω | h ω < ℓφ ω}ᶜ) ∩ {ω | h ω ≤ ℓφ ω} with hB0def
  have hB0φ : MeasurableSet[stopSigma F.F ℓφ] B0 := measurableSet_stopSigma_inter_le' hhF hφF hB0h
  have hB0m : MeasurableSet B0 := stopSigma_le _ _ _ hB0φ
  have hB0eq : ∀ ω ∈ B0, ℓφ ω = h ω := fun ω hω =>
    le_antisymm (not_lt.1 hω.1.2) hω.2
  set P2 : Ω → L.Lvl := fun ω => if ω ∈ B0 then ℓbar ω else ℓφ ω with hP2def
  have hP2F : IsStopLevel F.F P2 :=
    isStopLevel_piece2 hφF (hFG hbarG) hB0φ fun ω hω => (hB0eq ω hω).le.trans (hhb ω)
  have hopt := hL.1.2 P2 hP2F
  rw [agentObj_eq F huW hP2F (hmeasF _ hP2F), agentObj_eq F huW hφF (hmeasF _ hφF)] at hopt
  set X : Ω → EReal := fun ω => -φ (ℓφ ω) ω with hXdef
  have hXm : Measurable X := (hmeasF _ hφF).neg
  -- finiteness of the transfer term
  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  have hbarobj : agentObj S F u φ ℓbar = ((J M u ℓbar + ∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) :
      EReal) := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    rfl
  have hXbot : eExp M.P X ≠ ⊥ := by
    intro hb
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [hbarobj, agentObj_eq F huW hφF (hmeasF _ hφF)] at h1
    change _ ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X at h1
    rw [hb, EReal.add_bot] at h1
    exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hXtop : eExp M.P X ≠ ⊤ := by
    have h1 : eExp M.P X ≤ ((∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_eq_coe_of_ae M.P hτI.neg hτc))
      filter_upwards [hpath, hle] with ω h1 h2
      exact EReal.neg_le_neg_iff.2 (h1 _ h2)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  set r : ℝ := (eExp M.P X).toReal
  have hr : eExp M.P X = (r : EReal) := (EReal.coe_toReal hXtop hXbot).symm
  -- transfer gain on `B0`
  have hY : ∀ᵐ ω ∂M.P, ((B0.indicator (fun _ => d) ω : ℝ) : EReal) + X ω ≤ -φ (P2 ω) ω := by
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ B0
    · rw [indicator_of_mem hω]
      have hD' := hD ω (hCD ω hω.1.1)
      simp only [hXdef, hP2def, if_pos hω, hB0eq ω hω]
      set x := (φ (ℓbar ω) ω).toReal
      rw [hD'.2.1]
      have h3 := hD'.2.2
      have h4 : -φ (h ω) ω ≤ ((-(x + d) : ℝ) : EReal) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h3
      calc ((d : ℝ) : EReal) + -φ (h ω) ω ≤ ((d : ℝ) : EReal) + ((-(x + d) : ℝ) : EReal) :=
            add_le_add le_rfl h4
        _ = -((x : ℝ) : EReal) := by rw [← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring
    · rw [indicator_of_notMem hω]
      simp only [hXdef, hP2def, if_neg hω, EReal.coe_zero, zero_add, le_refl]
  have hYe : ((d * M.P.real B0 : ℝ) : EReal) + eExp M.P X ≤ eExp M.P (fun ω => -φ (P2 ω) ω) := by
    have h1 := eExp_add_real M.P ((integrable_const d).indicator hB0m) hXm
    rw [integral_indicator_const _ hB0m, smul_eq_mul, mul_comm] at h1
    rw [← h1]; exact eExp_mono_ae M.P hY
  -- utility loss on `B0`
  have hJ2 : J M u ℓφ - d / 2 * M.P.real B0 ≤ J M u P2 := by
    have hdiff := J_diff_C M huW (measurable_stop hP2F) hℓφm (C := B0) (ℓ1' := ℓbar) (ℓ2' := ℓφ)
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, B0.indicator (fun _ => -(d / 2)) ω ∂M.P ≤
        ∫ ω, B0.indicator (fun ω => rv M u ℓbar ω - rv M u ℓφ ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hB0m)
        (((integrable_rv M huW hτm).sub (integrable_rv M huW hℓφm)).indicator hB0m) fun ω => ?_
      by_cases hω : ω ∈ B0
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1.1),
          rv_zero u (hCθ ω hω.1.1), hub, hub]
        have := hC1 (ℓφ ω) (ℓbar ω)
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hB0m, smul_eq_mul] at hlow
    linarith
  have hB0null : M.P.real B0 = 0 := by
    have h1 : ((J M u ℓφ - d / 2 * M.P.real B0 : ℝ) : EReal) + (((d * M.P.real B0 : ℝ) : EReal) +
        eExp M.P X) ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X :=
      (add_le_add (EReal.coe_le_coe_iff.2 hJ2) hYe).trans hopt
    rw [hr, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have := measureReal_nonneg (μ := M.P) (s := B0)
    nlinarith
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    have h0 : M.P B0 = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0null
      exact hB0null.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hge] with ω h1 h2 hω
    by_contra hc
    exact h1 ⟨⟨hω, hc⟩, h2⟩
  -- the sandbox continuation stops at `h` on `C`
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hbarG F u hu h hh)
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  set Q : Set Ω := C ∩ {ω | h ω < ρ' ω} with hQdef
  have hQh : MeasurableSet[stopSigma F.F h] Q := hC_h.inter (lt_mem_stopSigma hfin hhF hρ'F)
  have hQm : MeasurableSet Q := stopSigma_le _ _ _ hQh
  set P3 : Ω → L.Lvl := fun ω => if ω ∈ Qᶜ then ρ' ω else h ω with hP3def
  have hP3F : IsStopLevel F.F P3 :=
    isStopLevel_piece2 hhF hρ'F hQh.compl fun ω _ => le_max_right _ _
  have hJ3 : J M u P3 ≤ J M u ρ := by
    refine hρopt P3 hP3F (ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact le_max_right _ _
      · simp only [hP3def, if_neg hω]; exact le_rfl
    · filter_upwards [hρ'b] with ω h1
      by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact h1
      · simp only [hP3def, if_neg hω]; exact hhb ω
  have hQnull : M.P.real Q = 0 := by
    have hdiff := J_diff_C M huW (measurable_stop hP3F) (measurable_stop hρ'F) (C := Q)
      (ℓ1' := h) (ℓ2' := ρ')
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_pos (show ω ∈ Qᶜ from hω)])
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_neg (show ω ∉ Qᶜ from fun h' => h' hω)])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, Q.indicator (fun _ => ε * m0) ω ∂M.P ≤
        ∫ ω, Q.indicator (fun ω => rv M u h ω - rv M u ρ' ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hQm)
        (((integrable_rv M huW (measurable_stop hhF)).sub
          (integrable_rv M huW (measurable_stop hρ'F))).indicator hQm) fun ω => ?_
      by_cases hω : ω ∈ Q
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1),
          rv_zero u (hCθ ω hω.1), hub, hub]
        have := hbgap (h ω) (ρ' ω) hω.2
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hQm, smul_eq_mul] at hlow
    rw [hJρ'] at hdiff
    have := measureReal_nonneg (μ := M.P) (s := Q)
    have h2 : 0 ≤ ε * m0 := by positivity
    have h3 : M.P.real Q * (ε * m0) ≤ 0 := by linarith
    have h4 : 0 < ε * m0 := by positivity
    nlinarith
  have hρC : ∀ᵐ ω ∂M.P, ω ∈ C → ρ ω = h ω := by
    have h0 : M.P Q = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQnull
      exact hQnull.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hρh, hρ'eq] with ω h1 h2 h3 hω
    have : ¬ h ω < ρ' ω := fun hc => h1 ⟨hω, hc⟩
    rw [← h3]; exact le_antisymm (not_lt.1 this) (le_max_right _ _)
  -- the strict inequality on the whole continuation event
  refine ⟨F, u, hu, univ, MeasurableSet.univ, ?_⟩
  set E' : Set Ω := {ω | h ω < ℓφ ω} with hE'def
  change ∫ ω in univ ∩ E', princRV M F.F ℓφ ω ∂M.P < ∫ ω in univ ∩ E', princRV M F.F ρ ω ∂M.P
  rw [univ_inter]
  have hE'm : MeasurableSet E' := stopSigma_le _ _ _ hE_h
  have hI1 : Integrable (princRV M F.F ℓφ) M.P := integrable_ind_belief M hφF hvW
  have hI2 : Integrable (princRV M F.F ρ) M.P := integrable_ind_belief M hρF hvW
  rw [← integral_inter_add_diff hCm hI1.integrableOn, ← integral_inter_add_diff hCm hI2.integrableOn]
  -- weak part off `C`
  have hweak := cond_weak_core hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb hdec F u hu Cᶜ hC_h.compl
  have eset : Cᶜ ∩ contEvent S φ h F u = E' \ C := by
    ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, contEvent, mem_setOf_eq, hE'def]
    tauto
  rw [eset] at hweak
  -- strict part on `C`
  have hE'φ : MeasurableSet[stopSigma F.F ℓφ] E' := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E' ∩ {ω | h ω ≤ ℓφ ω} = E' := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hECφ : MeasurableSet[stopSigma F.F ℓφ] (E' ∩ C) := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hφF hC_h
    have e : E' ∩ (C ∩ {ω | h ω ≤ ℓφ ω}) = E' ∩ C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def]
      exact ⟨fun h2 => ⟨h2.1, h2.2.1⟩, fun h2 => ⟨h2.1, h2.2, le_of_lt h2.1⟩⟩
    rw [← e]; exact hE'φ.inter h1
  have hECh : MeasurableSet[stopSigma F.F h] (E' ∩ C) := hE_h.inter hC_h
  have hECρ : MeasurableSet[stopSigma F.F ρ] ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hECh
  have hECm : MeasurableSet (E' ∩ C) := hE'm.inter hCm
  have hBae : ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] (E' ∩ C : Set Ω) := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in E' ∩ C, princRV M F.F ℓφ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hECφ
  have L2 : ∫ ω in E' ∩ C, princRV M F.F ρ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ρ ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hECρ,
      setIntegral_congr_set hBae]
  have hpt : ∀ᵐ ω ∂M.P, ω ∈ E' ∩ C → rv M M.v ℓφ ω ≤ rv M M.v ρ ω - m0 := by
    filter_upwards [hρC] with ω h1 hω
    rw [rv_zero M.v (hCθ ω hω.2), rv_zero M.v (hCθ ω hω.2), h1 hω.2]
    have := hbgap (h ω) (ℓφ ω) hω.1
    linarith
  have hrvI : ∀ t : Ω → L.Lvl, Measurable t → IntegrableOn (rv M M.v t) (E' ∩ C) M.P :=
    fun t ht => (integrable_rv M hvW ht).integrableOn
  have hstrict1 : ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P ≤
      ∫ ω in E' ∩ C, (rv M M.v ρ ω - m0) ∂M.P :=
    setIntegral_mono_on_ae (hrvI _ hℓφm) ((hrvI _ (measurable_stop hρF)).sub
      (integrable_const m0).integrableOn) hECm hpt
  rw [integral_sub (hrvI _ (measurable_stop hρF)) (integrable_const m0).integrableOn,
    setIntegral_const, smul_eq_mul] at hstrict1
  have hPEC : 0 < M.P.real (E' ∩ C) := by
    have hae : (E' ∩ C : Set Ω) =ᵐ[M.P] C := by
      filter_upwards [hcont] with ω h1
      exact propext ⟨fun h2 => h2.2, fun h2 => ⟨h1 h2, h2⟩⟩
    rw [measureReal_def, measure_congr hae]
    exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have hm0' : 0 < M.P.real (E' ∩ C) * m0 := mul_pos hPEC hm0
  linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- A time-consistent dually-robust mechanism has no strict drop between a fixed level `a` and
`ℓ̄`, provided it is already flat strictly above `a`. -/
theorem no_drop {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) (a : L.Lvl)
    (hIH : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω) :
    ∀ᵐ ω ∂M.P, a < ℓbar ω → φ a ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  set h : Ω → L.Lvl := fun ω => min a (ℓbar ω) with hhdef
  have hh : IsStopLevel S.G h := isStopLevel_min (isStopLevel_const S.G a) hbarG
  have hhb : ∀ ω, h ω ≤ ℓbar ω := fun ω => min_le_right _ _
  have hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω →
      φ l2 ω ≤ φ l1 ω := by
    filter_upwards [hIH] with ω hω l1 l2 h1 h2 h3
    have ha : a < ℓbar ω := by
      by_contra hc
      have : h ω = ℓbar ω := min_eq_right (not_lt.1 hc)
      exact absurd (h1.trans_le (h2.trans h3)) (by rw [this]; exact lt_irrefl _)
    have hha : h ω = a := min_eq_left ha.le
    rw [hha] at h1
    rw [hω l2 (h1.trans_le h2) h3, hω l1 h1 (h2.trans h3)]
  -- measurability of the drop events
  have hφa : Measurable[S.G topL] (φ a) := (hφ.1.1.1 a).mono (S.G.mono (le_top' a)) le_rfl
  have hφb : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_measG hφ.1.2.1 hbarG
  have hbm : Measurable[S.G topL] ℓbar := measurable_top_of_stop' hbarG
  set D : ℕ → Set Ω := fun k => {ω | a < ℓbar ω} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
    {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
  have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
    intro k
    refine ((?_ : MeasurableSet[S.G topL] {ω | a < ℓbar ω}).inter
      ((hφb (measurableSet_singleton ⊤).compl).inter (hφb (measurableSet_singleton ⊥).compl))).inter ?_
    · exact hbm measurableSet_Ioi
    · exact measurableSet_le (Measurable.coe_real_ereal
        (hφb.ereal_toReal.add measurable_const)) hφa
  have hD0 : ∀ k, M.P (D k) = 0 := by
    intro k
    by_contra hpos
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcd := cond_strict hℓbar huniq hp0 hp1 hfin hφ hninf hτf hh hhb hdec (hDm k) hpos hk
      (fun ω hω => by
        have hha : h ω = a := min_eq_left hω.1.1.le
        refine ⟨by rw [hha]; exact hω.1.1, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
        rw [hha]; exact hω.2)
    exact (hTC h hh).2 ⟨sandbox ℓbar, sandbox_inPhi_v2 hbarG, sandbox_contWellPosed hbarG, hcd⟩
  have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
    measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
  filter_upwards [hU, hτf, hpath] with ω hω hf hp ha
  by_contra hne
  have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_le_of_ne (hp a ha.le) (Ne.symm hne)
  set x := (φ (ℓbar ω) ω).toReal
  have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
  apply hω
  refine mem_iUnion.2 ?_
  by_cases htop : φ a ω = ⊤
  · exact ⟨0, ⟨⟨ha, hf⟩, by show _ ≤ φ a ω; rw [htop]; exact le_top⟩⟩
  have hbot : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
  set y := (φ a ω).toReal
  have hy : φ a ω = (y : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hy, hx] at hgt
  have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
  refine ⟨k, ⟨⟨ha, hf⟩, ?_⟩⟩
  show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
  rw [hy]
  refine EReal.coe_le_coe_iff.2 ?_
  have hyx : 0 < y - x := sub_pos.2 hxy
  have : 1 / ((k : ℝ) + 1) ≤ y - x := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hyx] at hk
    nlinarith
  linarith

/-- **Uniqueness part of Theorem 3** (finite `L`, `ℓ̄ ≠ L̄` with positive probability): a
time-consistent dually-robust mechanism without infinite subsidies is flat up to `ℓ̄`. -/
theorem flat_of_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) :
    ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a ≤ l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih =>
    have hIH : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, a < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
      have hb : ∀ b : L.Lvl, ∀ᵐ ω ∂M.P, a < b → ∀ l : L.Lvl, b ≤ l → l ≤ ℓbar ω →
          φ l ω = φ (ℓbar ω) ω := by
        intro b
        by_cases hab : a < b
        · filter_upwards [ih b hab] with ω hω _ using hω
        · exact Eventually.of_forall fun ω h => absurd h hab
      filter_upwards [ae_all_iff.2 hb] with ω hω l hl1 hl2
      exact hω l hl1 l le_rfl hl2
    have h1 := no_drop hℓbar huniq hp0 hp1 hfin hφ hninf hτf hTC a hIH
    filter_upwards [hIH, h1] with ω hω h2 l hl1 hl2
    rcases eq_or_lt_of_le hl1 with h | h
    · subst h
      rcases eq_or_lt_of_le hl2 with h' | h'
      · rw [h']
      · exact h2 h'
    · exact hω l h hl2

/-- **Uniqueness part of Theorem 3** (finite `L`, `ℓ̄ ≠ L̄` with positive probability). -/
theorem equiv_of_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hTC : TimeConsistent_v2 S φ) : EquivMech S φ (sandbox ℓbar) := by
  refine ⟨fun ω => (φ L.bot ω).toReal, (hφ.1.1.1 L.bot).ereal_toReal, fun s _ => ?_⟩
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).1
  filter_upwards [flat_of_tc hℓbar huniq hp0 hp1 hfin hφ hninf hτf hTC L.bot,
    hτf, hlim] with ω hflat hf hl
  have hb : φ L.bot ω = φ (ℓbar ω) ω := hflat L.bot le_rfl (bot_le' _)
  by_cases hs : s ω ≤ ℓbar ω
  · rw [hflat (s ω) (bot_le' _) hs, hb]
    simp only [sandbox, if_pos hs, zero_add]
    exact (EReal.coe_toReal hf.1 hf.2).symm
  · rw [hl (s ω) (not_le.1 hs)]
    simp only [sandbox, if_neg hs]
    exact (EReal.top_add_coe _).symm

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- Pathwise: option + finiteness at `ℓ̄` + limit at `L̄ > ℓ̄` + regularity ⇒ nonincreasing up
to `ℓ̄`. -/
lemma dec_of_regular_path {f : L.Lvl → EReal} {b0 t : L.Lvl} (hbt : b0 < t) (ht : f t = ⊤)
    (hb : f b0 ≠ ⊤) (hopt : ∀ l, l ≤ b0 → f b0 ≤ f l)
    (hreg : SinglePeaked f ∨ SingleDipped f) :
    ∀ a b : L.Lvl, a ≤ b → b ≤ b0 → f b ≤ f a := by
  intro a b hab hb0
  rcases hreg with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · -- single-peaked
    have hm : b0 < m := by
      by_contra hc
      have : f t ≤ f b0 := hm2 (not_lt.1 hc) ((not_lt.1 hc).trans hbt.le) hbt.le
      rw [ht] at this; exact hb (top_le_iff.1 this)
    have h1 : f b ≤ f b0 := hm1 (hb0.trans hm.le) hm.le hb0
    exact h1.trans (hopt a (hab.trans hb0))
  · -- single-dipped
    by_cases hbm : b ≤ m
    · exact hm1 (hab.trans hbm) hbm hab
    · have hmb : m ≤ b := (not_le.1 hbm).le
      exact (hm2 hmb (hmb.trans hb0) hb0).trans (hopt a (hab.trans hb0))

/-- **Theorem 2, second part, finite `L`.** -/
theorem thm2_part2_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hlt : ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hreg : IsRegular S φ) (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ := by
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = topL := by
    intro h
    have h2 : ∀ᵐ ω ∂M.P, False := by
      filter_upwards [h, hlt] with ω h1 h2
      rw [h1] at h2; exact lt_irrefl _ h2
    have := measure_eq_zero_iff_ae_notMem.2 (h2.mono fun ω h => h.elim : ∀ᵐ ω ∂M.P, ω ∉ univ)
    simp at this
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).1
  have hf := fin_bar hℓbar huniq hφ hninf hnt
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hf (isStopLevel_const S.G l)
  have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
    filter_upwards [hlim, hf, hpath, hreg, hlt] with ω hl hf hp hr ht
    have hbt : ℓbar ω < topL := ht
    exact dec_of_regular_path hbt (hl topL hbt) hf.1 hp hr
  exact lemma8_dominance hℓbar.1.1 hp0 hp1 hφ.1 hlim hdec hf hneq

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}


open Classical in
/-- The reveal construction of `cond_strict`, unconditional form: the sandbox yields a strictly
higher payoff than `φ` for the learning process revealing `D ∩ {θ = 0}` at `h` and `U = εV`. -/
theorem outcome_strict {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    {D : Set Ω} (hDG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] D) (hDpos : M.P D ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hD : ∀ ω ∈ D, h ω < ℓbar ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ((((φ (ℓbar ω) ω).toReal + d : ℝ)) : EReal) ≤ φ (h ω) ω) :
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v,
      outcome S F u φ < outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hτI : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓbar, hbarG⟩)
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω :=
    (corollary1_finite hℓbar huniq hfin hp0 hp1 hφ hninf).2
  -- constants
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by
    have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  -- the revealed event
  have hDm : MeasurableSet D := S.G.le topL _ hDG
  set C : Set Ω := D ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hDm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCD : ∀ ω ∈ C, ω ∈ D := fun ω h => h.1
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1
    ((le_iSup (fun l => S.G l) topL : S.G topL ≤ ⨆ l, S.G l) D hDG) hDpos
  set F : Learning S := revealL S hfin hh hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.1.2.1 F h
  have hhF := hFG hh
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hh hCm hφF
  -- optimality of `ℓ̄` on the principal's information
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) u hu
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓG hLG
  have hGopt : ∀ ℓ', IsStopLevel S.G ℓ' →
      ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤
        ((J M u ℓbar : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓbar ω) ω) := by
    intro ℓ' hℓ'
    have h1 := hLG.1.2 ℓ' hℓ'
    have hGstop : ∀ ℓ'', IsStopLevel S.G ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
      fun ℓ'' h => phi_stop_measurable hφ.1.2.1 (noInfo S) h
    rw [agentObj_eq (noInfo S) huW hℓ' (hGstop _ hℓ'),
      agentObj_eq (noInfo S) huW hLG.1.1 (hGstop _ hLG.1.1)] at h1
    have eJ : J M u ℓG = J M u ℓbar := integral_congr_ae (by
      filter_upwards [hGe] with ω hω; simp only [rv, hω])
    have eΨ : eExp M.P (fun ω => -φ (ℓG ω) ω) = eExp M.P (fun ω => -φ (ℓbar ω) ω) :=
      eExp_congr_ae M.P (by filter_upwards [hGe] with ω hω; simp only [hω])
    rwa [eJ, eΨ] at h1
  -- the agent does not stop before `h`
  have hge : ∀ᵐ ω ∂M.P, h ω ≤ ℓφ ω := by
    refine ge_of_lstar2 huW hfin hL hhF (hFG hbarG) hhb hmeasF hτI hτf ?_
    intro B hB
    have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓφ ω else ℓbar ω) := by
      have hpc := isStopLevel_piece hminG hbarG ((lt_mem_stopSigma hfin hminG hh).compl)
        (fun ω _ => (min_le_right _ _).trans (hhb ω))
      convert hpc using 1
      funext ω
      subst hB
      by_cases h' : ℓφ ω < h ω
      · have hmm : min (ℓφ ω) (h ω) = ℓφ ω := min_eq_left h'.le
        simp [h', hmm]
      · have hmm : min (ℓφ ω) (h ω) = h ω := min_eq_right (not_lt.1 h')
        simp [h', hmm]
    exact hGopt _ hstop
  have hle : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := hbelow F u hu
  -- the agent continues past `h` on `C`
  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hB0h : MeasurableSet[stopSigma F.F h] (C ∩ {ω | h ω < ℓφ ω}ᶜ) := hC_h.inter hE_h.compl
  set B0 : Set Ω := (C ∩ {ω | h ω < ℓφ ω}ᶜ) ∩ {ω | h ω ≤ ℓφ ω} with hB0def
  have hB0φ : MeasurableSet[stopSigma F.F ℓφ] B0 := measurableSet_stopSigma_inter_le' hhF hφF hB0h
  have hB0m : MeasurableSet B0 := stopSigma_le _ _ _ hB0φ
  have hB0eq : ∀ ω ∈ B0, ℓφ ω = h ω := fun ω hω =>
    le_antisymm (not_lt.1 hω.1.2) hω.2
  set P2 : Ω → L.Lvl := fun ω => if ω ∈ B0 then ℓbar ω else ℓφ ω with hP2def
  have hP2F : IsStopLevel F.F P2 :=
    isStopLevel_piece2 hφF (hFG hbarG) hB0φ fun ω hω => (hB0eq ω hω).le.trans (hhb ω)
  have hopt := hL.1.2 P2 hP2F
  rw [agentObj_eq F huW hP2F (hmeasF _ hP2F), agentObj_eq F huW hφF (hmeasF _ hφF)] at hopt
  set X : Ω → EReal := fun ω => -φ (ℓφ ω) ω with hXdef
  have hXm : Measurable X := (hmeasF _ hφF).neg
  -- finiteness of the transfer term
  have hτc : ∀ᵐ ω ∂M.P, -φ (ℓbar ω) ω = ((-(φ (ℓbar ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hτf] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  have hbarobj : agentObj S F u φ ℓbar = ((J M u ℓbar + ∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) :
      EReal) := by
    rw [agentObj_eq F huW (hFG hbarG) (hmeasF _ (hFG hbarG)),
      eExp_eq_coe_of_ae M.P hτI.neg hτc, ← EReal.coe_add]
    rfl
  have hXbot : eExp M.P X ≠ ⊥ := by
    intro hb
    have h1 := hL.1.2 ℓbar (hFG hbarG)
    rw [hbarobj, agentObj_eq F huW hφF (hmeasF _ hφF)] at h1
    change _ ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X at h1
    rw [hb, EReal.add_bot] at h1
    exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hXtop : eExp M.P X ≠ ⊤ := by
    have h1 : eExp M.P X ≤ ((∫ ω, -(φ (ℓbar ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      refine (eExp_mono_ae M.P ?_).trans (le_of_eq (eExp_eq_coe_of_ae M.P hτI.neg hτc))
      filter_upwards [hpath, hle] with ω h1 h2
      exact EReal.neg_le_neg_iff.2 (h1 _ h2)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  set r : ℝ := (eExp M.P X).toReal
  have hr : eExp M.P X = (r : EReal) := (EReal.coe_toReal hXtop hXbot).symm
  -- transfer gain on `B0`
  have hY : ∀ᵐ ω ∂M.P, ((B0.indicator (fun _ => d) ω : ℝ) : EReal) + X ω ≤ -φ (P2 ω) ω := by
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ B0
    · rw [indicator_of_mem hω]
      have hD' := hD ω (hCD ω hω.1.1)
      simp only [hXdef, hP2def, if_pos hω, hB0eq ω hω]
      set x := (φ (ℓbar ω) ω).toReal
      rw [hD'.2.1]
      have h3 := hD'.2.2
      have h4 : -φ (h ω) ω ≤ ((-(x + d) : ℝ) : EReal) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 h3
      calc ((d : ℝ) : EReal) + -φ (h ω) ω ≤ ((d : ℝ) : EReal) + ((-(x + d) : ℝ) : EReal) :=
            add_le_add le_rfl h4
        _ = -((x : ℝ) : EReal) := by rw [← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring
    · rw [indicator_of_notMem hω]
      simp only [hXdef, hP2def, if_neg hω, EReal.coe_zero, zero_add, le_refl]
  have hYe : ((d * M.P.real B0 : ℝ) : EReal) + eExp M.P X ≤ eExp M.P (fun ω => -φ (P2 ω) ω) := by
    have h1 := eExp_add_real M.P ((integrable_const d).indicator hB0m) hXm
    rw [integral_indicator_const _ hB0m, smul_eq_mul, mul_comm] at h1
    rw [← h1]; exact eExp_mono_ae M.P hY
  -- utility loss on `B0`
  have hJ2 : J M u ℓφ - d / 2 * M.P.real B0 ≤ J M u P2 := by
    have hdiff := J_diff_C M huW (measurable_stop hP2F) hℓφm (C := B0) (ℓ1' := ℓbar) (ℓ2' := ℓφ)
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hP2def, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, B0.indicator (fun _ => -(d / 2)) ω ∂M.P ≤
        ∫ ω, B0.indicator (fun ω => rv M u ℓbar ω - rv M u ℓφ ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hB0m)
        (((integrable_rv M huW hτm).sub (integrable_rv M huW hℓφm)).indicator hB0m) fun ω => ?_
      by_cases hω : ω ∈ B0
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1.1),
          rv_zero u (hCθ ω hω.1.1), hub, hub]
        have := hC1 (ℓφ ω) (ℓbar ω)
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hB0m, smul_eq_mul] at hlow
    linarith
  have hB0null : M.P.real B0 = 0 := by
    have h1 : ((J M u ℓφ - d / 2 * M.P.real B0 : ℝ) : EReal) + (((d * M.P.real B0 : ℝ) : EReal) +
        eExp M.P X) ≤ ((J M u ℓφ : ℝ) : EReal) + eExp M.P X :=
      (add_le_add (EReal.coe_le_coe_iff.2 hJ2) hYe).trans hopt
    rw [hr, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have := measureReal_nonneg (μ := M.P) (s := B0)
    nlinarith
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    have h0 : M.P B0 = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0null
      exact hB0null.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hge] with ω h1 h2 hω
    by_contra hc
    exact h1 ⟨⟨hω, hc⟩, h2⟩
  -- the principal strictly prefers stopping at `h` on `C`
  refine ⟨F, u, hu, ?_⟩
  obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hbarG).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF := hLs.1.1
  have heφ := (outcome_spec (hφ.1.2.2 F u hu)).2
  rw [heφ, hes, payVal_eq M hφF hvW, payVal_eq M hℓsF hvW]
  set ℓφ' : Ω → L.Lvl := fun ω => max (ℓφ ω) (h ω) with hℓφ'def
  have hℓφ'F : IsStopLevel F.F ℓφ' := isStopLevel_max hφF hhF
  have hJφ' : J M M.v ℓφ' = J M M.v ℓφ := integral_congr_ae (by
    filter_upwards [hge] with ω h1; simp only [rv, hℓφ'def, max_eq_left h1])
  set s' : Ω → L.Lvl := fun ω => if ω ∈ Cᶜ then ℓφ' ω else h ω with hs'def
  have hs'F : IsStopLevel F.F s' :=
    isStopLevel_piece2 hhF hℓφ'F hC_h.compl fun ω _ => le_max_right _ _
  have hdiff := J_diff_C M hvW (measurable_stop hs'F) (measurable_stop hℓφ'F) (C := C)
    (ℓ1' := h) (ℓ2' := ℓφ')
    (ae_of_all _ fun ω hω => by simp only [hs'def, if_pos (show ω ∈ Cᶜ from hω)])
    (ae_of_all _ fun ω hω => by simp only [hs'def, if_neg (show ω ∉ Cᶜ from fun h' => h' hω)])
    (ae_of_all _ fun _ _ => rfl)
  have hlow : ∫ ω, C.indicator (fun _ => m0) ω ∂M.P ≤
      ∫ ω, C.indicator (fun ω => rv M M.v h ω - rv M M.v ℓφ' ω) ω ∂M.P := by
    refine integral_mono_ae ((integrable_const _).indicator hCm)
      (((integrable_rv M hvW (measurable_stop hhF)).sub
        (integrable_rv M hvW (measurable_stop hℓφ'F))).indicator hCm) ?_
    filter_upwards [hcont] with ω h1
    by_cases hω : ω ∈ C
    · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero M.v (hCθ ω hω),
        rv_zero M.v (hCθ ω hω)]
      have := hbgap (h ω) (ℓφ' ω) ((h1 hω).trans_le (le_max_left _ _))
      linarith
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  rw [integral_indicator_const _ hCm, smul_eq_mul] at hlow
  rw [hJφ'] at hdiff
  -- the sandbox agent `U = εV` does at least as well as `s'`
  have hs'b : ∀ᵐ ω ∂M.P, s' ω ≤ ℓbar ω := by
    filter_upwards [hle] with ω h1
    by_cases hω : ω ∈ Cᶜ
    · simp only [hs'def, if_pos hω, hℓφ'def]; exact max_le h1 (hhb ω)
    · simp only [hs'def, if_neg hω]; exact hhb ω
  have hopt2 := hLs.1.2 s' hs'F
  rw [agentObj_sandbox F huW hτm hs'F, if_pos hs'b, agentObj_sandbox F huW hτm hℓsF] at hopt2
  have hℓsb : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hc
    rw [if_neg hc] at hopt2
    exact absurd (le_bot_iff.1 hopt2) (EReal.coe_ne_bot _)
  rw [if_pos hℓsb, EReal.coe_le_coe_iff] at hopt2
  have hJu : ∀ t : Ω → L.Lvl, J M u t = ε * J M M.v t := fun t => by
    unfold J
    rw [← integral_const_mul]
    congr 1; funext ω
    simp only [rv, hudef, ind_eq, StatePayoff.comp, Function.comp]
    ring
  rw [hJu, hJu] at hopt2
  have hJ : J M M.v s' ≤ J M M.v ℓs := le_of_mul_le_mul_left hopt2 hεpos
  have hPC : 0 < M.P.real C := ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have := mul_pos hPC hm0
  linarith

/-- If a dually-robust `φ` (finite `L`, `ℓ̄` not a.s. the top level, no infinite subsidies) is
weakly better than the sandbox for every `(F, U)`, then `φ` is a.s. constant up to `ℓ̄`
(Step 2 of the proof of Theorem 2, p. 66). -/
theorem flat_of_weakdom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (hW : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, outcome S F u (sandbox ℓbar) ≤ outcome S F u φ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hpath : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω :=
    ae_all_iff.2 fun l =>
      option_G hℓbar huniq hp0 hp1 hfin hφ hninf hτf (isStopLevel_const S.G l)
  have hφb : Measurable[S.G topL] (fun ω => φ (ℓbar ω) ω) := phi_stop_measG hφ.1.2.1 hbarG
  have hbm : Measurable[S.G topL] ℓbar := measurable_top_of_stop' hbarG
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, a < ℓbar ω → φ a ω = φ (ℓbar ω) ω := by
    intro a
    set h : Ω → L.Lvl := fun ω => min a (ℓbar ω) with hhdef
    have hh : IsStopLevel S.G h := isStopLevel_min (isStopLevel_const S.G a) hbarG
    have hhb : ∀ ω, h ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := (hφ.1.1.1 a).mono (S.G.mono (le_top' a)) le_rfl
    set D : ℕ → Set Ω := fun k => {ω | a < ℓbar ω} ∩
      {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
      {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine ((?_ : MeasurableSet[S.G topL] {ω | a < ℓbar ω}).inter
        ((hφb (measurableSet_singleton ⊤).compl).inter
          (hφb (measurableSet_singleton ⊥).compl))).inter ?_
      · exact hbm measurableSet_Ioi
      · exact measurableSet_le (Measurable.coe_real_ereal
          (hφb.ereal_toReal.add measurable_const)) hφa
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨F, u, hu, hlt⟩ := outcome_strict hℓbar huniq hp0 hp1 hfin hφ hninf hτf hh hhb
        (hDm k) hpos hk (fun ω hω => by
          have hha : h ω = a := min_eq_left hω.1.1.le
          refine ⟨by rw [hha]; exact hω.1.1, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
          rw [hha]; exact hω.2)
      exact absurd (hW F u hu) (not_le.2 hlt)
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hpath] with ω hω hf hp ha
    by_contra hne
    have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_le_of_ne (hp a ha.le) (Ne.symm hne)
    set x := (φ (ℓbar ω) ω).toReal
    have hx : φ (ℓbar ω) ω = (x : EReal) := (EReal.coe_toReal hf.1 hf.2).symm
    apply hω
    refine mem_iUnion.2 ?_
    by_cases htop : φ a ω = ⊤
    · exact ⟨0, ⟨⟨ha, hf⟩, by show _ ≤ φ a ω; rw [htop]; exact le_top⟩⟩
    have hbot : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
    set y := (φ a ω).toReal
    have hy : φ a ω = (y : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hy, hx] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    refine ⟨k, ⟨⟨ha, hf⟩, ?_⟩⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev] with ω hω l hl
  rcases eq_or_lt_of_le hl with h | h
  · rw [h]
  · exact hω l h

/-- **The sandbox is undominated** among mechanisms without infinite subsidies (finite `L`,
`0 < p < 1`, `ℓ̄` not a.s. the largest level). -/
theorem undom_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hnt : ¬ ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hninf, hW, F0, u0, hu0, hstrict⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  -- `φ` is dually robust
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hD : SolvesD_v2 S φ := by
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
      refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
      obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
      rw [he]
      exact hℓbar.1.2 _ hL.1.1
    refine h1.trans ((payVal_le_worstD_sandbox hτ).trans ?_)
    exact le_iInf fun F => le_iInf₂ fun u hu =>
      (iInf_le _ F).trans ((iInf₂_le u hu).trans (EReal.coe_le_coe_iff.2 (hW F u hu)))
  have hflat := flat_of_weakdom hℓbar huniq hp0 hp1 hfin hD hninf (fin_bar hℓbar huniq hD hninf hnt) hW
  have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hD hninf).1
  have hf := fin_bar hℓbar huniq hD hninf hnt
  have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
    filter_upwards [hflat] with ω hω a b hab hb
    rw [hω b hb, hω a (hab.trans hb)]
  have := lemma8_weak hτ hφ hlim hdec hf F0 hu0
  exact absurd this (not_le.2 hstrict)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- Weak conditional dominance by the sandbox when the agent always develops the top level. -/
theorem cond_weak_core_top {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) (A : Set Ω)
    (hA_F : MeasurableSet[stopSigma F.F h] A)
    (htopL : ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩) :
    ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ contEvent S φ h F u, princRV M F.F (contLStar S F u (sandbox ℓbar) h) ω ∂M.P := by
  classical
  haveI := M.isProb
  have hbel := hbelow F u hu
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hu : M.v.comp g ∈ AgentPrefs M.v := ⟨g, hgm, hgc, rfl⟩
  have hvW := contW_of_principal L M.hv
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  set u := M.v.comp g with hudef
  set ℓφ := lstar S F u φ with hℓφ
  have hL : IsLStar S F u φ ℓφ := isLStar_lstar (hwp F u hu)
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hℓbar F u hu h hh)
  have hφF := hL.1.1
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  -- `ρ ≤ ℓ̄` a.s.
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  have hρlarg : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ρ ≤ J M u ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
    intro ℓ' h1 h2 h3 h4
    refine hρ.2 ℓ' ⟨h1, h2, fun ℓ'' h5 h6 => (hρ.1.2.2 ℓ'' h5 h6).trans ?_⟩
    rw [agentObj_sandbox F huW hτm hρF, if_pos hρb, agentObj_sandbox F huW hτm h1, if_pos h3]
    exact EReal.coe_le_coe_iff.2 h4
  -- the regularized continuation level `ρ' = max ρ h`
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'h : ∀ ω, h ω ≤ ρ' ω := fun ω => le_max_right _ _
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  -- the continuation event
  set E : Set Ω := {ω | h ω < ℓφ ω} with hEdef
  have hE_h : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hφF
  have hE_φ : MeasurableSet[stopSigma F.F ℓφ] E := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E ∩ {ω | h ω ≤ ℓφ ω} = E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hEdef, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hE_h
  have hρφ : ∀ᵐ ω ∂M.P, ω ∈ E → ρ' ω ≤ ℓφ ω := by
    filter_upwards [htopL] with ω h1 _
    rw [h1]; exact le_top' (ρ' ω)
  -- step 2: the principal prefers stopping at `ρ'`
  set B : Set Ω := A ∩ E with hBdef
  have hB_h : MeasurableSet[stopSigma F.F h] B := hA_F.inter hE_h
  have hB_ρ' : MeasurableSet[stopSigma F.F ρ'] B := stopSigma_mono' hhF hρ'F hρ'h hB_h
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB_h
  set τ : Ω → L.Lvl := fun ω => if ω ∈ B then max (ρ' ω) (ℓφ ω) else ρ' ω with hτdef
  have hτF : IsStopLevel F.F τ := by
    exact isStopLevel_piece2 hρ'F (isStopLevel_max hρ'F hφF) hB_ρ' fun ω _ => le_max_left _ _
  have hτb : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω := by
    filter_upwards [hρ'b, hbel] with ω h1 h2
    by_cases hω : ω ∈ B
    · simp only [hτdef, if_pos hω]; exact max_le h1 h2
    · simp only [hτdef, if_neg hω]; exact h1
  have hstop := stop_bound_gen hτm hgm hgc hρ'F (ae_of_all _ hρ'h) hρ'b
    (fun ℓ' h1 h2 h3 h4 => by
      have := hρlarg ℓ' h1 h2 h3 (by rw [← hJρ']; exact h4)
      filter_upwards [this, hρ'eq] with ω a b; rw [b]; exact a)
    hτF (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ B
      · simp only [hτdef, if_pos hω]; exact le_max_left _ _
      · simp only [hτdef, if_neg hω]; exact le_rfl) hτb
  have hdiff := J_diff_C M hvW (measurable_stop hτF) (measurable_stop hρ'F) (C := B)
    (ℓ1' := ℓφ) (ℓ2' := ρ')
    (ae_of_all _ fun ω hω => by simp only [hτdef, if_neg hω])
    (by filter_upwards [hρφ] with ω h1 hω
        simp only [hτdef, if_pos hω]; exact max_eq_right (h1 hω.2))
    (ae_of_all _ fun _ _ => rfl)
  have hint : ∫ ω, B.indicator (fun ω => rv M M.v ℓφ ω - rv M M.v ρ' ω) ω ∂M.P ≤ 0 := by
    linarith
  rw [integral_indicator hBm, integral_sub (integrable_rv M hvW (measurable_stop hφF)).integrableOn
    (integrable_rv M hvW (measurable_stop hρ'F)).integrableOn] at hint
  -- step 3: back to realized payoffs
  have hBφ : MeasurableSet[stopSigma F.F ℓφ] B := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hA_F
    have e : (A ∩ {ω | h ω ≤ ℓφ ω}) ∩ E = B := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hBdef, hEdef]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, le_of_lt h1.2⟩, h1.2⟩⟩
    rw [← e]; exact this.inter hE_φ
  have hBρ : MeasurableSet[stopSigma F.F ρ] (B ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hB_h
  have hBae : (B ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P = ∫ ω in B, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hBφ
  have L2 : ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P = ∫ ω in B, rv M M.v ρ ω ∂M.P := by
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ,
      setIntegral_congr_set hBae]
  have e : ∫ ω in B, rv M M.v ρ ω ∂M.P = ∫ ω in B, rv M M.v ρ' ω ∂M.P :=
    setIntegral_congr_ae hBm (hρ'eq.mono fun ω h1 _ => by simp only [rv, h1])
  show ∫ ω in B, M.v.ind (belief M F.F ℓφ ω) (ℓφ ω) ∂M.P ≤
    ∫ ω in B, M.v.ind (belief M F.F ρ ω) (ρ ω) ∂M.P
  rw [L1, L2, e]; linarith

open Classical in

open Classical in
/-- **Conditional strict dominance when the agent is pushed to the top.** If, for every
`(F, U)`, the agent facing `φ` develops the largest level, then the sandbox conditionally
dominates `φ` at any `G`-stopping level `h < L̄` on the continuation event. -/
theorem cond_strict_top {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hbt : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩)
    (hall : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hhlt : ∀ ω, h ω < ⟨L.top, top_mem L⟩) :
    CondDom S φ (sandbox ℓbar) h (contEvent S φ h) := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hbarG
  have hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω := fun F u hu => by
    filter_upwards [hall F u hu, hbt] with ω h1 h2
    rw [h1, h2]
  refine ⟨fun F u hu A hA => cond_weak_core_top hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb
    F u hu A (stopSigma_le_of_le F.finer h _ hA) (hall F u hu), ?_⟩
  obtain ⟨m0, hm0, hbgap⟩ := bad_gap hfin M.hv
  set ε : ℝ := 1
  have hεpos : 0 < ε := one_pos
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hub : ∀ l, u.bad l = ε * M.v.bad l := fun _ => rfl
  set C : Set Ω := univ ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := MeasurableSet.univ.inter (M.θ_meas (measurableSet_singleton 0))
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCpos : M.P C ≠ 0 := pos_bad hp0 hp1 (@MeasurableSet.univ _ (Filtration.top' S.G))
    (by simp)
  set F : Learning S := revealL S hfin hh hCm
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hC_h : MeasurableSet[stopSigma F.F h] C := by
    refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
    have e : C ∩ {ω | h ω ≤ topL} = C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      exact fun _ => le_top' (h ω)
    have := reveal_C S (τ := h) C topL
    rw [e] at this
    exact le_iSup_F F.F topL this
  obtain ⟨hL, -⟩ := outcome_spec (hφ.1.2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ
  have hφF := hL.1.1
  have hℓφm := measurable_stop hφF
  have hE_h : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓφ ω} := lt_mem_stopSigma hfin hhF hφF
  have hcont : ∀ᵐ ω ∂M.P, ω ∈ C → h ω < ℓφ ω := by
    filter_upwards [hall F u hu] with ω h1 _
    have e : ℓφ ω = topL := h1
    rw [e]; exact hhlt ω
  -- the sandbox continuation stops at `h` on `C`
  set ρ := contLStar S F u (sandbox ℓbar) h with hρdef
  have hρ : IsContLStar S F u (sandbox ℓbar) h ρ :=
    isContLStar_contLStar (sandbox_contWellPosed hbarG F u hu h hh)
  have hρF := hρ.1.1
  have hρh := hρ.1.2.1
  have hρb : ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω := by
    have h1 := hρ.1.2.2 h hhF (ae_of_all _ fun _ => le_rfl)
    rw [agentObj_sandbox F huW hτm hhF, if_pos (ae_of_all _ hhb),
      agentObj_sandbox F huW hτm hρF] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)
  have hρopt : ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) →
      (∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω) → J M u ℓ' ≤ J M u ρ := by
    intro ℓ' h1 h2 h3
    have := hρ.1.2.2 ℓ' h1 h2
    rwa [agentObj_sandbox F huW hτm h1, if_pos h3, agentObj_sandbox F huW hτm hρF, if_pos hρb,
      EReal.coe_le_coe_iff] at this
  set ρ' : Ω → L.Lvl := fun ω => max (ρ ω) (h ω) with hρ'def
  have hρ'F : IsStopLevel F.F ρ' := isStopLevel_max hρF hhF
  have hρ'eq : ∀ᵐ ω ∂M.P, ρ' ω = ρ ω := hρh.mono fun ω h1 => max_eq_left h1
  have hρ'b : ∀ᵐ ω ∂M.P, ρ' ω ≤ ℓbar ω := hρb.mono fun ω h1 => max_le h1 (hhb ω)
  have hJρ' : ∀ w, J M w ρ' = J M w ρ := fun w =>
    integral_congr_ae (hρ'eq.mono fun ω h1 => by simp only [rv, h1])
  set Q : Set Ω := C ∩ {ω | h ω < ρ' ω} with hQdef
  have hQh : MeasurableSet[stopSigma F.F h] Q := hC_h.inter (lt_mem_stopSigma hfin hhF hρ'F)
  have hQm : MeasurableSet Q := stopSigma_le _ _ _ hQh
  set P3 : Ω → L.Lvl := fun ω => if ω ∈ Qᶜ then ρ' ω else h ω with hP3def
  have hP3F : IsStopLevel F.F P3 :=
    isStopLevel_piece2 hhF hρ'F hQh.compl fun ω _ => le_max_right _ _
  have hJ3 : J M u P3 ≤ J M u ρ := by
    refine hρopt P3 hP3F (ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact le_max_right _ _
      · simp only [hP3def, if_neg hω]; exact le_rfl
    · filter_upwards [hρ'b] with ω h1
      by_cases hω : ω ∈ Qᶜ
      · simp only [hP3def, if_pos hω]; exact h1
      · simp only [hP3def, if_neg hω]; exact hhb ω
  have hQnull : M.P.real Q = 0 := by
    have hdiff := J_diff_C M huW (measurable_stop hP3F) (measurable_stop hρ'F) (C := Q)
      (ℓ1' := h) (ℓ2' := ρ')
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_pos (show ω ∈ Qᶜ from hω)])
      (ae_of_all _ fun ω hω => by simp only [hP3def, if_neg (show ω ∉ Qᶜ from fun h' => h' hω)])
      (ae_of_all _ fun _ _ => rfl)
    have hlow : ∫ ω, Q.indicator (fun _ => ε * m0) ω ∂M.P ≤
        ∫ ω, Q.indicator (fun ω => rv M u h ω - rv M u ρ' ω) ω ∂M.P := by
      refine integral_mono ((integrable_const _).indicator hQm)
        (((integrable_rv M huW (measurable_stop hhF)).sub
          (integrable_rv M huW (measurable_stop hρ'F))).indicator hQm) fun ω => ?_
      by_cases hω : ω ∈ Q
      · rw [indicator_of_mem hω, indicator_of_mem hω, rv_zero u (hCθ ω hω.1),
          rv_zero u (hCθ ω hω.1), hub, hub]
        have := hbgap (h ω) (ρ' ω) hω.2
        nlinarith
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    rw [integral_indicator_const _ hQm, smul_eq_mul] at hlow
    rw [hJρ'] at hdiff
    have := measureReal_nonneg (μ := M.P) (s := Q)
    have h2 : 0 ≤ ε * m0 := by positivity
    have h3 : M.P.real Q * (ε * m0) ≤ 0 := by linarith
    have h4 : 0 < ε * m0 := by positivity
    nlinarith
  have hρC : ∀ᵐ ω ∂M.P, ω ∈ C → ρ ω = h ω := by
    have h0 : M.P Q = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQnull
      exact hQnull.resolve_right (measure_ne_top _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hρh, hρ'eq] with ω h1 h2 h3 hω
    have : ¬ h ω < ρ' ω := fun hc => h1 ⟨hω, hc⟩
    rw [← h3]; exact le_antisymm (not_lt.1 this) (le_max_right _ _)
  -- the strict inequality on the whole continuation event
  refine ⟨F, u, hu, univ, MeasurableSet.univ, ?_⟩
  set E' : Set Ω := {ω | h ω < ℓφ ω} with hE'def
  change ∫ ω in univ ∩ E', princRV M F.F ℓφ ω ∂M.P < ∫ ω in univ ∩ E', princRV M F.F ρ ω ∂M.P
  rw [univ_inter]
  have hE'm : MeasurableSet E' := stopSigma_le _ _ _ hE_h
  have hI1 : Integrable (princRV M F.F ℓφ) M.P := integrable_ind_belief M hφF hvW
  have hI2 : Integrable (princRV M F.F ρ) M.P := integrable_ind_belief M hρF hvW
  rw [← integral_inter_add_diff hCm hI1.integrableOn, ← integral_inter_add_diff hCm hI2.integrableOn]
  -- weak part off `C`
  have hweak := cond_weak_core_top hbarG hfin hφ.1.2.1 hφ.1.2.2 hbelow hh hhb F u hu Cᶜ hC_h.compl
    (hall F u hu)
  have eset : Cᶜ ∩ contEvent S φ h F u = E' \ C := by
    ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, contEvent, mem_setOf_eq, hE'def]
    tauto
  rw [eset] at hweak
  -- strict part on `C`
  have hE'φ : MeasurableSet[stopSigma F.F ℓφ] E' := by
    have := measurableSet_stopSigma_inter_le' hhF hφF hE_h
    have e : E' ∩ {ω | h ω ≤ ℓφ ω} = E' := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def, and_iff_left_iff_imp]; exact le_of_lt
    rwa [e] at this
  have hECφ : MeasurableSet[stopSigma F.F ℓφ] (E' ∩ C) := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hφF hC_h
    have e : E' ∩ (C ∩ {ω | h ω ≤ ℓφ ω}) = E' ∩ C := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, hE'def]
      exact ⟨fun h2 => ⟨h2.1, h2.2.1⟩, fun h2 => ⟨h2.1, h2.2, le_of_lt h2.1⟩⟩
    rw [← e]; exact hE'φ.inter h1
  have hECh : MeasurableSet[stopSigma F.F h] (E' ∩ C) := hE_h.inter hC_h
  have hECρ : MeasurableSet[stopSigma F.F ρ] ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω}) :=
    measurableSet_stopSigma_inter_le' hhF hρF hECh
  have hECm : MeasurableSet (E' ∩ C) := hE'm.inter hCm
  have hBae : ((E' ∩ C) ∩ {ω | h ω ≤ ρ ω} : Set Ω) =ᵐ[M.P] (E' ∩ C : Set Ω) := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L1 : ∫ ω in E' ∩ C, princRV M F.F ℓφ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P :=
    setIntegral_ind_belief M hφF hvW hECφ
  have L2 : ∫ ω in E' ∩ C, princRV M F.F ρ ω ∂M.P = ∫ ω in E' ∩ C, rv M M.v ρ ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hECρ,
      setIntegral_congr_set hBae]
  have hpt : ∀ᵐ ω ∂M.P, ω ∈ E' ∩ C → rv M M.v ℓφ ω ≤ rv M M.v ρ ω - m0 := by
    filter_upwards [hρC] with ω h1 hω
    rw [rv_zero M.v (hCθ ω hω.2), rv_zero M.v (hCθ ω hω.2), h1 hω.2]
    have := hbgap (h ω) (ℓφ ω) hω.1
    linarith
  have hrvI : ∀ t : Ω → L.Lvl, Measurable t → IntegrableOn (rv M M.v t) (E' ∩ C) M.P :=
    fun t ht => (integrable_rv M hvW ht).integrableOn
  have hstrict1 : ∫ ω in E' ∩ C, rv M M.v ℓφ ω ∂M.P ≤
      ∫ ω in E' ∩ C, (rv M M.v ρ ω - m0) ∂M.P :=
    setIntegral_mono_on_ae (hrvI _ hℓφm) ((hrvI _ (measurable_stop hρF)).sub
      (integrable_const m0).integrableOn) hECm hpt
  rw [integral_sub (hrvI _ (measurable_stop hρF)) (integrable_const m0).integrableOn,
    setIntegral_const, smul_eq_mul] at hstrict1
  have hPEC : 0 < M.P.real (E' ∩ C) := by
    have hae : (E' ∩ C : Set Ω) =ᵐ[M.P] C := by
      filter_upwards [hcont] with ω h1
      exact propext ⟨fun h2 => h2.2, fun h2 => ⟨h1 h2, h2⟩⟩
    rw [measureReal_def, measure_congr hae]
    exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
  have hm0' : 0 < M.P.real (E' ∩ C) * m0 := mul_pos hPEC hm0
  linarith


/-- In the degenerate case (`φ_{ℓ̄} = +∞` with positive probability), dual robustness forces the
event `W = {φ_l = +∞ for every level l}` to have positive probability. -/
lemma W_pos {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hT : ¬ ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) :
    M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} ≠ 0 := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have hvW := contW_of_principal L M.hv
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : L.Lvl → Set Ω := fun l => {ω | φ l ω ≠ ⊤} with hRdef
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    (hφ.1.1.1 l) (measurableSet_singleton ⊤).compl
  set s : Ω → L.Lvl := firstHit hfin R with hsdef
  have hs : IsStopLevel S.G s := firstHit_stop hfin hR
  have hsW : ∀ ω, ω ∉ {ω | ∀ l : L.Lvl, φ l ω = ⊤} → φ (s ω) ω ≠ ⊤ := by
    intro ω hω
    simp only [mem_setOf_eq, not_forall] at hω
    obtain ⟨l, hl⟩ := hω
    rcases (firstHit_le_iff hfin R ω (s ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
    · have hsk : s ω ≤ k := (firstHit_le_iff hfin R ω k).2 (Or.inl ⟨k, le_rfl, hkR⟩)
      have : s ω = k := le_antisymm hsk hk
      rw [this]; exact hkR
    · exact absurd hl (hno l)
  -- the no-information problem
  obtain ⟨ℓG, hLG⟩ := hφ.1.2.2 (noInfo S) M.v hvprefs
  have hGe : ℓG =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ M.v hvprefs ℓG hLG
  have hBm : MeasurableSet {ω | φ (ℓbar ω) ω = ⊤} :=
    phi_stop_measurable hφ.1.2.1 (noInfo S) hbarG (measurableSet_singleton ⊤)
  have hBpos : M.P {ω | φ (ℓbar ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hT; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simpa only [mem_setOf_eq, ne_eq, not_not] using hω
  have hGbot : agentObj S (noInfo S) M.v φ ℓG = ⊥ := by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hBm hBpos ?_
    filter_upwards [hGe] with ω h1 hω
    rw [h1, show φ (ℓbar ω) ω = ⊤ from hω]; exact EReal.sub_top _
  have hsbot : agentObj S (noInfo S) M.v φ s = ⊥ :=
    le_bot_iff.1 ((hLG.1.2 s hs).trans (le_of_eq hGbot))
  intro hW0
  have hfs : ∀ᵐ ω ∂M.P, φ (s ω) ω ≠ ⊤ ∧ φ (s ω) ω ≠ ⊥ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW0, hninf s hs] with ω h1 h2
    exact ⟨hsW ω h1, h2⟩
  have hsI : Integrable (fun ω => (φ (s ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨s, hs⟩)
  have hc : ∀ᵐ ω ∂M.P, -φ (s ω) ω = ((-(φ (s ω) ω).toReal : ℝ) : EReal) := by
    filter_upwards [hfs] with ω h1; rw [EReal.coe_neg, EReal.coe_toReal h1.1 h1.2]
  rw [agentObj_eq (noInfo S) hvW hs (phi_stop_measurable hφ.1.2.1 (noInfo S) hs),
    eExp_eq_coe_of_ae M.P hsI.neg hc, ← EReal.coe_add] at hsbot
  exact EReal.coe_ne_bot _ hsbot

/-- If `W = {φ ≡ +∞}` has positive probability, every stopping level has agent value `-∞`, so the
largest solution of (O) is the largest level, for every `(F, U)`. -/
lemma all_top_of_W {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hW : M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} ≠ 0)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩ := by
  classical
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have e : {ω | ∀ l : L.Lvl, φ l ω = ⊤} = ⋂ l, {ω | φ l ω = ⊤} := by ext; simp
  have hWm : MeasurableSet {ω | ∀ l : L.Lvl, φ l ω = ⊤} := by
    rw [e]
    exact MeasurableSet.iInter fun l =>
      ((hφ.1.1.1 l).mono (S.G.le l) le_rfl) (measurableSet_singleton ⊤)
  have hbot : ∀ ℓ' : Ω → L.Lvl, agentObj S F u φ ℓ' = ⊥ := fun ℓ' => by
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hWm hW (ae_of_all _ fun ω hω => ?_)
    rw [show φ (ℓ' ω) ω = ⊤ from hω (ℓ' ω)]; exact EReal.sub_top _
  have hL := isLStar_lstar (hφ.1.2.2 F u hu)
  set cT : Ω → L.Lvl := fun _ => ⟨L.top, top_mem L⟩
  have hopt : IsOpt S F u φ cT :=
    ⟨isStopLevel_const _ _, fun ℓ' _ => by rw [hbot, hbot]⟩
  filter_upwards [hL.2 cT hopt] with ω h1
  exact le_antisymm (le_top' _) h1

/-- **The degenerate case is not time-consistent.** If `φ_{ℓ̄} = +∞` with positive probability,
a dually-robust `φ` is conditionally dominated by the sandbox at the lowest level. -/
theorem case2_not_tc {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hT : ¬ ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤)
    (hbt : ((L.bot : L.Lvl) : ℝ) < L.top) : ¬ TimeConsistent_v2 S φ := by
  intro hTC
  have hW := W_pos hℓbar huniq hfin hφ hninf hT
  have hall : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω = ⟨L.top, top_mem L⟩ :=
    fun F u hu => all_top_of_W hfin hφ hW F u hu
  have hbtop : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩ := by
    by_contra hc
    exact hT ((fin_bar hℓbar huniq hφ hninf hc).mono fun ω h => h.1)
  have hh : IsStopLevel S.G (fun _ => L.bot) := isStopLevel_const S.G L.bot
  exact (hTC _ hh).2 ⟨sandbox ℓbar, sandbox_inPhi_v2 hℓbar.1.1, sandbox_contWellPosed hℓbar.1.1,
    cond_strict_top hℓbar hp0 hp1 hfin hφ hbtop hall hh (fun ω => bot_le' _)
      (fun _ => show L.bot < (⟨L.top, top_mem L⟩ : L.Lvl) from hbt)⟩

/-- **Uniqueness part of Theorem 3, finite `L`.** -/
theorem uniq_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) (hbt : ((L.bot : L.Lvl) : ℝ) < L.top)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hTC : TimeConsistent_v2 S φ) : EquivMech S φ (sandbox ℓbar) := by
  by_cases hfb : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤
  · exact equiv_of_tc hℓbar huniq hp0 hp1 hfin hφ hninf
      (by filter_upwards [hfb, hninf ℓbar hℓbar.1.1] with ω h1 h2 using ⟨h1, h2⟩) hTC
  · exact absurd hTC (case2_not_tc hℓbar huniq hp0 hp1 hfin hφ hninf hfb hbt)

/-- **The sandbox is undominated** among mechanisms without infinite subsidies (finite `L`,
`0 < p < 1`), including the case `ℓ̄ = L̄`. -/
theorem undom_finite2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hfin : L.carrier.Finite) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hninf, hW, F0, u0, hu0, hstrict⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hD : SolvesD_v2 S φ := by
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
      refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
      obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
      rw [he]
      exact hℓbar.1.2 _ hL.1.1
    refine h1.trans ((payVal_le_worstD_sandbox hτ).trans ?_)
    exact le_iInf fun F => le_iInf₂ fun u hu =>
      (iInf_le _ F).trans ((iInf₂_le u hu).trans (EReal.coe_le_coe_iff.2 (hW F u hu)))
  by_cases hfb : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤
  · have hτf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
      filter_upwards [hfb, hninf ℓbar hτ] with ω h1 h2 using ⟨h1, h2⟩
    have hflat := flat_of_weakdom hℓbar huniq hp0 hp1 hfin hD hninf hτf hW
    have hlim := (corollary1_finite hℓbar huniq hfin hp0 hp1 hD hninf).1
    have hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω := by
      filter_upwards [hflat] with ω hω a b hab hb
      rw [hω b hb, hω a (hab.trans hb)]
    exact absurd (lemma8_weak hτ hφ hlim hdec hτf F0 hu0) (not_le.2 hstrict)
  · have hWp := W_pos hℓbar huniq hfin hD hninf hfb
    have hall := all_top_of_W hfin hD hWp F0 u0 hu0
    have hbtop : ∀ᵐ ω ∂M.P, ℓbar ω = ⟨L.top, top_mem L⟩ := by
      by_contra hc
      exact hfb ((fin_bar hℓbar huniq hD hninf hc).mono fun ω h => h.1)
    obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F0 u0 hu0)
    obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hτ).2.2 F0 u0 hu0)
    have h1 : outcome S F0 u0 φ = J M M.v ℓbar := by
      rw [he, payVal_eq M hL.1.1 hvW]
      refine integral_congr_ae ?_
      filter_upwards [hall, hbtop] with ω h1 h2
      simp only [rv, h1, h2]
    have h2 : J M M.v ℓbar ≤ outcome S F0 u0 (sandbox ℓbar) := by
      rw [hes, payVal_eq M hLs.1.1 hvW]; exact sandbox_lower_bound hτ F0 hu0 hLs
    linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- An `F_σ`-event on which `τ = σ` is an `F_τ`-event. -/
lemma stopSigma_of_eq_on {F : Filtration L.Lvl m0} {σ τ : Ω → L.Lvl} (hσ : IsStopLevel F σ)
    {B : Set Ω} (hB : MeasurableSet[stopSigma F σ] B) (heq : ∀ ω ∈ B, τ ω = σ ω) :
    MeasurableSet[stopSigma F τ] B := by
  refine measurableSet_stopSigma_of (measurableSet_stopSigma_iff_aux hσ hB).1 fun i => ?_
  have e : B ∩ {ω | τ ω ≤ i} = B ∩ {ω | σ ω ≤ i} := by
    ext ω; simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, heq ω h.1 ▸ h.2⟩, fun h => ⟨h.1, (heq ω h.1).symm ▸ h.2⟩⟩
  rw [e]; exact measurableSet_stopSigma_inter hσ hB i

/-- `{τ ≤ s} ∈ F_τ` (finite `L`). -/
lemma le_mem_stopSigma (hfin : L.carrier.Finite) {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω ≤ s ω} := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have key : ∀ i, MeasurableSet[G i] ({ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ i}) := by
    intro i
    have : {ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ i} =
        ⋃ k, ⋃ (_ : k ≤ i), (({ω | τ ω ≤ k} \ {ω | τ ω < k}) ∩ {ω | s ω < k}ᶜ) := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_diff, mem_compl_iff, not_le,
        not_lt, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨τ ω, h2, ⟨le_rfl, le_rfl⟩, h1⟩
      · rintro ⟨k, hk, ⟨h1, h2⟩, h3⟩
        have : τ ω = k := le_antisymm h1 h2
        exact ⟨this ▸ h3, this ▸ hk⟩
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => G.mono hk _
      (((measurableSet_stop_le hτ k).diff (measurableSet_lt_lvl hτ k)).inter
        (measurableSet_lt_lvl hs k).compl)
  refine measurableSet_stopSigma_of ?_ key
  have : {ω | τ ω ≤ s ω} = ⋃ i, ({ω | τ ω ≤ s ω} ∩ {ω | τ ω ≤ i}) := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨τ ω, h, le_rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => le_iSup_F G i (key i)

/-- `{τ = s} ∈ F_τ` (finite `L`). -/
lemma eq_mem_stopSigma (hfin : L.carrier.Finite) {G : Filtration L.Lvl m0} {τ s : Ω → L.Lvl}
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω = s ω} := by
  have e : {ω | τ ω = s ω} = {ω | τ ω ≤ s ω} \ {ω | τ ω < s ω} := by
    ext ω; simp only [mem_setOf_eq, mem_diff, not_lt]
    exact ⟨fun h => ⟨h.le, h.symm.le⟩, fun h => le_antisymm h.1 h.2⟩
  rw [e]; exact (le_mem_stopSigma hfin hτ hs).diff (lt_mem_stopSigma hfin hτ hs)

/-- The sandbox is dually robust (Theorem 1). -/
lemma sandbox_solvesD {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar) :
    SolvesD_v2 S (sandbox ℓbar) := by
  refine ⟨sandbox_inPhi_v2 hℓbar.1.1, fun ψ hψ => ?_⟩
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have h1 : worstD S ψ ≤ ((payVal M S.G M.v ℓbar : ℝ) : EReal) := by
    refine (iInf_le _ G0).trans ((iInf₂_le M.v hvprefs).trans (EReal.coe_le_coe_iff.2 ?_))
    obtain ⟨hL, he⟩ := outcome_spec (hψ.2.2 G0 M.v hvprefs)
    rw [he]
    exact hℓbar.1.2 _ hL.1.1
  exact h1.trans (payVal_le_worstD_sandbox hℓbar.1.1)

/-- With no information the sandbox agent develops `ℓ̄`. -/
lemma sandbox_noInfo {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    lstar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u (sandbox ℓbar) =ᵐ[M.P] ℓbar :=
  dualRobust_noInfo_lstar S ℓbar hℓbar huniq _ (sandbox_solvesD hℓbar) u hu _
    (isLStar_lstar ((sandbox_inPhi_v2 hℓbar.1.1).2.2 _ u hu))

/-- **Conditional no-information identification.** If, for the agent who learns exactly what the
principal learns, the continuation response `ℓ'` from `h` to a mechanism gives the principal at
least the direct-experimentation payoff on a `G_h`-event `B ⊆ {h ≤ ℓ̄}`, then `ℓ' = ℓ̄` a.s. on `B`
(uniqueness of the principal's optimum). -/
theorem cond_noInfo_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {B : Set Ω} (hB : MeasurableSet[stopSigma S.G h] B) (hBle : ∀ ω ∈ B, h ω ≤ ℓbar ω)
    (hineq : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤
      ∫ ω in B, princRV M S.G (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ω ∂M.P) :
    ∀ᵐ ω ∂M.P, ω ∈ B → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  haveI := M.isProb
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set ℓ' := contLStar S G0 u φ h with hℓ'def
  have hρ : IsContLStar S G0 u φ h ℓ' := isContLStar_contLStar (hwp G0 u hu h hh)
  have hρF : IsStopLevel S.G ℓ' := hρ.1.1
  have hρh : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  set ℓ'' : Ω → L.Lvl := fun ω => max (ℓ' ω) (h ω) with hℓ''def
  have hℓ''F : IsStopLevel S.G ℓ'' := isStopLevel_max hρF hh
  have hℓ''eq : ∀ᵐ ω ∂M.P, ℓ'' ω = ℓ' ω := by
    filter_upwards [hρh] with ω h1; exact max_eq_left h1
  set m : Ω → L.Lvl := fun ω => min (h ω) (ℓbar ω) with hmdef
  have hmF : IsStopLevel S.G m := isStopLevel_min hh hτ
  have hBm : MeasurableSet[stopSigma S.G m] B :=
    stopSigma_of_eq_on hh hB fun ω hω => min_eq_left (hBle ω hω)
  set ρ1 : Ω → L.Lvl := fun ω => if ω ∈ Bᶜ then ℓbar ω else m ω with hρ1def
  have hρ1F : IsStopLevel S.G ρ1 :=
    isStopLevel_piece2 hmF hτ hBm.compl fun ω _ => min_le_right _ _
  have hρ1B : ∀ ω ∈ B, ρ1 ω = h ω := fun ω hω => by
    simp only [hρ1def, mem_compl_iff, not_not, if_neg (not_not.2 hω)]
    exact min_eq_left (hBle ω hω)
  have hBρ1 : MeasurableSet[stopSigma S.G ρ1] B := stopSigma_of_eq_on hh hB hρ1B
  set ρ : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ'' ω else ρ1 ω with hρdef
  have hρF' : IsStopLevel S.G ρ :=
    isStopLevel_piece2 hρ1F hℓ''F hBρ1 fun ω hω => by rw [hρ1B ω hω]; exact le_max_right _ _
  have hBmeas : MeasurableSet B := stopSigma_le _ _ _ hB
  -- the principal's comparison
  have hdiff := J_diff_C M hvW (measurable_stop hρF') (measurable_stop hτ) (C := B)
    (ℓ1' := ℓ'') (ℓ2' := ℓbar)
    (ae_of_all _ fun ω hω => by
      simp only [hρdef, if_neg hω, hρ1def, mem_compl_iff, if_pos hω])
    (ae_of_all _ fun ω hω => by simp only [hρdef, if_pos hω])
    (ae_of_all _ fun _ _ => rfl)
  rw [integral_indicator hBmeas, integral_sub (integrable_rv M hvW (measurable_stop hℓ''F)).integrableOn
    (integrable_rv M hvW (measurable_stop hτ)).integrableOn] at hdiff
  -- realized payoff of `ℓ'` on `B`
  have hBρ' : MeasurableSet[stopSigma S.G ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hh hρF hB
  have hBae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M S.G ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ',
      setIntegral_congr_set hBae]
  have e2 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ'' ω ∂M.P :=
    setIntegral_congr_ae hBmeas (hℓ''eq.mono fun ω h1 _ => by simp only [rv, h1])
  have hge : J M M.v ℓbar ≤ J M M.v ρ := by
    have : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤ ∫ ω in B, rv M M.v ℓ'' ω ∂M.P := by
      rw [← e2, ← L2]; exact hineq
    linarith
  have hρeq := eq_bar_of_opt hℓbar huniq hρF' hge
  filter_upwards [hρeq, hℓ''eq] with ω h1 h2 hω
  simp only [hρdef, if_pos hω] at h1
  rw [← h2]; exact h1

/-- Under a conditional weak dominance of the sandbox on the continuation event at `h`, the
uninformed agent's continuation response is `ℓ̄` on `{h < ℓ̄}`. -/
theorem cond_noInfo_cont {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω < ℓbar ω}
  have hB : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB
  set ℓs := lstar S G0 u (sandbox ℓbar)
  have hLs : IsLStar S G0 u (sandbox ℓbar) ℓs :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hℓsF : IsStopLevel S.G ℓs := hLs.1.1
  have hseq : ℓs =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h1 := hW G0 u hu B hB
  set E := contEvent S (sandbox ℓbar) h G0 u
  have hBE : (B ∩ E : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hseq] with ω h1
    show (ω ∈ B ∩ {ω | h ω < ℓs ω}) = (ω ∈ B)
    simp only [mem_inter_iff, mem_setOf_eq, B, h1, and_self]
  have hBEs : MeasurableSet[stopSigma S.G ℓs] (B ∩ E) := by
    have := measurableSet_stopSigma_inter_le' hh hℓsF (hB.inter (lt_mem_stopSigma hfin hh hℓsF))
    have e : B ∩ {ω | h ω < ℓs ω} ∩ {ω | h ω ≤ ℓs ω} = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E, contEvent]
      exact ⟨fun h => ⟨h.1.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2.le⟩⟩
    rwa [e] at this
  have L1 : ∫ ω in B ∩ E, princRV M G0.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [setIntegral_ind_belief M hℓsF hvW hBEs, setIntegral_congr_set hBE]
    exact setIntegral_congr_ae hBm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  rw [L1, setIntegral_congr_set hBE] at h1
  have := cond_noInfo_eq hℓbar huniq hh hwp hu hB (fun ω hω => hω.le) h1
  filter_upwards [this] with ω h2 h3 using h2 h3

/-- Under a conditional weak dominance of the sandbox on the stopping event at `h`, the
uninformed agent's continuation response is `h` on `{h = ℓ̄}`. -/
theorem cond_noInfo_stop {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω = ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω = ℓbar ω}
  have hB : MeasurableSet[stopSigma S.G h] B := eq_mem_stopSigma hfin hh hτ
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB
  set ℓs := lstar S G0 u (sandbox ℓbar)
  have hLs : IsLStar S G0 u (sandbox ℓbar) ℓs :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hℓsF : IsStopLevel S.G ℓs := hLs.1.1
  have hseq : ℓs =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h1 := hW G0 u hu B hB
  set E := stopEvent S (sandbox ℓbar) h G0 u
  have hBE : (B ∩ E : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hseq] with ω h1
    show (ω ∈ B ∩ {ω | ℓs ω = h ω}) = (ω ∈ B)
    simp only [mem_inter_iff, mem_setOf_eq, B, h1]
    exact propext ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have hBEs : MeasurableSet[stopSigma S.G ℓs] (B ∩ E) := by
    have hE : MeasurableSet[stopSigma S.G h] E := by
      have := eq_mem_stopSigma hfin hh hℓsF
      have e : {ω | h ω = ℓs ω} = E := by
        ext ω; simp only [mem_setOf_eq, E, stopEvent]; exact eq_comm
      rwa [e] at this
    have := measurableSet_stopSigma_inter_le' hh hℓsF (hB.inter hE)
    have e : B ∩ E ∩ {ω | h ω ≤ ℓs ω} = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E, stopEvent]
      exact ⟨fun h => h.1, fun h => ⟨h, h.2.symm.le⟩⟩
    rwa [e] at this
  have L1 : ∫ ω in B ∩ E, princRV M G0.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [setIntegral_ind_belief M hℓsF hvW hBEs, setIntegral_congr_set hBE]
    exact setIntegral_congr_ae hBm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  rw [L1, setIntegral_congr_set hBE] at h1
  have := cond_noInfo_eq hℓbar huniq hh hwp hu hB (fun ω hω => hω.le) h1
  filter_upwards [this] with ω h2 h3 using h2 h3

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- Pasting two stopping levels that both lie above `h` along an `F_h`-event. -/
lemma isStopLevel_ite_ge {F : Filtration L.Lvl m0} {h σ1 σ2 : Ω → L.Lvl} (hh : IsStopLevel F h)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {R : Set Ω} [DecidablePred (· ∈ R)]
    (hR : MeasurableSet[stopSigma F h] R) (hle1 : ∀ ω ∈ R, h ω ≤ σ1 ω)
    (hle2 : ∀ ω ∉ R, h ω ≤ σ2 ω) :
    IsStopLevel F (fun ω => if ω ∈ R then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have e : {ω | (if ω ∈ R then σ1 ω else σ2 ω) ≤ i} =
      (R ∩ {ω | h ω ≤ i}) ∩ {ω | σ1 ω ≤ i} ∪ (Rᶜ ∩ {ω | h ω ≤ i}) ∩ {ω | σ2 ω ≤ i} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hω : ω ∈ R
    · simp only [hω, if_true, not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun h' => ⟨(hle1 ω hω).trans h', h'⟩, fun h' => h'.2⟩
    · simp only [hω, if_false, false_and, false_or, not_false_eq_true, true_and]
      exact ⟨fun h' => ⟨(hle2 ω hω).trans h', h'⟩, fun h' => h'.2⟩
  rw [e]
  exact ((measurableSet_stopSigma_inter hh hR i).inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stopSigma_inter hh hR.compl i).inter (measurableSet_stop_le h2 i))

/-- The agent's objective only depends on the stopping level up to null sets. -/
lemma agentObj_congr {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ) {ℓ1 ℓ2 : Ω → L.Lvl}
    (h1 : IsStopLevel F.F ℓ1) (h2 : IsStopLevel F.F ℓ2) (he : ℓ1 =ᵐ[M.P] ℓ2) :
    agentObj S F u φ ℓ1 = agentObj S F u φ ℓ2 := by
  rw [agentObj_eq F hu h1 (phi_stop_measurable hφp F h1),
    agentObj_eq F hu h2 (phi_stop_measurable hφp F h2)]
  have hJ : J M u ℓ1 = J M u ℓ2 := by
    unfold J; exact integral_congr_ae (he.mono fun ω h => by simp only [rv, h])
  have hE : eExp M.P (fun ω => -φ (ℓ1 ω) ω) = eExp M.P (fun ω => -φ (ℓ2 ω) ω) :=
    eExp_congr_ae M.P (he.mono fun ω h => by simp only [h])
  rw [hJ, hE]

/-- **Conditional Lemma 4 (necessity of the limit), uninformed agent.** Suppose that on an
`G_h`-event `R ⊆ {h ≤ ℓ̄}` the uninformed agent's continuation response from `h` to `φ` is `ℓ̄`
for every preference. Then `φ` imposes the limit `ℓ̄` on `R` along `G`-stopping levels: for
every `G`-stopping level `s` and every `G_ℓ̄`-event `A ⊆ R ∩ {s > ℓ̄}` of positive probability,
`E[φ_s⁺ ; A] = +∞`. -/
theorem cond_lemma4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hprior : 0 < M.prior) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAR : A ⊆ R)
    (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
    (hpos : M.P A ≠ 0) : ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤ := by
  classical
  haveI := M.isProb
  by_contra hfin
  set Gl : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩ with hGl
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hAm : MeasurableSet A := stopSigma_le S.G ℓbar A hA
  have hAtop : MeasurableSet[Filtration.top' S.G] A :=
    (measurableSet_stopSigma_iff_aux hbarG hA).1
  have hθA := pos_good (S := S) hprior hAtop hpos
  have hvW := contW_of_principal L M.hv
  have hsm := measurable_stop hs
  have hbm := measurable_stop hbarG
  have hmeasφ : ∀ ℓ, IsStopLevel S.G ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable (F := Gl) hφ.2.1 hℓ
  have hD : ∀ ℓ, IsStopLevel S.G ℓ → Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    fun ℓ hℓ => memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓ, hℓ⟩)
  have hsA : ∀ᵐ ω ∂M.P, ω ∈ A → φ (s ω) ω ≠ ⊤ := by
    have h := ae_lt_top' (μ := M.P.restrict A)
      (measurable_ereal_toENNReal.comp (hmeasφ s hs)).aemeasurable hfin
    rw [ae_restrict_iff' hAm] at h
    filter_upwards [h] with ω hω hωA
    have := hω hωA
    simp only [Function.comp] at this
    intro htop; rw [htop] at this; simp at this
  set f1 : Ω → ℝ := fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (ℓbar ω)) with hf1
  set f0 : Ω → ℝ := fun ω => (1 - M.θ ω) * (M.v.bad (s ω) - M.v.bad (ℓbar ω)) with hf0
  obtain ⟨Ca, hCa⟩ := exists_bound _ hvW.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
  have hga := measurable_comp_lvl hsm hvW.1
  have hgb := measurable_comp_lvl hbm hvW.1
  have hba := measurable_comp_lvl hsm hvW.2
  have hbb := measurable_comp_lvl hbm hvW.2
  have hf1i : Integrable f1 M.P := by
    refine Integrable.of_bound (M.θ_meas.mul (hga.sub hgb)).aestronglyMeasurable (Ca + Ca)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf1]
    simp only
    rw [abs_mul]
    have := θ_abs_le M ω
    have h2 : |M.v.good (s ω) - M.v.good (ℓbar ω)| ≤ Ca + Ca :=
      (abs_sub _ _).trans (add_le_add (hCa _) (hCa _))
    nlinarith [abs_nonneg (M.θ ω), abs_nonneg (M.v.good (s ω) - M.v.good (ℓbar ω))]
  have hf0i : Integrable f0 M.P := by
    refine Integrable.of_bound ((measurable_const.sub M.θ_meas).mul (hba.sub hbb)).aestronglyMeasurable
      (Cb + Cb) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf0]
    simp only
    rw [abs_mul]
    have h1 : |1 - M.θ ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [θ_nonneg M ω, θ_le_one M ω]
    have h2 : |M.v.bad (s ω) - M.v.bad (ℓbar ω)| ≤ Cb + Cb :=
      (abs_sub _ _).trans (add_le_add (hCb _) (hCb _))
    nlinarith [abs_nonneg (1 - M.θ ω), abs_nonneg (M.v.bad (s ω) - M.v.bad (ℓbar ω))]
  set c1 : ℝ := ∫ ω in A, f1 ω ∂M.P with hc1
  set c0 : ℝ := ∫ ω in A, f0 ω ∂M.P with hc0
  set K : ℝ := ∫ ω in A, ((φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) ∂M.P with hK
  have hc1pos : 0 < c1 := by
    rw [hc1, setIntegral_pos_iff_support_of_nonneg_ae _ hf1i.integrableOn]
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hθA) (measure_mono ?_)
      rintro ω ⟨hωA, hω1⟩
      refine ⟨?_, hωA⟩
      simp only [Function.mem_support, hf1, Set.mem_ofPred_eq] at hω1 ⊢
      rw [hω1, one_mul]
      have hlt := hAs ω hωA
      have := M.hv.good_strictMono (L.nonneg (ℓbar ω).2) (L.nonneg (s ω).2) hlt
      linarith
    · rw [EventuallyLE, ae_restrict_iff' hAm]
      refine ae_of_all _ fun ω hωA => ?_
      simp only [Pi.zero_apply, hf1]
      exact mul_nonneg (θ_nonneg M ω) (by
        have := (v_facts M.hv (hAs ω hωA).le).1; linarith)
  set α : ℝ := max 1 ((K - c0) / c1) with hα
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαc : K - c0 ≤ α * c1 := by
    have : (K - c0) / c1 ≤ α := le_max_right _ _
    rwa [div_le_iff₀ hc1pos] at this
  set u : StatePayoff := M.v.comp (kink α) with hu_def
  have hu : u ∈ AgentPrefs M.v := kink_mem hα1
  have huW := contW_of_prefs L M.hv hu
  -- the agent's continuation response
  set ℓc := contLStar S Gl u φ h with hℓcdef
  have hρ : IsContLStar S Gl u φ h ℓc := isContLStar_contLStar (hwp Gl u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρ.1.1
  have hℓch : ∀ᵐ ω ∂M.P, h ω ≤ ℓc ω := hρ.1.2.1
  have hK0u := hK0 u hu
  -- a pointwise version of `ℓc`, equal to `ℓ̄` on `R`
  set ℓm : Ω → L.Lvl := fun ω => if ω ∈ R then ℓbar ω else max (ℓc ω) (h ω) with hℓmdef
  have hℓmG : IsStopLevel S.G ℓm :=
    isStopLevel_ite_ge hh hbarG (isStopLevel_max hℓcG hh) hR hRle fun ω _ => le_max_right _ _
  have hℓmh : ∀ ω, h ω ≤ ℓm ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hℓmdef, if_pos hω]; exact hRle ω hω
    · simp only [hℓmdef, if_neg hω]; exact le_max_right _ _
  have hae : ℓm =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓch] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hℓmdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hℓmdef, if_neg hω]; exact max_eq_left h2
  have hobjm : agentObj S Gl u φ ℓm = agentObj S Gl u φ ℓc :=
    agentObj_congr Gl huW hφ.2.1 hℓmG hℓcG hae
  -- the deviation
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then s ω else ℓm ω with hℓ'
  have hAm' : MeasurableSet[stopSigma S.G ℓm] A :=
    stopSigma_of_eq_on hbarG hA fun ω hω => by simp only [hℓmdef, if_pos (hAR hω)]
  have hℓ'G : IsStopLevel S.G ℓ' := isStopLevel_piece2 hℓmG hs hAm' fun ω hω => by
    simp only [hℓmdef, if_pos (hAR hω)]; exact (hAs ω hω).le
  have hℓmbar : ∀ ω ∈ A, ℓm ω = ℓbar ω := fun ω hω => by simp only [hℓmdef, if_pos (hAR hω)]
  have hge : agentObj S Gl u φ ℓm ≤ agentObj S Gl u φ ℓ' := by
    by_cases hbot : agentObj S Gl u φ ℓm = ⊥
    · rw [hbot]; exact bot_le
    have htop : ∀ᵐ ω ∂M.P, φ (ℓm ω) ω ≠ ⊤ := by
      by_contra hcon
      have hB : MeasurableSet {ω | φ (ℓm ω) ω = ⊤} := hmeasφ ℓm hℓmG (measurableSet_singleton ⊤)
      have hpos' : M.P {ω | φ (ℓm ω) ω = ⊤} ≠ 0 := by
        rw [ae_iff] at hcon
        simpa only [ne_eq, not_not] using hcon
      apply hbot
      refine eExp_eq_bot_of_ae M.P hB hpos' (ae_of_all _ fun ω hω => ?_)
      rw [Set.mem_ofPred_eq] at hω
      rw [hω]; exact EReal.sub_top _
    have hfin_s : ∀ᵐ ω ∂M.P, φ (ℓm ω) ω ≠ ⊤ ∧ φ (ℓm ω) ω ≠ ⊥ := by
      filter_upwards [htop, hninf ℓm hℓmG] with ω h1 h2 using ⟨h1, h2⟩
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin_s, hsA, hninf s hs] with ω hb ha hn
      by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]; exact ⟨ha hω, hn⟩
      · simp only [hℓ', hω, if_false]; exact hb
    have hUs := integrable_ind_belief M hℓmG huW
    have hU' := integrable_ind_belief M hℓ'G huW
    have e1 : agentObj S Gl u φ ℓm =
        ((J M u ℓm - ∫ ω, (φ (ℓm ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hUs.sub (hD ℓm hℓmG))
        (X := fun ω => ((u.ind (belief M S.G ℓm ω) (ℓm ω) : ℝ) : EReal) - φ (ℓm ω) ω)
        (by filter_upwards [hfin_s] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hUs (hD ℓm hℓmG)]
      congr 2
      exact payVal_eq M hℓmG huW
    have e2 : agentObj S Gl u φ ℓ' =
        ((J M u ℓ' - ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hU'.sub (hD ℓ' hℓ'G))
        (X := fun ω => ((u.ind (belief M S.G ℓ' ω) (ℓ' ω) : ℝ) : EReal) - φ (ℓ' ω) ω)
        (by filter_upwards [hfin'] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hU' (hD ℓ' hℓ'G)]
      congr 2
      exact payVal_eq M hℓ'G huW
    rw [e1, e2, EReal.coe_le_coe_iff]
    have hJ : J M u ℓ' - J M u ℓm = α * c1 + c0 := by
      unfold J
      rw [← integral_sub (integrable_rv M huW (measurable_stop hℓ'G))
        (integrable_rv M huW (measurable_stop hℓmG))]
      have : (fun ω => rv M u ℓ' ω - rv M u ℓm ω) = A.indicator (fun ω => α * f1 ω + f0 ω) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, hu_def, rv_kink M.hv hα1 M rfl, rv_kink M.hv hα1 M rfl]
          simp only [hℓ', hω, if_true, hf1, hf0, hℓmbar ω hω]; ring
        · rw [Set.indicator_of_notMem hω]
          simp only [rv, hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm, integral_add ((hf1i.const_mul α).integrableOn) hf0i.integrableOn,
        integral_const_mul]
    have hΦ : ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P - ∫ ω, (φ (ℓm ω) ω).toReal ∂M.P = K := by
      rw [← integral_sub (hD ℓ' hℓ'G) (hD ℓm hℓmG)]
      have : (fun ω => (φ (ℓ' ω) ω).toReal - (φ (ℓm ω) ω).toReal) =
          A.indicator (fun ω => (φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; simp only [hℓ', hω, if_true, hℓmbar ω hω]
        · rw [Set.indicator_of_notMem hω]; simp only [hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm]
    linarith
  have hopt : IsContOpt S Gl u φ h ℓ' := by
    refine ⟨hℓ'G, ae_of_all _ fun ω => ?_, fun ℓ'' h1 h2 => ?_⟩
    · by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]
        exact (hℓmh ω).trans (by rw [hℓmbar ω hω]; exact (hAs ω hω).le)
      · simp only [hℓ', hω, if_false]; exact hℓmh ω
    · exact (hρ.1.2.2 ℓ'' h1 h2).trans (hobjm ▸ hge)
  have hle := hρ.2 ℓ' hopt
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hK0u] with ω h1 h2 hωA
  simp only [hℓ', hωA, if_true] at h1
  have e : ℓc ω = ℓbar ω := h2 (hAR hωA)
  rw [e] at h1
  exact absurd (hAs ω hωA) (not_lt.2 h1)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma ereal_cases (x : EReal) : x = ⊥ ∨ x = ⊤ ∨ ∃ r : ℝ, x = r := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | top => exact Or.inr (Or.inl rfl)
  | coe r => exact Or.inr (Or.inr ⟨r, rfl⟩)

/-- The negative part of a restriction is dominated. -/
lemma eExp_indicator_ne_bot (P : Measure Ω) {X : Ω → EReal} (hX : eExp P X ≠ ⊥) (B : Set Ω)
    (hB : MeasurableSet B) : eExp P (B.indicator X) ≠ ⊥ := by
  intro h
  have h1 := eExp_split P X hB
  rw [h, EReal.bot_add] at h1
  exact hX h1

/-- An extended expectation that is neither `⊥` nor `⊤` is a real number. -/
lemma eExp_real_of_ne (P : Measure Ω) {X : Ω → EReal} (h1 : eExp P X ≠ ⊥) (h2 : eExp P X ≠ ⊤) :
    ∃ r : ℝ, eExp P X = (r : EReal) :=
  ⟨(eExp P X).toReal, (EReal.coe_toReal h2 h1).symm⟩

/-- An extended expectation is `< ⊤` when the positive part is integrable. -/
lemma eExp_ne_top_of_lintegral (P : Measure Ω) {X : Ω → EReal}
    (h : ∫⁻ ω, (X ω).toENNReal ∂P ≠ ⊤) : eExp P X ≠ ⊤ := by
  unfold eExp
  split_ifs with hN
  · exact bot_ne_top
  · rw [← ENNReal.ofReal_toReal h]
    simp only [EReal.coe_ennreal_ofReal]
    rw [← ENNReal.ofReal_toReal hN]
    simp only [EReal.coe_ennreal_ofReal]
    rw [← EReal.coe_sub]; exact EReal.coe_ne_top _

/-- With no infinite subsidy and class (D), the transfer term `E[-φ_ℓ]` is never `+∞` at a
`G`-stopping level (restricted to any event). -/
lemma eExp_negphi_ne_top {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hninf : NoInfSubsidy S φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) (B : Set Ω)
    (hB : MeasurableSet B) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  haveI := M.isProb
  have hD : Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓ, hℓ⟩)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ENNReal.ofReal |(φ (ℓ ω) ω).toReal| := by
    filter_upwards [hninf ℓ hℓ] with ω hω
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      induction h : φ (ℓ ω) ω using EReal.rec with
      | bot => exact absurd h hω
      | top => simp
      | coe x =>
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
    · rw [indicator_of_notMem hb]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  exact (hD.abs.lintegral_lt_top).ne

/-- **Non-degeneracy.** If `ℓ̄` is not a.s. the top level on `R`, the uninformed agent's
continuation objective is not `-∞`. -/
lemma contObj_ne_bot {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0) :
    agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h)
      ≠ ⊥ := by
  intro hbot
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρ := isContLStar_contLStar (hwp G0 u hu h hh)
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hopt : IsContOpt S G0 u φ h (fun _ => topL) :=
    ⟨isStopLevel_const S.G topL, ae_of_all _ fun ω => le_top' (h ω),
      fun ℓ' h1 h2 => (hρ.1.2.2 ℓ' h1 h2).trans (le_of_eq hbot) |>.trans bot_le⟩
  have hle := hρ.2 _ hopt
  apply hRtop
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hK0u] with ω h1 h2 hω
  rw [h2 hω.1] at h1
  exact absurd (le_antisymm (le_top' _) h1) (ne_of_lt hω.2)

/-- **The informed agent does not stop before `ℓ̄` on `R`** (conditional version of
`ge_of_lstar`). Let `F` reveal an event at `ℓ̄`. If on the `G_h`-event `R ⊆ {h ≤ ℓ̄}` the
uninformed agent's continuation response is `ℓ̄`, then so is (at least) the informed agent's. -/
theorem cond_ge {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0)
    {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, ω ∈ R →
      ℓbar ω ≤ contLStar S (revealL S hfin hℓbar.1.1 hCm) u φ h ω := by
  classical
  haveI := M.isProb
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set τ := ℓbar
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  set F : Learning S := revealL S hfin hτ hCm
  have huW := contW_of_prefs L M.hv hu
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  -- the uninformed response
  set ℓc := contLStar S G0 u φ h
  have hρc : IsContLStar S G0 u φ h ℓc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρc.1.1
  have hcbot := contObj_ne_bot hwp hh hu hK0u hRtop
  -- the informed response
  set ℓs := contLStar S F u φ h
  have hρs : IsContLStar S F u φ h ℓs := isContLStar_contLStar (hwp F u hu h hh)
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  set ℓs' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs'F : IsStopLevel F.F ℓs' := isStopLevel_max hℓsF hhF
  have hℓs'eq : ℓs' =ᵐ[M.P] ℓs := by
    filter_upwards [hρs.1.2.1] with ω h1; exact max_eq_left h1
  set ℓc' : Ω → L.Lvl := fun ω => max (ℓc ω) (h ω)
  have hℓc'G : IsStopLevel S.G ℓc' := isStopLevel_max hℓcG hh
  have hℓc'eq : ℓc' =ᵐ[M.P] ℓc := by
    filter_upwards [hρc.1.2.1] with ω h1; exact max_eq_left h1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hτ hCm hℓs'F
  set m : Ω → L.Lvl := fun ω => min (ℓs' ω) (τ ω)
  set a : Ω → L.Lvl := fun ω => if ω ∈ R then m ω else ℓc' ω with hadef
  set b : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓc' ω with hbdef
  have haG : IsStopLevel S.G a := isStopLevel_ite_ge hh hminG hℓc'G hR
    (fun ω hω => le_min (le_max_right _ _) (hRle ω hω)) fun ω _ => le_max_right _ _
  have hbG : IsStopLevel S.G b := isStopLevel_ite_ge hh hτ hℓc'G hR hRle fun ω _ => le_max_right _ _
  have hbeq : b =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓc'eq] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hbdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hbdef, if_neg hω]; exact h2
  have hah : ∀ ω, h ω ≤ a ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hadef, if_pos hω]; exact le_min (le_max_right _ _) (hRle ω hω)
    · simp only [hadef, if_neg hω]; exact le_max_right _ _
  have hGopt : agentObj S G0 u φ a ≤ agentObj S G0 u φ b := by
    rw [agentObj_congr G0 huW hφ.2.1 hbG hℓcG hbeq]
    exact hρc.1.2.2 a haG (ae_of_all _ hah)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ R then max (ℓs' ω) (τ ω) else ℓs' ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 := isStopLevel_ite_ge hhF (isStopLevel_max hℓs'F hτF) hℓs'F hRF
    (fun ω _ => (le_max_right _ _).trans (le_max_left _ _)) fun ω _ => le_max_right _ _
  -- the comparison on `B = R ∩ {ℓs' < τ}`
  set B : Set Ω := R ∩ {ω | ℓs' ω < τ ω} with hBdef
  have hBm : MeasurableSet B := hRm.inter (measurableSet_lt (measurable_stop hℓs'F) (measurable_stop hτ))
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 F h
  have hmeasG : ∀ ℓ', IsStopLevel S.G ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 G0 h
  -- `φ_τ` is finite on `R`
  have hΨc : eExp M.P (Φ ℓc) ≠ ⊥ := by
    intro hb; apply hcbot
    rw [agentObj_eq G0 huW hℓcG (hmeasG _ hℓcG)]
    change ((J M u ℓc : ℝ) : EReal) + eExp M.P (Φ ℓc) = ⊥
    rw [hb, EReal.add_bot]
  have hcfin : ∀ᵐ ω ∂M.P, φ (ℓc ω) ω ≠ ⊤ := by
    have h1 := lintegral_neg_ne_top_of_eExp_ne_bot M.P hΨc
    have h2 := ae_lt_top' ((measurable_ereal_toENNReal.comp (hmeasG _ hℓcG)).aemeasurable)
      (by simp only [Φ, neg_neg] at h1; exact h1)
    filter_upwards [h2] with ω hω htop
    simp only [Function.comp, htop] at hω
    simp at hω
  have hτR : ∀ᵐ ω ∂M.P, ω ∈ R → φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥ := by
    filter_upwards [hcfin, hK0u, hninf τ hτ] with ω h1 h2 h3 hω
    rw [← h2 hω]; exact ⟨h1, h2 hω ▸ h3⟩
  have hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ, hτ⟩)
  set aa : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have haa : eExp M.P (B.indicator (Φ τ)) = (aa : EReal) := by
    have : B.indicator (Φ τ) =ᵐ[M.P] B.indicator (fun ω => ((-(φ (τ ω) ω).toReal : ℝ) : EReal)) := by
      filter_upwards [hτR] with ω hω
      by_cases hb : ω ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal (hω hb.1).1 (hω hb.1).2]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P this]
    exact eExp_indicator_coe M.P hτI.neg (ae_of_all _ fun _ => rfl) hBm
  -- `z = E[-φ_b ; Bᶜ]` is a real number
  have hzbot : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊥ := by
    have e : Bᶜ.indicator (Φ b) =ᵐ[M.P] Bᶜ.indicator (Φ ℓc) := by
      filter_upwards [hbeq] with ω hω
      by_cases hb : ω ∈ Bᶜ
      · rw [indicator_of_mem hb, indicator_of_mem hb]; simp only [Φ, hω]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P e]
    exact eExp_indicator_ne_bot M.P hΨc _ hBm.compl
  have hztop : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊤ := eExp_negphi_ne_top hφ hninf hbG _ hBm.compl
  obtain ⟨z, hz⟩ := eExp_real_of_ne M.P hzbot hztop
  -- the splittings
  have ea1 : B.indicator (Φ a) = B.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hadef, if_pos hb.1, m]; rw [min_eq_left hb.2.le]
    · simp only [indicator_of_notMem hb]
  have ea2 : Bᶜ.indicator (Φ a) = Bᶜ.indicator (Φ b) := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hadef, hbdef, m]
      by_cases hr : ω ∈ R
      · rw [if_pos hr, if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [min_eq_right (not_lt.1 this)]
      · rw [if_neg hr, if_neg hr]
    · simp only [indicator_of_notMem hb]
  have eb1 : B.indicator (Φ b) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hbdef, if_pos hb.1]
    · simp only [indicator_of_notMem hb]
  have e11 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_pos hb.1]; rw [max_eq_right hb.2.le]
    · simp only [indicator_of_notMem hb]
  have e12 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [max_eq_left (not_lt.1 this)]
      · rw [if_neg hr]
    · simp only [indicator_of_notMem hb]
  set x := eExp M.P (B.indicator (Φ ℓs'))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓs'))
  -- payoff identities
  have hJ1 := J_diff_C M huW (measurable_stop hℓ1F) (measurable_stop hℓs'F) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by
      simp only [hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        exact max_eq_left (not_lt.1 this)
      · rw [if_neg hr])
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_pos hb.1]; exact max_eq_right hb.2.le)
    (ae_of_all _ fun _ _ => rfl)
  have hJ2 := J_diff_C M huW (measurable_stop hbG) (measurable_stop haG) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by
      simp only [hadef, hbdef, m]
      by_cases hr : ω ∈ R
      · rw [if_pos hr, if_pos hr]
        have : ¬ ℓs' ω < τ ω := fun h' => hb ⟨hr, h'⟩
        rw [min_eq_right (not_lt.1 this)]
      · rw [if_neg hr, if_neg hr])
    (ae_of_all _ fun ω hb => by simp only [hbdef, if_pos hb.1])
    (ae_of_all _ fun ω hb => by simp only [hadef, if_pos hb.1, m]; exact min_eq_left hb.2.le)
  have hJeq : J M u ℓ1 - J M u ℓs' = J M u b - J M u a := by rw [hJ1, hJ2]
  -- the uninformed comparison, rewritten
  rw [agentObj_eq G0 huW haG (hmeasG _ haG), agentObj_eq G0 huW hbG (hmeasG _ hbG)] at hGopt
  change ((J M u a : ℝ) : EReal) + eExp M.P (Φ a) ≤ ((J M u b : ℝ) : EReal) + eExp M.P (Φ b) at hGopt
  rw [eExp_split M.P (Φ a) hBm, ea1, ea2, hz, eExp_split M.P (Φ b) hBm, eb1, haa, hz] at hGopt
  have hx : ((J M u a : ℝ) : EReal) + x ≤ ((J M u b + aa : ℝ) : EReal) := by
    rw [← add_assoc, ← add_assoc, ereal_add_coe_le_iff, ← EReal.coe_add] at hGopt
    exact hGopt
  have hbetter : agentObj S F u φ ℓs' ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓs'F (hmeasF _ hℓs'F), agentObj_eq F huW hℓ1F (hmeasF _ hℓ1F)]
    change ((J M u ℓs' : ℝ) : EReal) + eExp M.P (Φ ℓs') ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [eExp_split M.P (Φ ℓs') hBm, eExp_split M.P (Φ ℓ1) hBm, e11, e12, haa, ← add_assoc,
      ← add_assoc]
    have key : ((J M u ℓs' : ℝ) : EReal) + x ≤ ((J M u ℓ1 : ℝ) : EReal) + (aa : EReal) := by
      rcases ereal_cases x with hxb | hxt | ⟨xr, hxr⟩
      · rw [hxb, EReal.add_bot]; exact bot_le
      · rw [hxt, EReal.coe_add_top] at hx; exact absurd hx (not_le.2 (EReal.coe_lt_top _))
      · rw [hxr, ← EReal.coe_add] at hx ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at *
        linarith
    exact add_le_add key le_rfl
  have hobj_eq : agentObj S F u φ ℓs' = agentObj S F u φ ℓs :=
    agentObj_congr F huW hφ.2.1 hℓs'F hℓsF hℓs'eq
  have hopt1 : IsContOpt S F u φ h ℓ1 := by
    refine ⟨hℓ1F, ae_of_all _ fun ω => ?_, fun ℓ' h1 h2 => ?_⟩
    · simp only [hℓ1def]
      by_cases hr : ω ∈ R
      · rw [if_pos hr]; exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [if_neg hr]; exact le_max_right _ _
    · exact (hρs.1.2.2 ℓ' h1 h2).trans (hobj_eq ▸ hbetter)
  filter_upwards [hρs.2 ℓ1 hopt1, hℓs'eq] with ω h1 h2 hω
  simp only [hℓ1def, if_pos hω] at h1
  exact (le_max_right _ _).trans h1

/-- Finite `L`: the transfer term `E[-φ_ℓ ; B]` is never `+∞`, at any measurable level. -/
lemma eExp_negphi_ne_top_fin {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hninf : NoInfSubsidy S φ) (ℓ : Ω → L.Lvl) (B : Set Ω) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := hfin.fintype
  have hD : ∀ l : L.Lvl, Integrable (fun ω => (φ l ω).toReal) M.P := fun l =>
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨fun _ => l, isStopLevel_const S.G l⟩)
  have hnb : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
    ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ∑ l : L.Lvl, ENNReal.ofReal |(φ l ω).toReal| := by
    filter_upwards [hnb] with ω hω
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ENNReal.ofReal |(φ l ω).toReal|)
      (fun _ _ => bot_le) (Finset.mem_univ (ℓ ω)))
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      induction h : φ (ℓ ω) ω using EReal.rec with
      | bot => exact absurd h (hω _)
      | top => simp
      | coe x =>
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
    · rw [indicator_of_notMem hb]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_finsetSum]
  swap
  · intro l _
    exact (measurable_ereal_toReal.comp ((hφ.1.1 l).mono (S.G.le l) le_rfl)).abs.ennreal_ofReal
  exact ENNReal.sum_ne_top.2 fun l _ => ((hD l).abs.lintegral_lt_top).ne

/-- The positive part of `φ` at a `G`-stopping level off `C` forces the agent's transfer term
to `-∞` when the agent's level agrees with it off `C` and `C` misses `{ξ ≥ 1/2}`. -/
lemma eExp_bot_of_offC {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {C A : Set Ω} {ℓ s' : Ω → L.Lvl} (hs' : IsStopLevel S.G s') (heq : ∀ ω, ω ∉ C → s' ω = ℓ ω)
    (hN : ∀ ω, 1 / 2 ≤ ξ ω → ω ∉ C) (hhalf : M.P {ω | 1 / 2 ≤ ξ ω} ≠ 0)
    (hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A)
    (h4 : ∫⁻ ω in A, (φ (s' ω) ω).toENNReal ∂M.P = ⊤) :
    eExp M.P (fun ω => -φ (ℓ ω) ω) = ⊥ := by
  classical
  set f : Ω → ℝ≥0∞ := A.indicator (fun ω => (φ (s' ω) ω).toENNReal)
  have hfG : Measurable[S.G ⟨L.top, top_mem L⟩] f :=
    (measurable_ereal_toENNReal.comp (phi_stop_meas_G hφp hs')).indicator hAG
  have hprod := lintegral_mul_xi S hξ hind (le_Mg S hfG) (1 / 2)
  have hfA : ∫⁻ ω, f ω ∂M.P = ⊤ := by
    rw [lintegral_indicator (S.G.le _ _ hAG)]; exact h4
  rw [hfA, ENNReal.top_mul hhalf] at hprod
  unfold eExp
  rw [if_pos]
  refine top_le_iff.1 (hprod ▸ lintegral_mono fun ω => ?_)
  by_cases h : ω ∈ A ∧ 1 / 2 ≤ ξ ω
  · have hl : s' ω = ℓ ω := heq ω (hN ω h.2)
    simp only [f, indicator_of_mem h.1, indicator_of_mem (show ω ∈ {ω | 1 / 2 ≤ ξ ω} from h.2),
      Pi.one_apply, mul_one, neg_neg, hl, le_refl]
  · by_cases hA : ω ∈ A
    · have : ω ∉ {ω | 1 / 2 ≤ ξ ω} := fun h' => h ⟨hA, h'⟩
      simp only [indicator_of_notMem this, mul_zero, zero_le]
    · simp only [f, indicator_of_notMem hA, zero_mul, zero_le]

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Conditional Corollary 2.** If, on a `G_h`-event `R`, the uninformed agent's continuation
response is `ℓ̄` and `φ` imposes the pathwise hard limit `ℓ̄` along `G`-stopping levels, then
under every learning process the agent's continuation response from `h` stays below `ℓ̄` on `R`. -/
theorem cond_cor2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω}
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, ω ∈ R → ℓbar ω < s ω → φ (s ω) ω = ⊤)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_cases hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) = 0
  · rw [measure_eq_zero_iff_ae_notMem] at hRtop
    filter_upwards [hRtop] with ω h1 h2
    have h3 : ¬ ((ℓbar ω : L.Lvl) : ℝ) < L.top := fun h3 => h1 ⟨h2, h3⟩
    have he : ℓbar ω = topL := le_antisymm (le_top' _) (by
      show L.top ≤ ((ℓbar ω : L.Lvl) : ℝ); exact not_lt.1 h3)
    rw [he]; exact le_top' _
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤ :=
    ae_all_iff.2 fun l => hlim _ (isStopLevel_const S.G l)
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hcbot := contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρc.1.1 i)
  have hge := hρ.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) =
      agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (phi_stop_measurable hφ.2.1 F hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  rw [hobjc] at hge
  set ℓ' := contLStar S F u φ h
  by_contra hcon
  have hB : MeasurableSet {ω | φ (ℓ' ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 F hρ.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓ' ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hall) h0)
    simp only [mem_setOf_eq, _root_.not_imp, not_le] at hω
    by_cases ht : ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤
    · right; exact ht _ hω.1 hω.2
    · left; exact ht
  apply hcbot
  refine le_bot_iff.1 (hge.trans (le_of_eq ?_))
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma stopSigma_Gtop {G : Filtration L.Lvl m0} {h : Ω → L.Lvl} (hh : IsStopLevel G h) {R : Set Ω}
    (hR : MeasurableSet[stopSigma G h] R) : MeasurableSet[G ⟨L.top, top_mem L⟩] R := by
  have := measurableSet_stopSigma_inter hh hR ⟨L.top, top_mem L⟩
  rwa [show {ω | h ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' (h ω),
    inter_univ] at this

/-- **Finite transfer at `ℓ̄` on `R`.** If the uninformed agent's continuation response is `ℓ̄`
on `R` and `ℓ̄` is not a.s. the top level on `R`, the transfer at `ℓ̄` is a.s. not `+∞` on `R`. -/
lemma cond_fin_bar {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0) :
    ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≠ ⊤ := by
  classical
  by_contra hcon
  have hcbot := contObj_ne_bot hwp hh hu hK0u hRtop
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  set ℓc := contLStar S G0 u φ h
  have hB : MeasurableSet {ω | φ (ℓc ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 G0 hρc.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓc ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hK0u) h0)
    simp only [mem_setOf_eq, _root_.not_imp, ne_eq, not_not] at hω
    by_cases he : ℓc ω = ℓbar ω
    · right; show φ (ℓc ω) ω = ⊤; rw [he]; exact hω.2
    · left; simp only [mem_setOf_eq, _root_.not_imp]; exact ⟨hω.1, he⟩
  apply hcbot
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **The informed agent does not stop before the revelation level on `R`** (conditional version
of `ge_of_lstar2`). Let `F` reveal an event at a `G`-stopping level `τ0 ≤ ℓ̄` with `τ0 ≥ h` on `R`.
If on the `G_h`-event `R ⊆ {h ≤ ℓ̄}` the uninformed agent's continuation response is `ℓ̄`, then the
informed agent's continuation response is at least `τ0` on `R`. -/
theorem cond_ge0 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω) {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, ω ∈ R →
      τ0 ω ≤ contLStar S (revealL S hfin hτ0 hCm) u φ h ω := by
  classical
  haveI := M.isProb
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set τ := ℓbar
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  set F : Learning S := revealL S hfin hτ0 hCm
  have huW := contW_of_prefs L M.hv hu
  have hτ0F : IsStopLevel F.F τ0 :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ0 i)
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  -- the uninformed response
  set ℓc := contLStar S G0 u φ h
  have hρc : IsContLStar S G0 u φ h ℓc := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcG : IsStopLevel S.G ℓc := hρc.1.1
  -- the informed response
  set ℓs := contLStar S F u φ h
  have hρs : IsContLStar S F u φ h ℓs := isContLStar_contLStar (hwp F u hu h hh)
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  set ℓs' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs'F : IsStopLevel F.F ℓs' := isStopLevel_max hℓsF hhF
  have hℓs'eq : ℓs' =ᵐ[M.P] ℓs := by
    filter_upwards [hρs.1.2.1] with ω h1; exact max_eq_left h1
  set ℓc' : Ω → L.Lvl := fun ω => max (ℓc ω) (h ω)
  have hℓc'G : IsStopLevel S.G ℓc' := isStopLevel_max hℓcG hh
  have hℓc'eq : ℓc' =ᵐ[M.P] ℓc := by
    filter_upwards [hρc.1.2.1] with ω h1; exact max_eq_left h1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hτ0 hCm hℓs'F
  set m : Ω → L.Lvl := fun ω => min (ℓs' ω) (τ0 ω)
  set Am : Set Ω := {ω | τ0 ω ≤ m ω} with hAmdef
  have hAm : MeasurableSet[stopSigma S.G m] Am := by
    have e : Am = {ω | m ω < τ0 ω}ᶜ := by ext ω; simp only [Am, mem_setOf_eq, mem_compl_iff, not_lt]
    rw [e]; exact (lt_mem_stopSigma hfin hminG hτ0).compl
  set aR : Ω → L.Lvl := fun ω => if ω ∈ Am then τ ω else m ω with haRdef
  have haRG : IsStopLevel S.G aR :=
    isStopLevel_piece hminG hτ hAm fun ω _ => (min_le_right _ _).trans (hτ0b ω)
  have hhaR : ∀ ω ∈ R, h ω ≤ aR ω := fun ω hω => by
    simp only [haRdef]
    split_ifs
    · exact hRle ω hω
    · exact le_min (le_max_right _ _) (hτ0h ω hω)
  set a : Ω → L.Lvl := fun ω => if ω ∈ R then aR ω else ℓc' ω with hadef
  set b : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓc' ω with hbdef
  have haG : IsStopLevel S.G a := isStopLevel_ite_ge hh haRG hℓc'G hR hhaR
    fun ω _ => le_max_right _ _
  have hbG : IsStopLevel S.G b := isStopLevel_ite_ge hh hτ hℓc'G hR hRle fun ω _ => le_max_right _ _
  have hbeq : b =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓc'eq] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hbdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hbdef, if_neg hω]; exact h2
  have hah : ∀ ω, h ω ≤ a ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hadef, if_pos hω]; exact hhaR ω hω
    · simp only [hadef, if_neg hω]; exact le_max_right _ _
  have hGopt : agentObj S G0 u φ a ≤ agentObj S G0 u φ b := by
    rw [agentObj_congr G0 huW hφ.2.1 hbG hℓcG hbeq]
    exact hρc.1.2.2 a haG (ae_of_all _ hah)
  -- the comparison on `B = R ∩ {ℓs' < τ0}`
  set B : Set Ω := R ∩ {ω | ℓs' ω < τ0 ω} with hBdef
  have hBm : MeasurableSet B := hRm.inter (measurableSet_lt (measurable_stop hℓs'F) (measurable_stop hτ0))
  have hBF : MeasurableSet[stopSigma F.F ℓs'] B := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hℓs'F hRF
    have e : R ∩ {ω | h ω ≤ ℓs' ω} = R :=
      inter_eq_left.2 fun ω _ => show h ω ≤ ℓs' ω from le_max_right _ _
    rw [e] at h1
    exact h1.inter (lt_mem_stopSigma hfin hℓs'F hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ ω else ℓs' ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece2 hℓs'F hτF hBF fun ω hω => hω.2.le.trans (hτ0b ω)
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 F h
  have hmeasG : ∀ ℓ', IsStopLevel S.G ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 G0 h
  -- `φ_τ` is finite on `R`
  have hΨc : eExp M.P (Φ ℓc) ≠ ⊥ := by
    intro hb; apply hcbot
    rw [agentObj_eq G0 huW hℓcG (hmeasG _ hℓcG)]
    change ((J M u ℓc : ℝ) : EReal) + eExp M.P (Φ ℓc) = ⊥
    rw [hb, EReal.add_bot]
  have hcfin : ∀ᵐ ω ∂M.P, φ (ℓc ω) ω ≠ ⊤ := by
    have h1 := lintegral_neg_ne_top_of_eExp_ne_bot M.P hΨc
    have h2 := ae_lt_top' ((measurable_ereal_toENNReal.comp (hmeasG _ hℓcG)).aemeasurable)
      (by simp only [Φ, neg_neg] at h1; exact h1)
    filter_upwards [h2] with ω hω htop
    simp only [Function.comp, htop] at hω
    simp at hω
  have hτR : ∀ᵐ ω ∂M.P, ω ∈ R → φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥ := by
    filter_upwards [hcfin, hK0u, hninf τ hτ] with ω h1 h2 h3 hω
    rw [← h2 hω]; exact ⟨h1, h2 hω ▸ h3⟩
  have hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ, hτ⟩)
  set aa : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have haa : eExp M.P (B.indicator (Φ τ)) = (aa : EReal) := by
    have : B.indicator (Φ τ) =ᵐ[M.P] B.indicator (fun ω => ((-(φ (τ ω) ω).toReal : ℝ) : EReal)) := by
      filter_upwards [hτR] with ω hω
      by_cases hb : ω ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal (hω hb.1).1 (hω hb.1).2]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P this]
    exact eExp_indicator_coe M.P hτI.neg (ae_of_all _ fun _ => rfl) hBm
  -- `z = E[-φ_b ; Bᶜ]` is a real number
  have hzbot : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊥ := by
    have e : Bᶜ.indicator (Φ b) =ᵐ[M.P] Bᶜ.indicator (Φ ℓc) := by
      filter_upwards [hbeq] with ω hω
      by_cases hb : ω ∈ Bᶜ
      · rw [indicator_of_mem hb, indicator_of_mem hb]; simp only [Φ, hω]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P e]
    exact eExp_indicator_ne_bot M.P hΨc _ hBm.compl
  have hztop : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊤ := eExp_negphi_ne_top hφ hninf hbG _ hBm.compl
  obtain ⟨z, hz⟩ := eExp_real_of_ne M.P hzbot hztop
  -- the splittings
  have haB : ∀ ω ∈ B, a ω = ℓs' ω := fun ω hb => by
    have hm : m ω = ℓs' ω := min_eq_left hb.2.le
    have hn : ω ∉ Am := fun h' => absurd (h'.trans_eq hm) (not_le.2 hb.2)
    simp only [hadef, if_pos hb.1, haRdef, if_neg hn, hm]
  have haBc : ∀ ω, ω ∉ B → a ω = b ω := fun ω hb => by
    simp only [hadef, hbdef]
    by_cases hr : ω ∈ R
    · rw [if_pos hr, if_pos hr]
      have h1 : ¬ ℓs' ω < τ0 ω := fun h' => hb ⟨hr, h'⟩
      have hm : m ω = τ0 ω := min_eq_right (not_lt.1 h1)
      have hA : ω ∈ Am := show τ0 ω ≤ m ω from hm.symm.le
      simp only [haRdef, if_pos hA]
    · rw [if_neg hr, if_neg hr]
  have ea1 : B.indicator (Φ a) = B.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ]; rw [haB ω hb]
    · simp only [indicator_of_notMem hb]
  have ea2 : Bᶜ.indicator (Φ a) = Bᶜ.indicator (Φ b) := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ]; rw [haBc ω hb]
    · simp only [indicator_of_notMem hb]
  have eb1 : B.indicator (Φ b) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hbdef, if_pos hb.1]
    · simp only [indicator_of_notMem hb]
  have e11 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_pos hb]
    · simp only [indicator_of_notMem hb]
  have e12 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_neg (show ω ∉ B from hb)]
    · simp only [indicator_of_notMem hb]
  set x := eExp M.P (B.indicator (Φ ℓs'))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓs'))
  -- payoff identities
  have hJ1 := J_diff_C M huW (measurable_stop hℓ1F) (measurable_stop hℓs'F) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_neg hb])
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_pos hb])
    (ae_of_all _ fun _ _ => rfl)
  have hJ2 := J_diff_C M huW (measurable_stop hbG) (measurable_stop haG) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => (haBc ω hb).symm)
    (ae_of_all _ fun ω hb => by simp only [hbdef, if_pos hb.1])
    (ae_of_all _ fun ω hb => haB ω hb)
  have hJeq : J M u ℓ1 - J M u ℓs' = J M u b - J M u a := by rw [hJ1, hJ2]
  -- the uninformed comparison, rewritten
  rw [agentObj_eq G0 huW haG (hmeasG _ haG), agentObj_eq G0 huW hbG (hmeasG _ hbG)] at hGopt
  change ((J M u a : ℝ) : EReal) + eExp M.P (Φ a) ≤ ((J M u b : ℝ) : EReal) + eExp M.P (Φ b) at hGopt
  rw [eExp_split M.P (Φ a) hBm, ea1, ea2, hz, eExp_split M.P (Φ b) hBm, eb1, haa, hz] at hGopt
  have hx : ((J M u a : ℝ) : EReal) + x ≤ ((J M u b + aa : ℝ) : EReal) := by
    rw [← add_assoc, ← add_assoc, ereal_add_coe_le_iff, ← EReal.coe_add] at hGopt
    exact hGopt
  have hbetter : agentObj S F u φ ℓs' ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓs'F (hmeasF _ hℓs'F), agentObj_eq F huW hℓ1F (hmeasF _ hℓ1F)]
    change ((J M u ℓs' : ℝ) : EReal) + eExp M.P (Φ ℓs') ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [eExp_split M.P (Φ ℓs') hBm, eExp_split M.P (Φ ℓ1) hBm, e11, e12, haa, ← add_assoc,
      ← add_assoc]
    have key : ((J M u ℓs' : ℝ) : EReal) + x ≤ ((J M u ℓ1 : ℝ) : EReal) + (aa : EReal) := by
      rcases ereal_cases x with hxb | hxt | ⟨xr, hxr⟩
      · rw [hxb, EReal.add_bot]; exact bot_le
      · rw [hxt, EReal.coe_add_top] at hx; exact absurd hx (not_le.2 (EReal.coe_lt_top _))
      · rw [hxr, ← EReal.coe_add] at hx ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at *
        linarith
    exact add_le_add key le_rfl
  have hobj_eq : agentObj S F u φ ℓs' = agentObj S F u φ ℓs :=
    agentObj_congr F huW hφ.2.1 hℓs'F hℓsF hℓs'eq
  have hopt1 : IsContOpt S F u φ h ℓ1 := by
    refine ⟨hℓ1F, ae_of_all _ fun ω => ?_, fun ℓ' h1 h2 => ?_⟩
    · simp only [hℓ1def]
      split_ifs with hb
      · exact hRle ω hb.1
      · exact le_max_right _ _
    · exact (hρs.1.2.2 ℓ' h1 h2).trans (hobj_eq ▸ hbetter)
  filter_upwards [hρs.2 ℓ1 hopt1, hℓs'eq] with ω h1 h2 hω
  by_contra hlt
  push Not at hlt
  have hb : ω ∈ B := ⟨hω, show ℓs' ω < τ0 ω from h2 ▸ hlt⟩
  simp only [hℓ1def, if_pos hb] at h1
  exact absurd ((h1.trans_lt hlt).trans_le (hτ0b ω)) (lt_irrefl _)

/-- An event revealed at `τ0` belongs to the stopping σ-algebra at `τ0`. -/
lemma C_mem_stopSigma (S : Setting M L) (hfin : L.carrier.Finite) {τ0 : Ω → L.Lvl}
    (hτ0 : IsStopLevel S.G τ0) {C : Set Ω} (hCm : MeasurableSet C) :
    MeasurableSet[stopSigma (revealL S hfin hτ0 hCm).F τ0] C := by
  refine measurableSet_stopSigma_of ?_ fun i => reveal_C S C i
  have h := reveal_C S (τ := τ0) C ⟨L.top, top_mem L⟩
  rw [show {ω | τ0 ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' _,
    inter_univ] at h
  exact le_iSup_F (revealL S hfin hτ0 hCm).F ⟨L.top, top_mem L⟩ h

/-- Under the sandbox the agent never goes beyond `ℓ̄`. -/
lemma sb_le {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) (F : Learning S)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, lstar S F u (sandbox ℓbar) ω ≤ ℓbar ω := by
  classical
  have huW := contW_of_prefs L M.hv hu
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hLF := isLStar_lstar ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have h1 := hLF.1.2 ℓbar hτF
  rw [agentObj_sandbox F huW hτm hτF, if_pos (ae_of_all _ fun _ => le_rfl),
    agentObj_sandbox F huW hτm hLF.1.1] at h1
  by_contra hc
  rw [if_neg hc] at h1
  exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))

/-- **The sandbox agent who learns an event at `τ0 ≤ ℓ̄` does not stop before `τ0`.** -/
lemma sb_ge0 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω) {C : Set Ω} (hCm : MeasurableSet C) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ lstar S (revealL S hfin hτ0 hCm) u (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  set F : Learning S := revealL S hfin hτ0 hCm
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hsb := sandbox_inPhi_v2 hτ
  have hL : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => sandbox ℓbar (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hsb.2.1 F h
  have h0 : (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) = fun _ => (0 : ℝ) := by
    funext ω; simp [sandbox_apply]
  have hτI : Integrable (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) M.P := by
    rw [h0]; exact integrable_const _
  have hτf : ∀ᵐ ω ∂M.P, sandbox ℓbar (ℓbar ω) ω ≠ ⊤ ∧ sandbox ℓbar (ℓbar ω) ω ≠ ⊥ :=
    ae_of_all _ fun ω => by simp [sandbox_apply]
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hτ0 hCm hL.1.1
  have hLG : IsLStar S G0 u (sandbox ℓbar) (lstar S G0 u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 G0 u hu)
  have hGe := sandbox_noInfo hℓbar huniq hu
  refine ge_of_lstar2 huW hfin hL (hFG hτ0) (hFG hτ) hτ0b hmeasF hτI hτf ?_
  intro B hB
  have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓb ω else ℓbar ω) := by
    have hpc := isStopLevel_piece hminG hτ ((lt_mem_stopSigma hfin hminG hτ0).compl)
      (fun ω _ => (min_le_right _ _).trans (hτ0b ω))
    convert hpc using 1
    funext ω
    subst hB
    by_cases h : ℓb ω < τ0 ω
    · have hmm : min (ℓb ω) (τ0 ω) = ℓb ω := min_eq_left h.le
      simp [h, hmm]
    · have hmm : min (ℓb ω) (τ0 ω) = τ0 ω := min_eq_right (not_lt.1 h)
      simp [h, hmm]
  have h1 := hLG.1.2 _ hstop
  rw [agentObj_congr G0 huW hsb.2.1 hLG.1.1 hτ hGe,
    agentObj_eq G0 huW hstop (phi_stop_measurable hsb.2.1 G0 hstop),
    agentObj_eq G0 huW hτ (phi_stop_measurable hsb.2.1 G0 hτ)] at h1
  exact h1

/-- **The sandbox agent who learns good news at `τ0 < ℓ̄` does not stop at `τ0`.** -/
lemma sb_C_ne {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {C : Set Ω} (hCm : MeasurableSet C) (hCθ : ∀ ω ∈ C, M.θ ω = 1)
    (hClt : ∀ ω ∈ C, τ0 ω < ℓbar ω) :
    ∀ᵐ ω ∂M.P, ω ∈ C → lstar S (revealL S hfin hτ0 hCm) u (sandbox ℓbar) ω ≠ τ0 ω := by
  classical
  haveI := M.isProb
  set F : Learning S := revealL S hfin hτ0 hCm
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  have hLF := isLStar_lstar ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hℓbF : IsStopLevel F.F ℓb := hLF.1.1
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτ0F : IsStopLevel F.F τ0 :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ0 i)
  have hle := sb_le hℓbar F hu
  set X : Set Ω := C ∩ {ω | τ0 ω = ℓb ω} with hXdef
  have hXτ0 : MeasurableSet[stopSigma F.F τ0] X :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (eq_mem_stopSigma hfin hτ0F hℓbF)
  have hX : MeasurableSet[stopSigma F.F ℓb] X := stopSigma_of_eq_on hτ0F hXτ0 fun ω hω => hω.2.symm
  have hXm : MeasurableSet X := stopSigma_le _ _ _ hX
  set m : Ω → L.Lvl := fun ω => if ω ∈ X then ℓbar ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m :=
    isStopLevel_piece2 hℓbF hτF hX fun ω hω => by rw [← hω.2]; exact hτ0b ω
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hle] with ω h1
    simp only [hmdef]
    split_ifs
    · exact le_rfl
    · exact h1
  have h1 := hLF.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hle,
    EReal.coe_le_coe_iff] at h1
  have hJ := J_diff_C M huW (measurable_stop hmF) (measurable_stop hℓbF) (C := X)
    (ℓ1' := ℓbar) (ℓ2' := τ0)
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
    (ae_of_all _ fun ω hω => hω.2.symm)
  have hgood : ∀ ω ∈ X, rv M u τ0 ω < rv M u ℓbar ω := by
    obtain ⟨g, hgm, -, hug⟩ := hu
    intro ω hω
    have hθ := hCθ ω hω.1
    simp only [rv, StatePayoff.ind, hθ, hug, StatePayoff.comp, Function.comp, one_mul, sub_self,
      zero_mul, add_zero]
    exact hgm (good_lt M.hv (hClt ω hω.1))
  by_contra hcon
  have hpos : M.P X ≠ 0 := by
    intro h0; apply hcon
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω h hc heq
    exact h ⟨hc, heq.symm⟩
  have hint : 0 < ∫ ω, X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) :=
      ae_of_all _ fun ω => by
        by_cases hω : ω ∈ X
        · simp only [Pi.zero_apply, indicator_of_mem hω]; exact (sub_pos.2 (hgood ω hω)).le
        · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (X.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω)) M.P :=
      ((integrable_rv M huW hτm).sub (integrable_rv M huW (measurable_stop hτ0))).indicator hXm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun ω hω => ?_)
    simp only [Function.mem_support, indicator_of_mem hω]
    exact (sub_pos.2 (hgood ω hω)).ne'
  linarith

/-- Pasting: `σ1` on a `F_h ∩ F_{σ2}`-event `W` where `σ1 ≥ h`, and `σ2` elsewhere. -/
lemma isStopLevel_ite_mixed {F : Filtration L.Lvl m0} {h σ1 σ2 : Ω → L.Lvl} (hh : IsStopLevel F h)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {W : Set Ω} [DecidablePred (· ∈ W)]
    (hWh : MeasurableSet[stopSigma F h] W) (hW2 : MeasurableSet[stopSigma F σ2] W)
    (hle1 : ∀ ω ∈ W, h ω ≤ σ1 ω) :
    IsStopLevel F (fun ω => if ω ∈ W then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have e : {ω | (if ω ∈ W then σ1 ω else σ2 ω) ≤ i} =
      (W ∩ {ω | h ω ≤ i}) ∩ {ω | σ1 ω ≤ i} ∪ ({ω | σ2 ω ≤ i} \ (W ∩ {ω | σ2 ω ≤ i})) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_diff]
    by_cases hω : ω ∈ W
    · simp only [hω, if_true, true_and, not_true_eq_false, and_false, or_false]
      constructor
      · intro h'; exact Or.inl ⟨(hle1 ω hω).trans h', h'⟩
      · rintro (h' | ⟨h1, h2⟩)
        · exact h'.2
        · exact absurd h1 h2
    · simp only [hω, if_false, false_and, false_or, not_false_eq_true, and_true]
  rw [e]
  exact ((measurableSet_stopSigma_inter hh hWh i).inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stop_le h2 i).diff (measurableSet_stopSigma_inter h2 hW2 i))

open Classical in
/-- **Conditional option property, core.** Suppose `φ` weakly conditionally dominates the
sandbox on the continuation event at `h`, that on the `G_h`-event `R ⊆ {h ≤ ℓ̄}` the uninformed
response is `ℓ̄`, that no agent goes beyond `ℓ̄` on `R`, and that the uninformed continuation
objectives are not `-∞`. Then the transfer at a `G`-stopping level `τ0 ∈ [h, ℓ̄]` cannot undercut the
transfer at `ℓ̄` by a margin `d > 0` on a `G`-event `A' ⊆ R ∩ {τ0 < ℓ̄}` of positive probability. -/
theorem cond_option_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω)
    (hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0) {d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', τ0 ω < ℓbar ω ∧ φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
      φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      (φ (τ0 ω) ω).toReal + d ≤ (φ (ℓbar ω) ω).toReal) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hτ
  have hτ0m := measurable_stop hτ0
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hA'm : MeasurableSet A' := S.G.le topL _ hA'G
  -- the good-state part of `A'`
  set C : Set Ω := A' ∩ {ω | M.θ ω = 1} with hCdef
  have hCm : MeasurableSet C := hA'm.inter (M.θ_meas (measurableSet_singleton 1))
  have hCpos : M.P C ≠ 0 := pos_good (S := S) hp0 (Gtop_le_top' S _ hA'G) hA'pos
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 1 := fun ω h => h.2
  have hCR : ∀ ω ∈ C, ω ∈ R := fun ω h => hA'R h.1
  -- constants and the agent's preference `u = ε v`
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hug : ∀ x, u.good x = ε * M.v.good x := fun x => rfl
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω = ε * rv M M.v ℓ ω := fun ℓ ω => by
    simp only [rv, StatePayoff.ind, hudef, StatePayoff.comp, Function.comp]; ring
  have hJu : ∀ ℓ : Ω → L.Lvl, J M u ℓ = ε * J M M.v ℓ := fun ℓ => by
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => hrvu ℓ ω)
  -- the learning process
  set F : Learning S := revealL S hfin hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hτ0F := hFG hτ0
  have hhF := hFG hh
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  -- the agent's continuation response
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hle : ∀ᵐ ω ∂M.P, ω ∈ R → ℓs ω ≤ ℓbar ω := hcor F u hu
  have hge0 : ∀ᵐ ω ∂M.P, ω ∈ R → τ0 ω ≤ ℓs ω :=
    cond_ge0 hℓbar hfin hφ hwp hninf hh hu hR hRle (hK0 u hu) (hnd u hu) hτ0 hτ0h hτ0b hCm
  -- the agent's objective is not `-∞`
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd u hu (le_bot_iff.1 hobjge)
  -- Step 1: on `C` the agent stops short of `ℓ̄` with positive probability
  have hstep1 : M.P (C ∩ {ω | ℓs ω < ℓbar ω}) ≠ 0 := by
    intro h0
    have hX0 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = ℓbar ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0, hle] with ω h1 h2 hc
      exact le_antisymm (h2 (hCR ω hc)) (not_lt.1 fun h3 => h1 ⟨hc, h3⟩)
    set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then min (τ0 ω) (ℓs ω) else ℓs ω with hP1def
    have hP1F : IsStopLevel F.F P1 := by
      refine isStopLevel_iff.2 fun l => ?_
      have e : {ω | P1 ω ≤ l} = {ω | ℓs ω ≤ l} ∪ (C ∩ {ω | τ0 ω ≤ l}) := by
        ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, hP1def]
        by_cases h' : ω ∈ C
        · rw [if_pos h', min_le_iff]; tauto
        · rw [if_neg h']; tauto
      rw [e]; exact (measurableSet_stop_le hℓsF l).union (reveal_C S (τ := τ0) C l)
    have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [hP1def]
      split_ifs with hc
      · exact le_min (hτ0h ω (hCR ω hc)) h1
      · exact h1
    have hP1C : ∀ᵐ ω ∂M.P, ω ∈ C → P1 ω = τ0 ω := by
      filter_upwards [hX0] with ω h1 hc
      simp only [hP1def, if_pos hc]
      rw [h1 hc]; exact min_eq_left (hA' ω (hCA ω hc)).1.le
    have hopt := hρs.1.2.2 P1 hP1F hP1h
    rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)] at hopt
    set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
    change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
      ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
    set p0 : Ω → ℝ := fun ω => (φ (τ0 ω) ω).toReal
    set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
    have hp0I : Integrable p0 M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ0, hτ0⟩)
    have hpbI : Integrable pb M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hτ⟩)
    have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
      funext ω; by_cases h' : ω ∈ Cᶜ
      · simp only [indicator_of_mem h', Φ, hP1def, if_neg (show ω ∉ C from h')]
      · simp only [indicator_of_notMem h']
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
      (eExp_negphi_ne_top_fin hfin hφ hninf ℓs Cᶜ)
    have hx1 : eExp M.P (C.indicator (Φ P1)) = ((∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hp0I.neg.indicator hCm) ?_
      filter_upwards [hP1C] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    have hx2 : eExp M.P (C.indicator (Φ ℓs)) = ((∫ ω, C.indicator (fun ω => -pb ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hpbI.neg.indicator hCm) ?_
      filter_upwards [hX0] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1, hx2, hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hJd := J_diff_C M huW (measurable_stop hP1F) hℓsm (C := C) (ℓ1' := τ0) (ℓ2' := ℓbar)
      (ae_of_all _ fun ω hc => by simp only [hP1def, if_neg hc]) hP1C hX0
    have hI1 : Integrable (C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω)) M.P :=
      ((integrable_rv M huW hτ0m).sub (integrable_rv M huW hτm)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -p0 ω)) M.P := hp0I.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun ω => -pb ω)) M.P := hpbI.neg.indicator hCm
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hlo : ∀ ω, d / 2 * C.indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω) ω + C.indicator (fun ω => -p0 ω) ω -
          C.indicator (fun ω => -pb ω) ω := by
      intro ω
      by_cases h' : ω ∈ C
      · have hθ := hCθ ω h'
        simp only [indicator_of_mem h', rv, StatePayoff.ind, hθ, one_mul, sub_self, zero_mul,
          add_zero, mul_one, hug]
        have k := mul_le_mul_of_nonneg_left (hC1 (ℓbar ω) (τ0 ω)) hεpos.le
        have k2 := (hA' ω (hCA ω h')).2.2.2
        simp only [p0, pb] at k2 ⊢
        nlinarith
      · simp only [indicator_of_notMem h']; norm_num
    have hint := integral_mono (hc1.const_mul (d / 2)) ((hI1.add hI2).sub hI3) hlo
    have e2 := integral_sub (hI1.add hI2) hI3
    have e3 := integral_add hI1 hI2
    simp only [Pi.sub_apply, Pi.add_apply] at hint e2 e3
    rw [e2, e3, integral_const_mul, integral_indicator_const _ hCm, ← hJd] at hint
    simp only [smul_eq_mul, mul_one] at hint
    have hPC : 0 < M.P.real C := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
    nlinarith
  -- Step 2: the sandbox agent
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  have hbge := sb_ge0 hℓbar huniq hfin hu hτ0 hτ0b hCm
  have hbne := sb_C_ne hτ hfin hu hτ0 hτ0b hCm hCθ fun ω hω => (hA' ω (hCA ω hω)).1
  set W : Set Ω := R ∩ {ω | h ω < ℓb ω} with hWdef
  have hWh : MeasurableSet[stopSigma F.F h] W := hRF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  -- the principal's comparison from conditional dominance
  have hP : ∫ ω in W, rv M M.v ℓb ω ∂M.P ≤ ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    have h1 := hW F u hu R hR
    have eW : R ∩ contEvent S (sandbox ℓbar) h F u = W := rfl
    rw [eW] at h1
    have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
      unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
    have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
      measurableSet_stopSigma_inter_le' hhF hℓsF hWh
    have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
      filter_upwards [hℓh] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    exact h1
  -- Step 3: the sandbox improvement on `W`
  set ℓs3 : Ω → L.Lvl := fun ω => min (max (ℓs ω) (h ω)) (ℓbar ω) with hℓs3def
  have hℓs3F : IsStopLevel F.F ℓs3 := isStopLevel_min (isStopLevel_max hℓsF hhF) hτF
  set Y : Set Ω := C ∩ {ω | τ0 ω ≤ ℓs3 ω} with hYdef
  have hYτ0 : MeasurableSet[stopSigma F.F τ0] Y :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (le_mem_stopSigma hfin hτ0F hℓs3F)
  have hY : MeasurableSet[stopSigma F.F ℓs3] Y := by
    have := measurableSet_stopSigma_inter_le' hτ0F hℓs3F hYτ0
    rwa [inter_eq_left.2 fun ω hω => hω.2] at this
  have hYm : MeasurableSet Y := stopSigma_le _ _ _ hY
  set ℓ3 : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓs3 ω with hℓ3def
  have hℓ3F : IsStopLevel F.F ℓ3 := isStopLevel_piece2 hℓs3F hτF hY fun ω _ => min_le_right _ _
  have hℓ3le : ∀ ω, ℓ3 ω ≤ ℓbar ω := fun ω => by
    simp only [hℓ3def]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓ3 ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hℓ3F hℓbF hWh hWb fun ω hω => by
    simp only [hℓ3def]
    split_ifs
    · exact hRle ω hω.1
    · exact le_min (le_max_right _ _) (hRle ω hω.1)
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hmdef]; split_ifs
    · exact hℓ3le ω
    · exact h1
  have hsbopt := hLb.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
    EReal.coe_le_coe_iff, hJu, hJu] at hsbopt
  have hJv : J M M.v m ≤ J M M.v ℓb := le_of_mul_le_mul_left hsbopt hεpos
  have hJm := J_diff_C M hvW (measurable_stop hmF) (measurable_stop hℓbF) (C := W) (ℓ1' := ℓ3)
    (ℓ2' := ℓb) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hI3 := integrable_rv M hvW (measurable_stop hℓ3F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  have hIs := integrable_rv M hvW hℓsm
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIb.integrableOn] at hJm
  -- the improvement is strictly positive
  have hD : 0 < ∫ ω, W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) := by
      filter_upwards [hℓh, hle] with ω h1 h2
      by_cases hω : ω ∈ W
      · simp only [Pi.zero_apply, indicator_of_mem hω, sub_nonneg]
        have hs3 : ℓs3 ω = ℓs ω := by
          simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hω.1)]
        by_cases hy : ω ∈ Y
        · have hθ := hCθ ω hy.1
          have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
          rw [rv_one M.v hθ, rv_one M.v hθ, e3]
          exact good_le M.hv (h2 hω.1)
        · have e3 : ℓ3 ω = ℓs ω := by simp only [hℓ3def, if_neg hy]; exact hs3
          show M.v.ind (M.θ ω) (ℓs ω) ≤ M.v.ind (M.θ ω) (ℓ3 ω)
          rw [e3]
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω)) M.P :=
      (hI3.sub hIs).indicator hWm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hstep1) (measure_mono_ae ?_)
    filter_upwards [hℓh, hle, hge0, hbge, hbne] with ω h1 h2 h3 h4 h5 hω
    obtain ⟨hc, hlt⟩ := hω
    have hR' := hCR ω hc
    have hb : h ω < ℓb ω :=
      lt_of_le_of_lt (hτ0h ω hR') (lt_of_le_of_ne h4 (fun e => h5 hc e.symm))
    have hw : ω ∈ W := ⟨hR', hb⟩
    have hs3 : ℓs3 ω = ℓs ω := by
      simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hR')]
    have hy : ω ∈ Y := ⟨hc, show τ0 ω ≤ ℓs3 ω by rw [hs3]; exact h3 hR'⟩
    show W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ≠ 0
    rw [indicator_of_mem hw]
    have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
    have hθ := hCθ ω hc
    rw [rv_one M.v hθ, rv_one M.v hθ, e3]
    exact (sub_pos.2 (good_lt M.hv hlt)).ne'
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIs.integrableOn] at hD
  linarith

/-- **Conditional option property (Lemma 5 at a continuation node), finite technology space.**
If `φ` weakly conditionally dominates the sandbox on the continuation event at a `G`-stopping
level `h`, and `ℓ̄` is below the top level with positive probability on `{h < ℓ̄}`, then a.s. on
`{h < ℓ̄}` the transfer at `ℓ̄` is at most the transfer at every level `l ∈ [h, ℓ̄]`. -/
theorem cond_option {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (RobustTechReg.theorem3_cond_hard_limit_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hK0 hlim F hu
  have hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0 := by
    convert hnt using 2
    rfl
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar hφ hwp hh hu1 (hK0 _ hu1) hRtop
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω ≤ a → a < ℓbar ω → φ (ℓbar ω) ω ≤ φ a ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω ≤ a} ∩ {ω | a < ℓbar ω} ∩
      ({ω | φ a ω ≠ ⊤ ∧ φ a ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥}) ∩
      {ω | ((((φ a ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ (ℓbar ω) ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iic)).inter (hτG measurableSet_Ioi)).inter
        (((hφa (measurableSet_singleton ⊤).compl).inter (hφa (measurableSet_singleton ⊥).compl)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl)))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφa.ereal_toReal.add measurable_const)) hφτ
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_option_core hℓbar huniq hp0 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2, min_eq_left hω.1.1.2.le]
      rw [hta]
      exact ⟨hω.1.1.2, (EReal.coe_toReal hω.1.2.1.1 hω.1.2.1.2).symm,
        (EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2).symm, by
          have h1 := hω.2
          simp only [mem_setOf_eq] at h1
          rw [← EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2] at h1
          exact EReal.coe_le_coe_iff.1 h1⟩
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb, hninf _ (isStopLevel_const S.G a)] with ω hω hf hb hab hR' hha ha
    by_contra hne
    have hgt : φ a ω < φ (ℓbar ω) ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    have hat : φ a ω ≠ ⊤ := ne_top_of_lt hgt
    set x := (φ a ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal hat hab).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    rw [hx, hy] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    apply hω
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, ⟨hat, hab⟩, ⟨hft, hb⟩⟩, ?_⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev] with ω hω hR' l hl1 hl2
  rcases eq_or_lt_of_le hl2 with e | e
  · rw [e]
  · exact hω l hR' hl1 e

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in
/-- **Conditional "no penalty for early stopping", core.** Under the hypotheses of
`cond_option_core`, the transfer at a `G`-stopping level `τ0 ∈ (h, ℓ̄]` cannot exceed the transfer at
`ℓ̄` by a margin `d > 0` on a `G`-event `A' ⊆ R` of positive probability: the adversary reveals bad
news at `τ0`; the sandbox agent stops there, while the `φ`-agent is paid to continue. -/
theorem cond_reverse_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω)
    (hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0) {d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', h ω < τ0 ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      (φ (τ0 ω) ω = ⊤ ∨ (φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
        (φ (ℓbar ω) ω).toReal + d ≤ (φ (τ0 ω) ω).toReal))) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hτ
  have hτ0m := measurable_stop hτ0
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hA'm : MeasurableSet A' := S.G.le topL _ hA'G
  -- the bad-state part of `A'`
  set C : Set Ω := A' ∩ {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := hA'm.inter (M.θ_meas (measurableSet_singleton 0))
  have hCpos : M.P C ≠ 0 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hA'G) hA'pos
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 0 := fun ω h => h.2
  have hCR : ∀ ω ∈ C, ω ∈ R := fun ω h => hA'R h.1
  -- constants and the agent's preference `u = ε v`
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hub : ∀ x, u.bad x = ε * M.v.bad x := fun x => rfl
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω = ε * rv M M.v ℓ ω := fun ℓ ω => by
    simp only [rv, StatePayoff.ind, hudef, StatePayoff.comp, Function.comp]; ring
  have hJu : ∀ ℓ : Ω → L.Lvl, J M u ℓ = ε * J M M.v ℓ := fun ℓ => by
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => hrvu ℓ ω)
  -- the learning process
  set F : Learning S := revealL S hfin hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hτ0F := hFG hτ0
  have hhF := hFG hh
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  -- the agent's continuation response
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hle : ∀ᵐ ω ∂M.P, ω ∈ R → ℓs ω ≤ ℓbar ω := hcor F u hu
  have hge0 : ∀ᵐ ω ∂M.P, ω ∈ R → τ0 ω ≤ ℓs ω :=
    cond_ge0 hℓbar hfin hφ hwp hninf hh hu hR hRle (hK0 u hu) (hnd u hu) hτ0 hτ0h hτ0b hCm
  -- the agent's objective is not `-∞`
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd u hu (le_bot_iff.1 hobjge)
  -- Step 1: on `C` the agent continues beyond `τ0` with positive probability
  have hstep1 : M.P (C ∩ {ω | τ0 ω < ℓs ω}) ≠ 0 := by
    intro h0
    have hX0 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = τ0 ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0, hge0] with ω h1 h2 hc
      exact le_antisymm (not_lt.1 fun h3 => h1 ⟨hc, h3⟩) (h2 (hCR ω hc))
    by_cases hT : M.P (C ∩ {ω | φ (τ0 ω) ω = ⊤}) = 0
    swap
    · apply hΨℓ
      have hBm : MeasurableSet (C ∩ {ω | φ (τ0 ω) ω = ⊤}) :=
        hCm.inter (phi_stop_measurable hφ.2.1 F hτ0F (measurableSet_singleton ⊤))
      refine eExp_eq_bot_of_ae M.P hBm hT ?_
      filter_upwards [hX0] with ω h1 hω
      show -φ (ℓs ω) ω = ⊥
      rw [h1 hω.1, show φ (τ0 ω) ω = ⊤ from hω.2]
      rfl
    have hreal : ∀ᵐ ω ∂M.P, ω ∈ C → φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
        (φ (ℓbar ω) ω).toReal + d ≤ (φ (τ0 ω) ω).toReal := by
      rw [measure_eq_zero_iff_ae_notMem] at hT
      filter_upwards [hT] with ω h1 hc
      rcases (hA' ω (hCA ω hc)).2.2 with h2 | h2
      · exact absurd ⟨hc, h2⟩ h1
      · exact h2
    set Y : Set Ω := (C ∩ {ω | τ0 ω ≤ ℓs ω}) ∩ {ω | ℓs ω ≤ ℓbar ω} with hYdef
    have hYτ0 : MeasurableSet[stopSigma F.F τ0] (C ∩ {ω | τ0 ω ≤ ℓs ω}) :=
      (C_mem_stopSigma S hfin hτ0 hCm).inter (le_mem_stopSigma hfin hτ0F hℓsF)
    have hY1 : MeasurableSet[stopSigma F.F ℓs] (C ∩ {ω | τ0 ω ≤ ℓs ω}) := by
      have := measurableSet_stopSigma_inter_le' hτ0F hℓsF hYτ0
      have e : C ∩ {ω | τ0 ω ≤ ℓs ω} ∩ {ω | τ0 ω ≤ ℓs ω} = C ∩ {ω | τ0 ω ≤ ℓs ω} := by
        rw [inter_assoc, inter_self]
      rwa [e] at this
    have hY : MeasurableSet[stopSigma F.F ℓs] Y := hY1.inter (le_mem_stopSigma hfin hℓsF hτF)
    set P1 : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓs ω with hP1def
    have hP1F : IsStopLevel F.F P1 := isStopLevel_piece2 hℓsF hτF hY fun ω hω => hω.2
    have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [hP1def]
      split_ifs with hy
      · exact h1.trans hy.2
      · exact h1
    have hP1C : ∀ᵐ ω ∂M.P, ω ∈ C → P1 ω = ℓbar ω := by
      filter_upwards [hX0] with ω h1 hc
      have hy : ω ∈ Y := ⟨⟨hc, show τ0 ω ≤ ℓs ω by rw [h1 hc]⟩,
        show ℓs ω ≤ ℓbar ω by rw [h1 hc]; exact hτ0b ω⟩
      simp only [hP1def, if_pos hy]
    have hopt := hρs.1.2.2 P1 hP1F hP1h
    rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)] at hopt
    set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
    change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
      ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
    set p0 : Ω → ℝ := fun ω => (φ (τ0 ω) ω).toReal
    set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
    have hp0I : Integrable p0 M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ0, hτ0⟩)
    have hpbI : Integrable pb M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hτ⟩)
    have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
      funext ω; by_cases h' : ω ∈ Cᶜ
      · have hy : ω ∉ Y := fun hy => h' hy.1.1
        simp only [indicator_of_mem h', Φ, hP1def, if_neg hy]
      · simp only [indicator_of_notMem h']
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
      (eExp_negphi_ne_top_fin hfin hφ hninf ℓs Cᶜ)
    have hx1 : eExp M.P (C.indicator (Φ P1)) = ((∫ ω, C.indicator (fun ω => -pb ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hpbI.neg.indicator hCm) ?_
      filter_upwards [hP1C] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    have hx2 : eExp M.P (C.indicator (Φ ℓs)) = ((∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hp0I.neg.indicator hCm) ?_
      filter_upwards [hX0, hreal] with ω hω hr
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hr h').1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1, hx2, hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hJd := J_diff_C M huW (measurable_stop hP1F) hℓsm (C := C) (ℓ1' := ℓbar) (ℓ2' := τ0)
      (ae_of_all _ fun ω hc => by
        have hy : ω ∉ Y := fun hy => hc hy.1.1
        simp only [hP1def, if_neg hy]) hP1C hX0
    have hI1 : Integrable (C.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω)) M.P :=
      ((integrable_rv M huW hτm).sub (integrable_rv M huW hτ0m)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -pb ω)) M.P := hpbI.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun ω => -p0 ω)) M.P := hp0I.neg.indicator hCm
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hlo : ∀ᵐ ω ∂M.P, d / 2 * C.indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u ℓbar ω - rv M u τ0 ω) ω + C.indicator (fun ω => -pb ω) ω -
          C.indicator (fun ω => -p0 ω) ω := by
      filter_upwards [hreal] with ω hre
      by_cases h' : ω ∈ C
      · have hθ := hCθ ω h'
        have hr : ∀ (w : StatePayoff) (ℓ : Ω → L.Lvl), rv M w ℓ ω = w.bad (ℓ ω) :=
          fun w ℓ => rv_zero w hθ
        simp only [indicator_of_mem h', hr, hub, mul_one]
        have k := mul_le_mul_of_nonneg_left (hC1 (τ0 ω) (ℓbar ω)) hεpos.le
        have k2 := (hre h').2
        simp only [p0, pb] at k2 ⊢
        nlinarith
      · simp only [indicator_of_notMem h']; norm_num
    have hint := integral_mono_ae (hc1.const_mul (d / 2)) ((hI1.add hI2).sub hI3) hlo
    have e2 := integral_sub (hI1.add hI2) hI3
    have e3 := integral_add hI1 hI2
    simp only [Pi.sub_apply, Pi.add_apply] at hint e2 e3
    rw [e2, e3, integral_const_mul, integral_indicator_const _ hCm, ← hJd] at hint
    simp only [smul_eq_mul, mul_one] at hint
    have hPC : 0 < M.P.real C := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
    nlinarith
  -- Step 2: the sandbox agent
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  have hbge := sb_ge0 hℓbar huniq hfin hu hτ0 hτ0b hCm
  set W : Set Ω := R ∩ {ω | h ω < ℓb ω} with hWdef
  have hWh : MeasurableSet[stopSigma F.F h] W := hRF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  -- the principal's comparison from conditional dominance
  have hP : ∫ ω in W, rv M M.v ℓb ω ∂M.P ≤ ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    have h1 := hW F u hu R hR
    have eW : R ∩ contEvent S (sandbox ℓbar) h F u = W := rfl
    rw [eW] at h1
    have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
      unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
    have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
      measurableSet_stopSigma_inter_le' hhF hℓsF hWh
    have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
      filter_upwards [hℓh] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    exact h1
  -- Step 3: the sandbox improvement on `W`: stop at `τ0` on the bad news
  set ℓs3 : Ω → L.Lvl := fun ω => min (max (ℓs ω) (h ω)) (ℓbar ω) with hℓs3def
  have hℓs3F : IsStopLevel F.F ℓs3 := isStopLevel_min (isStopLevel_max hℓsF hhF) hτF
  set ℓ3 : Ω → L.Lvl := fun ω => if ω ∈ C then min (τ0 ω) (ℓs3 ω) else ℓs3 ω with hℓ3def
  have hℓ3F : IsStopLevel F.F ℓ3 := by
    refine isStopLevel_iff.2 fun l => ?_
    have e : {ω | ℓ3 ω ≤ l} = {ω | ℓs3 ω ≤ l} ∪ (C ∩ {ω | τ0 ω ≤ l}) := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, hℓ3def]
      by_cases h' : ω ∈ C
      · rw [if_pos h', min_le_iff]; tauto
      · rw [if_neg h']; tauto
    rw [e]; exact (measurableSet_stop_le hℓs3F l).union (reveal_C S (τ := τ0) C l)
  have hℓ3le : ∀ ω, ℓ3 ω ≤ ℓbar ω := fun ω => by
    simp only [hℓ3def]; split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓ3 ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hℓ3F hℓbF hWh hWb fun ω hω => by
    have h2 : h ω ≤ ℓs3 ω := le_min (le_max_right _ _) (hRle ω hω.1)
    simp only [hℓ3def]
    split_ifs with hc
    · exact le_min (hτ0h ω hω.1) h2
    · exact h2
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hmdef]; split_ifs
    · exact hℓ3le ω
    · exact h1
  have hsbopt := hLb.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
    EReal.coe_le_coe_iff, hJu, hJu] at hsbopt
  have hJv : J M M.v m ≤ J M M.v ℓb := le_of_mul_le_mul_left hsbopt hεpos
  have hJm := J_diff_C M hvW (measurable_stop hmF) (measurable_stop hℓbF) (C := W) (ℓ1' := ℓ3)
    (ℓ2' := ℓb) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hI3 := integrable_rv M hvW (measurable_stop hℓ3F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  have hIs := integrable_rv M hvW hℓsm
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIb.integrableOn] at hJm
  -- the improvement is strictly positive
  have hD : 0 < ∫ ω, W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) := by
      filter_upwards [hℓh, hle, hge0] with ω h1 h2 h3
      by_cases hω : ω ∈ W
      · simp only [Pi.zero_apply, indicator_of_mem hω, sub_nonneg]
        have hs3 : ℓs3 ω = ℓs ω := by
          simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hω.1)]
        by_cases hc : ω ∈ C
        · have hθ := hCθ ω hc
          have e3 : ℓ3 ω = τ0 ω := by
            simp only [hℓ3def, if_pos hc]; rw [hs3]; exact min_eq_left (h3 hω.1)
          rw [rv_zero M.v hθ, rv_zero M.v hθ, e3]
          exact bad_le M.hv (h3 hω.1)
        · have e3 : ℓ3 ω = ℓs ω := by simp only [hℓ3def, if_neg hc]; exact hs3
          show M.v.ind (M.θ ω) (ℓs ω) ≤ M.v.ind (M.θ ω) (ℓ3 ω)
          rw [e3]
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω)) M.P :=
      (hI3.sub hIs).indicator hWm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hstep1) (measure_mono_ae ?_)
    filter_upwards [hℓh, hle, hge0, hbge] with ω h1 h2 h3 h4 hω
    obtain ⟨hc, hlt⟩ := hω
    have hR' := hCR ω hc
    have hb : h ω < ℓb ω := lt_of_lt_of_le (hA' ω (hCA ω hc)).1 h4
    have hw : ω ∈ W := ⟨hR', hb⟩
    have hs3 : ℓs3 ω = ℓs ω := by
      simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hR')]
    have e3 : ℓ3 ω = τ0 ω := by
      simp only [hℓ3def, if_pos hc]; rw [hs3]; exact min_eq_left (h3 hR')
    show W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ≠ 0
    rw [indicator_of_mem hw]
    have hθ := hCθ ω hc
    rw [rv_zero M.v hθ, rv_zero M.v hθ, e3]
    exact (sub_pos.2 (bad_lt M.hv hlt)).ne'
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIs.integrableOn] at hD
  linarith

/-- **Conditional flatness, finite technology space.** If `φ` weakly conditionally dominates the
sandbox on the continuation event at `h` (and `ℓ̄` is below the top level with positive probability
on `{h < ℓ̄}`), then a.s. on `{h < ℓ̄}` the transfer is constant on `(h, ℓ̄]` and the transfer at `h`
is at least the transfer at `ℓ̄`. -/
theorem cond_flat {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω ∧
      ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (RobustTechReg.theorem3_cond_hard_limit_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hK0 hlim F hu
  have hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0 := by
    convert hnt using 2
    rfl
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar hφ hwp hh hu1 (hK0 _ hu1) hRtop
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hopt := cond_option hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hnt hW
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω < a → a ≤ ℓbar ω → φ a ω ≤ φ (ℓbar ω) ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω < a} ∩ {ω | a ≤ ℓbar ω} ∩
      {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
      {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iio)).inter (hτG measurableSet_Ici)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφτ.ereal_toReal.add measurable_const)) hφa
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_reverse_core hℓbar huniq hp0 hp1 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2.le, min_eq_left hω.1.1.2]
      rw [hta]
      have h1 : ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω := hω.2
      refine ⟨hω.1.1.1.2, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
      by_cases htop : φ a ω = ⊤
      · exact Or.inl htop
      · have hbot : φ a ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
        right
        refine ⟨(EReal.coe_toReal htop hbot).symm, ?_⟩
        rw [← EReal.coe_toReal htop hbot] at h1
        have := EReal.coe_le_coe_iff.1 h1
        linarith
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb] with ω hω hf hb hR' hha ha
    by_contra hne
    have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    set y := (φ (ℓbar ω) ω).toReal
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    apply hω
    by_cases htop : φ a ω = ⊤
    · refine mem_iUnion.2 ⟨0, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
      show _ ≤ φ a ω
      rw [htop]; exact le_top
    have hab : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
    set x := (φ a ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal htop hab).symm
    rw [hx, hy] at hgt
    have hxy : y < x := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - y))
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
    show ((y + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
    rw [hx]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < x - y := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ x - y := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev, hopt] with ω hω ho hR'
  refine ⟨ho hR' (h ω) le_rfl hR'.le, fun l hl1 hl2 => le_antisymm (hω l hR' hl1 hl2) ?_⟩
  exact ho hR' l hl1.le hl2

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma rv_max_min' (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  simp only [rv]
  rcases le_total (a ω) (b ω) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

open Classical in
/-- **The continuation response coincides with the sandbox response on the continuation event.**
If `φ` weakly conditionally dominates the sandbox on the continuation event at `h` (finite `L`,
no infinite subsidy, `ℓ̄` below the top level with positive probability on `{h < ℓ̄}`), then for every
learning process and preference the agent's continuation response to `φ` equals the sandbox response
a.s. on `{h < ℓ*(sandbox)}`. -/
theorem cond_cont_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < lstar S F u (sandbox ℓbar) ω →
      contLStar S F u φ h ω = lstar S F u (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hτm := measurable_stop hτ
  have huW : ContW L u := contW_of_prefs L M.hv hu
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S G0 u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0 := by
    convert hnt using 2
    rfl
  have hnd : agentObj S G0 u φ (contLStar S G0 u φ h) ≠ ⊥ :=
    contObj_ne_bot hwp hh hu (hK0 u hu) hRtop
  have hflat := cond_flat hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hnt hW
  have hcor := (RobustTechReg.theorem3_cond_corollary2_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW F u hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hhF := hFG hh
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  -- the agent's continuation response to `φ`
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd (le_bot_iff.1 hobjge)
  have hΨt : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊤ := by
    have := eExp_negphi_ne_top_fin hfin hφ hninf ℓs univ
    rwa [indicator_univ] at this
  obtain ⟨yΨ, hyΨ⟩ := eExp_real_of_ne M.P hΨℓ hΨt
  -- the sandbox response
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hℓbm := measurable_stop hℓbF
  have hble := sb_le hτ F hu
  set E : Set Ω := {ω | h ω < ℓb ω} with hEdef
  have hEh : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hℓbF
  have hEb : MeasurableSet[stopSigma F.F ℓb] E := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hEh
    have e : E ∩ {ω | h ω ≤ ℓb ω} = E := inter_eq_left.2 fun ω (hω : ω ∈ E) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω).le
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hEh
  -- facts on `E`
  have hEfacts : ∀ᵐ ω ∂M.P, ω ∈ E → h ω < ℓbar ω ∧ ℓb ω ≤ ℓbar ω ∧ h ω ≤ ℓs ω ∧ ℓs ω ≤ ℓbar ω ∧
      φ (ℓbar ω) ω ≤ φ (h ω) ω ∧ ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
    filter_upwards [hble, hℓh, hcor, hflat] with ω h1 h2 h3 h4 hE
    have hR : h ω < ℓbar ω := lt_of_lt_of_le hE h1
    exact ⟨hR, h1, h2, h3 hR, (h4 hR).1, (h4 hR).2⟩
  -- the sandbox objective is `J` below `ℓ̄`
  have hsb : ∀ m : Ω → L.Lvl, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      J M u m ≤ J M u ℓb := by
    intro m hmF hmle
    have := hLb.1.2 m hmF
    rwa [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at this
  have hIs := integrable_rv M huW hℓsm
  have hIb := integrable_rv M huW hℓbm
  have hImax := integrable_rv M huW (measurable_stop (isStopLevel_max hℓsF hℓbF))
  have hImin := integrable_rv M huW (measurable_stop (isStopLevel_min hℓsF hℓbF))
  have hid := rv_max_min' (M := M) u ℓs ℓb
  -- Claim A: `ℓb ≤ ℓs` on `E`
  have hA : ∀ᵐ ω ∂M.P, ω ∈ E → ℓb ω ≤ ℓs ω := by
    set ν0 : Ω → L.Lvl := fun ω => if ω ∈ E then ℓb ω else h ω with hν0def
    have hν0F : IsStopLevel F.F ν0 :=
      isStopLevel_ite_mixed hhF hℓbF hhF hEh hEh fun ω hω => (show h ω < ℓb ω from hω).le
    set σ : Ω → L.Lvl := fun ω => max (ℓs ω) (ν0 ω) with hσdef
    have hσF : IsStopLevel F.F σ := isStopLevel_max hℓsF hν0F
    have hσh : ∀ᵐ ω ∂M.P, h ω ≤ σ ω := by
      filter_upwards [hℓh] with ω h1; exact h1.trans (le_max_left _ _)
    -- the sandbox comparison
    set κ : Ω → L.Lvl := fun ω => if ω ∈ E then max (h ω) (min (ℓs ω) (ℓb ω)) else ℓb ω with hκdef
    have hκF : IsStopLevel F.F κ := isStopLevel_ite_mixed hhF
      (isStopLevel_max hhF (isStopLevel_min hℓsF hℓbF)) hℓbF hEh hEb fun ω _ => le_max_left _ _
    have hκle : ∀ᵐ ω ∂M.P, κ ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hκdef]
      split_ifs with hE
      · exact max_le ((show h ω < ℓb ω from hE).le.trans h1) ((min_le_right _ _).trans h1)
      · exact h1
    have hJκ := hsb κ hκF hκle
    have hdκ := J_diff_C M huW (measurable_stop hκF) hℓbm (C := E)
      (ℓ1' := fun ω => min (ℓs ω) (ℓb ω)) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hω => by simp only [hκdef, if_neg hω])
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hκdef, if_pos hE]
          exact max_eq_right (le_min h1 (show h ω < ℓb ω from hE).le))
      (ae_of_all _ fun _ _ => rfl)
    have hdσ := J_diff_C M huW (measurable_stop hσF) hℓsm (C := E)
      (ℓ1' := fun ω => max (ℓs ω) (ℓb ω)) (ℓ2' := ℓs)
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1)
      (ae_of_all _ fun ω hE => by simp only [hσdef, hν0def, if_pos hE])
      (ae_of_all _ fun _ _ => rfl)
    have heq : (fun ω => E.indicator (fun ω => rv M u (fun ω => max (ℓs ω) (ℓb ω)) ω - rv M u ℓs ω) ω) =
        fun ω => -E.indicator (fun ω => rv M u (fun ω => min (ℓs ω) (ℓb ω)) ω - rv M u ℓb ω) ω := by
      funext ω
      by_cases hE : ω ∈ E
      · simp only [indicator_of_mem hE]; have := hid ω; linarith
      · simp only [indicator_of_notMem hE, neg_zero]
    rw [heq, integral_neg, ← hdκ] at hdσ
    have hJσ : J M u ℓs ≤ J M u σ := by linarith
    -- transfers
    have hφσ : ∀ᵐ ω ∂M.P, -φ (ℓs ω) ω ≤ -φ (σ ω) ω := by
      filter_upwards [hEfacts, hℓh] with ω hf h1
      rw [EReal.neg_le_neg_iff]
      by_cases hE : ω ∈ E
      · obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
        have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
        rw [hσω]
        rcases le_total (ℓb ω) (ℓs ω) with hc | hc
        · rw [max_eq_left hc]
        · rw [max_eq_right hc, hfl _ hE hb]
          rcases eq_or_lt_of_le hs with e | e
          · rw [← e]; exact hh'
          · rw [hfl _ e hsb']
      · have hσω : σ ω = ℓs ω := by simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1
        rw [hσω]
    have hge : agentObj S F u φ ℓs ≤ agentObj S F u φ σ := by
      rw [agentObj_eq F huW hσF (hmeasF _ hσF), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)]
      exact add_le_add (EReal.coe_le_coe_iff.2 hJσ) (eExp_mono_ae M.P hφσ)
    have hopt : IsContOpt S F u φ h σ :=
      ⟨hσF, hσh, fun m hm hmh => (hρs.1.2.2 m hm hmh).trans hge⟩
    filter_upwards [hρs.2 σ hopt] with ω h1 hE
    have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
    rw [hσω] at h1
    exact (le_max_right _ _).trans h1
  -- Claim B: `ℓs ≤ ℓb` on `E`
  have hB : ∀ᵐ ω ∂M.P, ω ∈ E → ℓs ω ≤ ℓb ω := by
    set ν : Ω → L.Lvl := fun ω => if ω ∈ Eᶜ then topL else ℓb ω with hνdef
    have hνF : IsStopLevel F.F ν :=
      isStopLevel_piece2 hℓbF (isStopLevel_const F.F topL) hEb.compl fun ω _ => le_top' (ℓb ω)
    set μ : Ω → L.Lvl := fun ω => min (ℓs ω) (ν ω) with hμdef
    have hμF : IsStopLevel F.F μ := isStopLevel_min hℓsF hνF
    have hμoff : ∀ ω, ω ∉ E → μ ω = ℓs ω := fun ω hE => by
      simp only [hμdef, hνdef, if_pos (show ω ∈ Eᶜ from hE)]; exact min_eq_left (le_top' _)
    have hμon : ∀ ω, ω ∈ E → μ ω = min (ℓs ω) (ℓb ω) := fun ω hE => by
      simp only [hμdef, hνdef, if_neg (show ω ∉ Eᶜ from fun h' => h' hE)]
    have hμh : ∀ᵐ ω ∂M.P, h ω ≤ μ ω := by
      filter_upwards [hℓh] with ω h1
      by_cases hE : ω ∈ E
      · rw [hμon ω hE]; exact le_min h1 (show h ω < ℓb ω from hE).le
      · rw [hμoff ω hE]; exact h1
    have hφμ : ∀ᵐ ω ∂M.P, -φ (μ ω) ω = -φ (ℓs ω) ω := by
      filter_upwards [hEfacts] with ω hf
      by_cases hE : ω ∈ E
      · obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
        rw [hμon ω hE]
        rcases le_total (ℓs ω) (ℓb ω) with hc | hc
        · rw [min_eq_left hc]
        · rw [min_eq_right hc, hfl _ hE hb]
          rcases eq_or_lt_of_le hc with e | e
          · rw [← e, hfl _ hE hb]
          · rw [hfl _ (lt_of_lt_of_le (show h ω < ℓb ω from hE) e.le) hsb']
      · rw [hμoff ω hE]
    have hle := hρs.1.2.2 μ hμF hμh
    rw [agentObj_eq F huW hμF (hmeasF _ hμF), agentObj_eq F huW hℓsF (hmeasF _ hℓsF),
      eExp_congr_ae M.P hφμ, hyΨ, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hJμ : J M u μ ≤ J M u ℓs := by linarith
    have hdμ := J_diff_C M huW (measurable_stop hμF) hℓsm (C := E)
      (ℓ1' := fun ω => min (ℓs ω) (ℓb ω)) (ℓ2' := ℓs)
      (ae_of_all _ fun ω hE => hμoff ω hE) (ae_of_all _ fun ω hE => hμon ω hE)
      (ae_of_all _ fun _ _ => rfl)
    -- the sandbox deviation
    set τ : Ω → L.Lvl := fun ω => if ω ∈ E then max (h ω) (min (ℓs ω) (ℓbar ω)) else ℓb ω with hτdef
    have hτF' : IsStopLevel F.F τ := isStopLevel_ite_mixed hhF
      (isStopLevel_max hhF (isStopLevel_min hℓsF hτF)) hℓbF hEh hEb fun ω _ => le_max_left _ _
    set σ' : Ω → L.Lvl := fun ω => max (ℓb ω) (τ ω) with hσ'def
    have hσ'F : IsStopLevel F.F σ' := isStopLevel_max hℓbF hτF'
    have hσ'le : ∀ᵐ ω ∂M.P, σ' ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      refine max_le h1 ?_
      simp only [hτdef]
      split_ifs with hE
      · exact max_le ((show h ω < ℓb ω from hE).le.trans h1) (min_le_right _ _)
      · exact h1
    have hJσ' := hsb σ' hσ'F hσ'le
    have hdσ' := J_diff_C M huW (measurable_stop hσ'F) hℓbm (C := E)
      (ℓ1' := fun ω => max (ℓs ω) (ℓb ω)) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hE => by simp only [hσ'def, hτdef, if_neg hE, max_self])
      (by filter_upwards [hEfacts] with ω hf hE
          obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
          simp only [hσ'def, hτdef, if_pos hE]
          rw [min_eq_left hsb', max_eq_right hs, max_comm])
      (ae_of_all _ fun _ _ => rfl)
    have heq : (fun ω => E.indicator (fun ω => rv M u (fun ω => max (ℓs ω) (ℓb ω)) ω - rv M u ℓb ω) ω) =
        fun ω => -E.indicator (fun ω => rv M u (fun ω => min (ℓs ω) (ℓb ω)) ω - rv M u ℓs ω) ω := by
      funext ω
      by_cases hE : ω ∈ E
      · simp only [indicator_of_mem hE]; have := hid ω; linarith
      · simp only [indicator_of_notMem hE, neg_zero]
    rw [heq, integral_neg, ← hdμ] at hdσ'
    have hge : agentObj S F u (sandbox ℓbar) ℓb ≤ agentObj S F u (sandbox ℓbar) σ' := by
      rw [agentObj_sandbox F huW hτm hσ'F, if_pos hσ'le, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
        EReal.coe_le_coe_iff]
      linarith
    have hopt : IsOpt S F u (sandbox ℓbar) σ' := ⟨hσ'F, fun m hm => (hLb.1.2 m hm).trans hge⟩
    filter_upwards [hLb.2 σ' hopt, hEfacts] with ω h1 hf hE
    obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
    have : τ ω = ℓs ω := by
      simp only [hτdef, if_pos hE]; rw [min_eq_left hsb', max_eq_right hs]
    have h2 : σ' ω = max (ℓb ω) (ℓs ω) := by simp only [hσ'def]; rw [this]
    rw [h2] at h1
    exact (le_max_right _ _).trans h1
  filter_upwards [hA, hB] with ω h1 h2 hE
  exact le_antisymm (h2 hE) (h1 hE)

/-- **The sandbox is time-consistent upon continuing**, against deviations without infinite
subsidies, finite technology space, `0 < p < 1`, and `ℓ̄` below the top level with positive
probability on `{h < ℓ̄}`. -/
theorem cond_cont_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have heq := cond_cont_eq hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hnt hW F hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  set W : Set Ω := A ∩ contEvent S (sandbox ℓbar) h F u with hWdef
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hWh : MeasurableSet[stopSigma F.F h] W := hAF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
  have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓsF hWh
  have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
    filter_upwards [hℓh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
      setIntegral_congr_set hB2ae]
  change ∫ ω in W, princRV M F.F ℓb ω ∂M.P < ∫ ω in W, princRV M F.F ℓs ω ∂M.P at hlt
  rw [L1, L2] at hlt
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  have : ∫ ω in W, rv M M.v ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hWm ?_
    filter_upwards [heq] with ω h1 hω
    simp only [rv]; rw [h1 hω.2]
  linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-! ### Learning everything in `Sg` at the `G`-stopping level `h` -/

lemma lt_stop_G {S : Setting M L} {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (l : L.Lvl) :
    MeasurableSet[S.G l] {ω | l < h ω} := by
  have e : {ω | l < h ω} = {ω | h ω ≤ l}ᶜ := by ext ω; simp [not_le]
  rw [e]; exact (measurableSet_stop_le hh l).compl

/-- The σ-algebra `G_L ∨ σ(C)`. -/
noncomputable abbrev SgC (S : Setting M L) (h : Ω → L.Lvl) (C : Set Ω) : MeasurableSpace Ω :=
  revealSigma S h C ⟨L.top, top_mem L⟩

lemma SgC_le (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {C : Set Ω}
    (hC : MeasurableSet C) : SgC S h C ≤ m0 := (revealF S hh hC).le _

lemma G_le_SgC (S : Setting M L) (h : Ω → L.Lvl) (C : Set Ω) (l : L.Lvl) : S.G l ≤ SgC S h C :=
  (S.G.mono (le_top' l)).trans (G_le_reveal S h C _)

lemma C_SgC (S : Setting M L) (h : Ω → L.Lvl) (C : Set Ω) : MeasurableSet[SgC S h C] C := by
  have := reveal_C S (τ := h) C ⟨L.top, top_mem L⟩
  rwa [show {ω | h ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' (h ω),
    inter_univ] at this

set_option warn.classDefReducibility false in
/-- The σ-algebra at level `l` of the learning process that agrees with `G` before `h` and knows
`G_L ∨ σ(C)` from `h` on. -/
def fullSigma (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) (C : Set Ω)
    (l : L.Lvl) : MeasurableSpace Ω where
  MeasurableSet' X := MeasurableSet[SgC S h C] X ∧ MeasurableSet[S.G l] (X ∩ {ω | l < h ω})
  measurableSet_empty := ⟨@MeasurableSet.empty _ (SgC S h C), by
    rw [empty_inter]; exact @MeasurableSet.empty _ (S.G l)⟩
  measurableSet_compl X hX := by
    refine ⟨@MeasurableSet.compl _ _ (SgC S h C) hX.1, ?_⟩
    have e : Xᶜ ∩ {ω | l < h ω} = {ω | l < h ω} \ (X ∩ {ω | l < h ω}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_diff, mem_setOf_eq]; tauto
    rw [e]; exact (lt_stop_G hh l).diff hX.2
  measurableSet_iUnion f hf := ⟨@MeasurableSet.iUnion _ _ (SgC S h C) _ _ fun i => (hf i).1, by
    rw [iUnion_inter]; exact MeasurableSet.iUnion fun i => (hf i).2⟩

/-- The filtration of `fullSigma`. -/
def fullF (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {C : Set Ω}
    (hC : MeasurableSet C) : Filtration L.Lvl m0 where
  seq := fullSigma S hh C
  mono' l l' hll' X hX := by
    refine ⟨hX.1, ?_⟩
    have e : X ∩ {ω | l' < h ω} = (X ∩ {ω | l < h ω}) ∩ {ω | l' < h ω} := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨a, b⟩ => ⟨⟨a, lt_of_le_of_lt hll' b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
    rw [e]; exact (S.G.mono hll' _ hX.2).inter (lt_stop_G hh l')
  le' l X hX := SgC_le S hh hC _ hX.1

/-- The learning process that agrees with `G` before `h` and knows `G_L ∨ σ(C)` from `h` on. -/
def fullRevL (S : Setting M L) (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {C : Set Ω} (hC : MeasurableSet C) : Learning S where
  F := fullF S hh hC
  rc := rc_of_finite hfin _
  finer l X hX := ⟨G_le_SgC S h C l _ hX, hX.inter (lt_stop_G hh l)⟩

section full
variable {S : Setting M L} {hfin : L.carrier.Finite} {h : Ω → L.Lvl} {hh : IsStopLevel S.G h}
  {C : Set Ω} {hC : MeasurableSet C}

lemma fullRevL_le (l : L.Lvl) : (fullRevL S hfin hh hC).F l ≤ SgC S h C := fun _ hX => hX.1

lemma fullRevL_meas {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel (fullRevL S hfin hh hC).F ℓ) :
    Measurable[SgC S h C] ℓ := by
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  by_cases hr : r ≤ L.top
  · exact fullRevL_le _ _ (measurableSet_stop_real_le hℓ r ⟨L.top, top_mem L⟩ hr)
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = Set.univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact (le_top' _).trans (le_of_not_ge hr)
    rw [this]; exact @MeasurableSet.univ _ (SgC S h C)

lemma fullRevL_mem_stopSigma {X : Set Ω} (hX : MeasurableSet[SgC S h C] X) {σ : Ω → L.Lvl}
    (hσ : IsStopLevel (fullRevL S hfin hh hC).F σ) (hle : ∀ ω ∈ X, h ω ≤ σ ω) :
    MeasurableSet[stopSigma (fullRevL S hfin hh hC).F σ] X := by
  have hσm := fullRevL_meas hσ
  have key : ∀ i : L.Lvl, MeasurableSet[(fullRevL S hfin hh hC).F i] (X ∩ {ω | σ ω ≤ i}) := by
    intro i
    refine ⟨@MeasurableSet.inter _ (SgC S h C) _ _ hX (hσm measurableSet_Iic), ?_⟩
    have e : X ∩ {ω | σ ω ≤ i} ∩ {ω | i < h ω} = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩; exact absurd ((hle ω h1).trans h2) (not_le.2 h3)
    rw [e]; exact @MeasurableSet.empty _ (S.G i)
  refine measurableSet_stopSigma_of ?_ key
  have := key ⟨L.top, top_mem L⟩
  rw [show {ω | σ ω ≤ ⟨L.top, top_mem L⟩} = univ from eq_univ_of_forall fun ω => le_top' (σ ω),
    inter_univ] at this
  exact le_iSup_F _ _ this

lemma fullRevL_min_G {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel (fullRevL S hfin hh hC).F ℓ) :
    IsStopLevel S.G (fun ω => min (ℓ ω) (h ω)) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | min (ℓ ω) (h ω) ≤ i} = ({ω | ℓ ω ≤ i} ∩ {ω | i < h ω}) ∪ {ω | h ω ≤ i} := by
    ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, min_le_iff]
    constructor
    · rintro (h1 | h1)
      · by_cases h2 : i < h ω
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (not_lt.1 h2)
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl h1.1
      · exact Or.inr h1
  rw [e]
  exact (measurableSet_stop_le hℓ i).2.union (measurableSet_stop_le hh i)

end full

/-! ### The threshold-kinked preference -/

/-- `g(y) = y + β (y - y0)⁺`. -/
noncomputable def kink2 (y0 β : ℝ) : ℝ → ℝ := fun y => y + β * max (y - y0) 0

lemma kink2_mem {v : StatePayoff} {y0 β : ℝ} (hβ : 0 ≤ β) : v.comp (kink2 y0 β) ∈ AgentPrefs v := by
  refine ⟨kink2 y0 β, ?_, ?_, rfl⟩
  · intro y z hyz
    simp only [kink2]
    have : β * max (y - y0) 0 ≤ β * max (z - y0) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hβ
    linarith
  · have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => max (y - y0) 0) := by
      have ha : ConvexOn ℝ Set.univ (fun y : ℝ => y - y0) :=
        (convexOn_id (𝕜 := ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))).sub (concaveOn_const _ convex_univ)
      exact ha.sup (convexOn_const _ convex_univ)
    have h3 : ConvexOn ℝ Set.univ (fun x : ℝ => β * max (x - y0) 0) := by
      have := h2.smul hβ
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := this.2 (mem_univ x) (mem_univ y) ha hb hab
      simpa [smul_eq_mul] using this
    have e : kink2 y0 β = fun y => (fun y : ℝ => y) y + (fun x : ℝ => β * max (x - y0) 0) y := by
      funext y; simp [kink2]
    rw [e]; exact h1.add h3

lemma kink2_of_le {y0 β y : ℝ} (hy : y ≤ y0) : kink2 y0 β y = y := by
  simp only [kink2, max_eq_right (by linarith : y - y0 ≤ 0), mul_zero, add_zero]

lemma kink2_mono_gap {y0 β y z : ℝ} (hβ : 0 ≤ β) (hyz : y ≤ z) : z - y ≤ kink2 y0 β z - kink2 y0 β y := by
  simp only [kink2]
  have : β * max (y - y0) 0 ≤ β * max (z - y0) 0 :=
    mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hβ
  linarith

lemma kink2_ge {y0 β y : ℝ} (hβ : 0 ≤ β) : y + β * (y - y0) ≤ kink2 y0 β y := by
  simp only [kink2]
  have := mul_le_mul_of_nonneg_left (le_max_left (y - y0) 0) hβ
  linarith

/-! ### Posterior bounds for the signal cell -/

/-- The signal cell: posterior `μ ≤ 1 - γ` and (bad state, or good state with `ξ < p`). -/
def sigC (M : Model Ω) (μ ξ : Ω → ℝ) (γ p : ℝ) : Set Ω :=
  {ω | μ ω ≤ 1 - γ ∧ (M.θ ω = 0 ∨ (M.θ ω = 1 ∧ ξ ω < p))}

lemma sigC_meas {μ ξ : Ω → ℝ} (hμ : Measurable μ) (hξ : Measurable ξ) (γ p : ℝ) :
    MeasurableSet (sigC M μ ξ γ p) :=
  (measurableSet_le hμ measurable_const).inter
    ((M.θ_meas (measurableSet_singleton 0)).union
      ((M.θ_meas (measurableSet_singleton 1)).inter (hξ measurableSet_Iio)))

lemma SgC_decomp {S : Setting M L} {h : Ω → L.Lvl} {C X : Set Ω} (hX : MeasurableSet[SgC S h C] X) :
    ∃ B1 B2 : Set Ω, MeasurableSet[S.G ⟨L.top, top_mem L⟩] B1 ∧
      MeasurableSet[S.G ⟨L.top, top_mem L⟩] B2 ∧
      ∀ ω, (ω ∈ X ↔ (ω ∈ C ∧ ω ∈ B1) ∨ (ω ∉ C ∧ ω ∈ B2)) := by
  obtain ⟨B1, B2, h1, h2, e⟩ := hX
  refine ⟨B1, B2, h1, h2, fun ω => ?_⟩
  have := e ω
  have ht : h ω ≤ ⟨L.top, top_mem L⟩ := le_top' (h ω)
  simp only [ht, and_true] at this
  exact this

lemma theta_cases (ω : Ω) : M.θ ω = 0 ∨ M.θ ω = 1 := M.θ_binary ω

/-- On the signal cell the good state is rare: `E[θ 1_X] ≤ (p/γ) E[(1-θ) 1_X]` for every
`G_L ∨ σ(C)`-event `X ⊆ C`. -/
lemma post_C (S : Setting M L) {μ : Ω → ℝ} (hμ : Measurable[S.G ⟨L.top, top_mem L⟩] μ)
    (hμI : Integrable μ M.P)
    (hset : ∀ E, MeasurableSet[S.G ⟨L.top, top_mem L⟩] E →
      ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {h : Ω → L.Lvl} {X : Set Ω}
    (hX : MeasurableSet[SgC S h (sigC M μ ξ γ p)] X) (hXC : X ⊆ sigC M μ ξ γ p) :
    ∫ ω in X, M.θ ω ∂M.P ≤ p / γ * ∫ ω in X, (1 - M.θ ω) ∂M.P := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set C := sigC M μ ξ γ p with hCdef
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hCm : MeasurableSet C := sigC_meas (hμ.mono hGm le_rfl) hξ γ p
  obtain ⟨B1, B2, hB1, hB2, e⟩ := SgC_decomp hX
  have hXm : MeasurableSet X := by
    have : X = (C ∩ B1) ∪ (Cᶜ ∩ B2) := by
      ext ω; rw [e ω]; simp only [mem_union, mem_inter_iff, mem_compl_iff]
    rw [this]; exact (hCm.inter (hGm _ hB1)).union (hCm.compl.inter (hGm _ hB2))
  set B' : Set Ω := B1 ∩ {ω | μ ω ≤ 1 - γ} with hB'def
  have hB' : MeasurableSet[S.G topL] B' := hB1.inter (measurableSet_le hμ measurable_const)
  have hB'm : MeasurableSet B' := hGm _ hB'
  have hθI : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hmemX : ∀ ω, ω ∈ X ↔ ω ∈ C ∧ ω ∈ B1 := fun ω => by
    constructor
    · intro hx
      rcases (e ω).1 hx with h1 | h1
      · exact h1
      · exact absurd (hXC hx) h1.1
    · intro h1; exact (e ω).2 (Or.inl h1)
  -- `θ 1_X = (θ 1_{B'}) 1_{ξ < p}`
  have e1 : X.indicator M.θ = fun ω => B'.indicator M.θ ω * {ω | ξ ω < p}.indicator 1 ω := by
    funext ω
    rcases theta_cases (M := M) ω with h0 | h1
    · simp only [Set.indicator, h0]; split_ifs <;> simp
    · have hC : ω ∈ C ↔ μ ω ≤ 1 - γ ∧ ξ ω < p := by
        simp only [hCdef, sigC, mem_setOf_eq, h1, one_ne_zero, false_or, true_and]
      simp only [Set.indicator, hmemX, hC, hB'def, mem_inter_iff, mem_setOf_eq, h1, Pi.one_apply]
      by_cases ha : μ ω ≤ 1 - γ <;> by_cases hb : ξ ω < p <;> by_cases hc : ω ∈ B1 <;> simp [ha, hb, hc]
  have hX1 : ∫ ω in X, M.θ ω ∂M.P = (∫ ω in B', M.θ ω ∂M.P) * p := by
    rw [← integral_indicator hXm, e1, integral_mul_xi S hξ hind
      ((θ_meas_Mg S).indicator (set_Mg S hB')) p, integral_indicator hB'm,
      realMeas_xi M hξ hmap hp0 hp1]
  -- `(1-θ) 1_X = (1-θ) 1_{B'}`
  have e2 : X.indicator (fun ω => 1 - M.θ ω) = B'.indicator (fun ω => 1 - M.θ ω) := by
    funext ω
    rcases theta_cases (M := M) ω with h0 | h1
    · have hC : ω ∈ C ↔ μ ω ≤ 1 - γ := by
        simp only [hCdef, sigC, mem_setOf_eq, h0, true_or, and_true]
      simp only [Set.indicator, hmemX, hC, hB'def, mem_inter_iff, mem_setOf_eq]
      by_cases ha : μ ω ≤ 1 - γ <;> by_cases hc : ω ∈ B1 <;> simp [ha, hc]
    · simp only [Set.indicator, h1, sub_self]; split_ifs <;> rfl
  have hX2 : ∫ ω in X, (1 - M.θ ω) ∂M.P = ∫ ω in B', (1 - M.θ ω) ∂M.P := by
    rw [← integral_indicator hXm, e2, integral_indicator hB'm]
  have h3 : ∫ ω in B', M.θ ω ∂M.P ≤ M.P.real B' := by
    have := setIntegral_mono_on hθI.integrableOn (integrable_const (1 : ℝ)).integrableOn hB'm
      (fun ω _ => θ_le_one M ω)
    rwa [setIntegral_const, smul_eq_mul, mul_one] at this
  have h4 : γ * M.P.real B' ≤ ∫ ω in B', (1 - M.θ ω) ∂M.P := by
    rw [integral_sub (integrable_const _).integrableOn hθI.integrableOn, hset B' hB',
      ← integral_sub (integrable_const _).integrableOn hμI.integrableOn]
    have := setIntegral_mono_on (integrable_const γ).integrableOn
      ((integrable_const (1 : ℝ)).sub hμI).integrableOn hB'm (fun ω hω => by
        have := hω.2; simp only [mem_setOf_eq] at this; simp only [Pi.sub_apply]; linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  rw [hX1, hX2]
  have h5 : 0 ≤ p / γ := div_nonneg hp0 hγ.le
  calc (∫ ω in B', M.θ ω ∂M.P) * p ≤ M.P.real B' * p := mul_le_mul_of_nonneg_right h3 hp0
    _ = p / γ * (γ * M.P.real B') := by field_simp
    _ ≤ p / γ * ∫ ω in B', (1 - M.θ ω) ∂M.P := mul_le_mul_of_nonneg_left h4 h5

/-- Off the signal cell the bad state is rare: `E[(1-θ) 1_X] ≤ γ P(X)` for every `G_L ∨ σ(C)`-event
`X` disjoint from `C`. -/
lemma post_Cc (S : Setting M L) {μ : Ω → ℝ} (hμ : Measurable[S.G ⟨L.top, top_mem L⟩] μ)
    (hμI : Integrable μ M.P)
    (hset : ∀ E, MeasurableSet[S.G ⟨L.top, top_mem L⟩] E →
      ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {γ p : ℝ} (hγ : 0 ≤ γ) {h : Ω → L.Lvl} {X : Set Ω}
    (hX : MeasurableSet[SgC S h (sigC M μ ξ γ p)] X) (hXC : ∀ ω ∈ X, ω ∉ sigC M μ ξ γ p) :
    ∫ ω in X, (1 - M.θ ω) ∂M.P ≤ γ * M.P.real X := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set C := sigC M μ ξ γ p with hCdef
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hCm : MeasurableSet C := sigC_meas (hμ.mono hGm le_rfl) hξ γ p
  obtain ⟨B1, B2, hB1, hB2, e⟩ := SgC_decomp hX
  have hXm : MeasurableSet X := by
    have : X = (C ∩ B1) ∪ (Cᶜ ∩ B2) := by
      ext ω; rw [e ω]; simp only [mem_union, mem_inter_iff, mem_compl_iff]
    rw [this]; exact (hCm.inter (hGm _ hB1)).union (hCm.compl.inter (hGm _ hB2))
  set B' : Set Ω := B2 ∩ {ω | 1 - γ < μ ω} with hB'def
  have hB' : MeasurableSet[S.G topL] B' := hB2.inter (measurableSet_lt measurable_const hμ)
  have hB'm : MeasurableSet B' := hGm _ hB'
  have hθI : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hmemX : ∀ ω, ω ∈ X ↔ ω ∉ C ∧ ω ∈ B2 := fun ω => by
    constructor
    · intro hx
      rcases (e ω).1 hx with h1 | h1
      · exact absurd h1.1 (hXC ω hx)
      · exact h1
    · intro h1; exact (e ω).2 (Or.inr h1)
  have e2 : X.indicator (fun ω => 1 - M.θ ω) = B'.indicator (fun ω => 1 - M.θ ω) := by
    funext ω
    rcases theta_cases (M := M) ω with h0 | h1
    · have hC : ω ∈ C ↔ μ ω ≤ 1 - γ := by
        simp only [hCdef, sigC, mem_setOf_eq, h0, true_or, and_true]
      simp only [Set.indicator, hmemX, hC, hB'def, mem_inter_iff, mem_setOf_eq, not_le]
      by_cases ha : 1 - γ < μ ω <;> by_cases hc : ω ∈ B2 <;> simp [ha, hc]
    · simp only [Set.indicator, h1, sub_self]; split_ifs <;> rfl
  have hsub : B' ⊆ X := fun ω hω => (hmemX ω).2 ⟨fun hc => by
    have := hc.1; have := hω.2; simp only [mem_setOf_eq] at *; linarith, hω.1⟩
  rw [← integral_indicator hXm, e2, integral_indicator hB'm,
    integral_sub (integrable_const _).integrableOn hθI.integrableOn, hset B' hB',
    ← integral_sub (integrable_const _).integrableOn hμI.integrableOn]
  have := setIntegral_mono_on ((integrable_const (1 : ℝ)).sub hμI).integrableOn
    (integrable_const γ).integrableOn hB'm (fun ω hω => by
      have := hω.2; simp only [mem_setOf_eq] at this; simp only [Pi.sub_apply]; linarith)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hγ)

lemma theta_integrable : Integrable M.θ M.P := by
  haveI := M.isProb
  exact Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)

/-- Replacing the state by its `G_L ∨ σ(C)`-posterior in payoff differences of
`G_L ∨ σ(C)`-measurable levels over `G_L ∨ σ(C)`-events. -/
lemma setIntegral_rv_condExp (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {C : Set Ω}
    (hC : MeasurableSet C) {w : StatePayoff} (hw : ContW L w) {D : Set Ω}
    (hD : MeasurableSet[SgC S h C] D) {a b : Ω → L.Lvl} (ha : Measurable[SgC S h C] a)
    (hb : Measurable[SgC S h C] b) :
    ∫ ω in D, (rv M w a ω - rv M w b ω) ∂M.P =
      ∫ ω in D, (w.ind ((M.P[M.θ | SgC S h C]) ω) (a ω) -
        w.ind ((M.P[M.θ | SgC S h C]) ω) (b ω)) ∂M.P := by
  classical
  haveI := M.isProb
  have hm := SgC_le S hh hC
  set q := M.P[M.θ | SgC S h C] with hqdef
  have hDm : MeasurableSet D := hm _ hD
  set f : Ω → ℝ := D.indicator (fun ω => (w.good (a ω) - w.bad (a ω)) - (w.good (b ω) - w.bad (b ω)))
  set g : Ω → ℝ := D.indicator (fun ω => w.bad (a ω) - w.bad (b ω))
  have hfm : Measurable[SgC S h C] f :=
    ((((measurable_comp_lvl ha hw.1).sub (measurable_comp_lvl ha hw.2)).sub
      ((measurable_comp_lvl hb hw.1).sub (measurable_comp_lvl hb hw.2)))).indicator hD
  obtain ⟨K1, hK1⟩ := exists_bound _ hw.1
  obtain ⟨K2, hK2⟩ := exists_bound _ hw.2
  have hfb : ∀ ω, ‖f ω‖ ≤ 2 * K1 + 2 * K2 := fun ω => by
    have := hK1 (a ω); have := hK1 (b ω); have := hK2 (a ω); have := hK2 (b ω)
    have hK1n : 0 ≤ K1 := (abs_nonneg _).trans (hK1 (a ω))
    have hK2n : 0 ≤ K2 := (abs_nonneg _).trans (hK2 (a ω))
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ D
    · simp only [f, indicator_of_mem hω]
      rw [abs_le] at *; constructor <;> linarith
    · simp only [f, indicator_of_notMem hω, abs_zero]; linarith
  have hfI : Integrable f M.P := (integrable_const (2 * K1 + 2 * K2)).mono'
    (hfm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hfb)
  have hgI : Integrable g M.P := by
    refine (integrable_const (2 * K2)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((((measurable_comp_lvl (ha.mono hm le_rfl) hw.2).sub
        (measurable_comp_lvl (hb.mono hm le_rfl) hw.2))).indicator hDm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have := hK2 (a ω); have := hK2 (b ω)
      have hK2n : 0 ≤ K2 := (abs_nonneg _).trans (hK2 (a ω))
      by_cases hω : ω ∈ D
      · simp only [g, indicator_of_mem hω]; rw [abs_le] at *; constructor <;> linarith
      · simp only [g, indicator_of_notMem hω, abs_zero]; linarith
  have hθI := theta_integrable (M := M)
  have hfθ : Integrable (f * M.θ) M.P := by
    refine hfI.norm.mono' (hfI.aestronglyMeasurable.mul hθI.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply, norm_mul, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg (f ω))
      (show ‖M.θ ω‖ ≤ 1 by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hce := condExp_stronglyMeasurable_mul_of_bound hm hfm.stronglyMeasurable hθI
    (2 * K1 + 2 * K2) (ae_of_all _ hfb)
  have key : ∫ ω, (f * M.θ) ω ∂M.P = ∫ ω, (f * q) ω ∂M.P := by
    calc ∫ ω, (f * M.θ) ω ∂M.P = ∫ ω, (M.P[f * M.θ | SgC S h C]) ω ∂M.P :=
          (integral_condExp hm).symm
      _ = ∫ ω, (f * q) ω ∂M.P := integral_congr_ae hce
  have hfq : Integrable (f * q) M.P := by
    have h1 : Integrable (M.P[f * M.θ | SgC S h C]) M.P := integrable_condExp
    exact h1.congr hce
  have e1 : D.indicator (fun ω => rv M w a ω - rv M w b ω) = fun ω => f ω * M.θ ω + g ω := by
    funext ω
    by_cases hω : ω ∈ D
    · simp only [f, g, indicator_of_mem hω, rv, StatePayoff.ind]; ring
    · simp only [f, g, indicator_of_notMem hω, zero_mul, add_zero]
  have e2 : D.indicator (fun ω => w.ind (q ω) (a ω) - w.ind (q ω) (b ω)) =
      fun ω => f ω * q ω + g ω := by
    funext ω
    by_cases hω : ω ∈ D
    · simp only [f, g, indicator_of_mem hω, StatePayoff.ind]; ring
    · simp only [f, g, indicator_of_notMem hω, zero_mul, add_zero]
  rw [← integral_indicator hDm, ← integral_indicator hDm, e1, e2,
    integral_add (f := fun ω => f ω * M.θ ω) hfθ hgI, integral_add (f := fun ω => f ω * q ω) hfq hgI]
  simp only [Pi.mul_apply] at key
  rw [key]

/-- The `G_L ∨ σ(C)`-posterior is at most `p/γ` on the signal cell. -/
lemma post_q_C (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {μ : Ω → ℝ} (hμ : Measurable[S.G ⟨L.top, top_mem L⟩] μ) (hμI : Integrable μ M.P)
    (hset : ∀ E, MeasurableSet[S.G ⟨L.top, top_mem L⟩] E →
      ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂M.P, ω ∈ sigC M μ ξ γ p →
      (M.P[M.θ | SgC S h (sigC M μ ξ γ p)]) ω ≤ p / γ := by
  classical
  haveI := M.isProb
  set C := sigC M μ ξ γ p
  have hCm : MeasurableSet C := sigC_meas (hμ.mono (S.G.le _) le_rfl) hξ γ p
  have hm := SgC_le S hh hCm
  set q := M.P[M.θ | SgC S h C]
  have hqm : Measurable[SgC S h C] q := stronglyMeasurable_condExp.measurable
  set Z : Set Ω := C ∩ {ω | p / γ < q ω}
  have hZ : MeasurableSet[SgC S h C] Z := (C_SgC S h C).inter (measurableSet_lt measurable_const hqm)
  have hZm : MeasurableSet Z := hm _ hZ
  have hθI := theta_integrable (M := M)
  have h1 : ∫ ω in Z, q ω ∂M.P = ∫ ω in Z, M.θ ω ∂M.P := setIntegral_condExp hm hθI hZ
  have h2 := post_C S hμ hμI hset hξ hmap hind hγ hp0 hp1 hZ inter_subset_left
  have h3 : ∫ ω in Z, (1 - M.θ ω) ∂M.P ≤ M.P.real Z := by
    have := setIntegral_mono_on ((integrable_const (1:ℝ)).sub hθI).integrableOn
      (integrable_const (1 : ℝ)).integrableOn hZm (fun ω _ => by
        simp only [Pi.sub_apply]; linarith [θ_nonneg M ω])
    rwa [setIntegral_const, smul_eq_mul, mul_one] at this
  have hc : 0 ≤ p / γ := div_nonneg hp0 hγ.le
  have h4 : ∫ ω in Z, (q ω - p / γ) ∂M.P ≤ 0 := by
    rw [integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, h1]
    nlinarith [mul_le_mul_of_nonneg_left h3 hc]
  have hP : M.P Z = 0 := by
    by_contra hpos
    have hnn : 0 ≤ᵐ[M.P] Z.indicator (fun ω => q ω - p / γ) := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ Z
      · simp only [Pi.zero_apply, indicator_of_mem hω]; exact (sub_pos.2 hω.2).le
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (Z.indicator (fun ω => q ω - p / γ)) M.P :=
      (integrable_condExp.sub (integrable_const _)).indicator hZm
    have := (integral_pos_iff_support_of_nonneg_ae hnn hI).2 (by
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun ω hω => ?_)
      simp only [Function.mem_support, indicator_of_mem hω]; exact (sub_pos.2 hω.2).ne')
    rw [integral_indicator hZm] at this
    linarith
  rw [measure_eq_zero_iff_ae_notMem] at hP
  filter_upwards [hP] with ω hω hc'
  exact not_lt.1 fun h' => hω ⟨hc', h'⟩

/-- The `G_L ∨ σ(C)`-posterior is at least `1 - γ` off the signal cell. -/
lemma post_q_Cc (S : Setting M L) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {μ : Ω → ℝ} (hμ : Measurable[S.G ⟨L.top, top_mem L⟩] μ) (hμI : Integrable μ M.P)
    (hset : ∀ E, MeasurableSet[S.G ⟨L.top, top_mem L⟩] E →
      ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {γ p : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ ω ∂M.P, ω ∉ sigC M μ ξ γ p →
      1 - γ ≤ (M.P[M.θ | SgC S h (sigC M μ ξ γ p)]) ω := by
  classical
  haveI := M.isProb
  set C := sigC M μ ξ γ p
  have hCm : MeasurableSet C := sigC_meas (hμ.mono (S.G.le _) le_rfl) hξ γ p
  have hm := SgC_le S hh hCm
  set q := M.P[M.θ | SgC S h C]
  have hqm : Measurable[SgC S h C] q := stronglyMeasurable_condExp.measurable
  set Z : Set Ω := Cᶜ ∩ {ω | q ω < 1 - γ}
  have hZ : MeasurableSet[SgC S h C] Z :=
    (C_SgC S h C).compl.inter (measurableSet_lt hqm measurable_const)
  have hZm : MeasurableSet Z := hm _ hZ
  have hθI := theta_integrable (M := M)
  have h1 : ∫ ω in Z, q ω ∂M.P = ∫ ω in Z, M.θ ω ∂M.P := setIntegral_condExp hm hθI hZ
  have h2 := post_Cc S hμ hμI hset hξ hγ hZ (fun ω hω => hω.1)
  have h4 : ∫ ω in Z, ((1 - γ) - q ω) ∂M.P ≤ 0 := by
    rw [integral_sub (integrable_const _).integrableOn integrable_condExp.integrableOn,
      setIntegral_const, smul_eq_mul, h1]
    rw [integral_sub (integrable_const _).integrableOn hθI.integrableOn, setIntegral_const,
      smul_eq_mul] at h2
    linarith
  have hP : M.P Z = 0 := by
    by_contra hpos
    have hnn : 0 ≤ᵐ[M.P] Z.indicator (fun ω => (1 - γ) - q ω) := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ Z
      · simp only [Pi.zero_apply, indicator_of_mem hω]; exact (sub_pos.2 hω.2).le
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (Z.indicator (fun ω => (1 - γ) - q ω)) M.P :=
      ((integrable_const _).sub integrable_condExp).indicator hZm
    have := (integral_pos_iff_support_of_nonneg_ae hnn hI).2 (by
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun ω hω => ?_)
      simp only [Function.mem_support, indicator_of_mem hω]; exact (sub_pos.2 hω.2).ne')
    rw [integral_indicator hZm] at this
    linarith
  rw [measure_eq_zero_iff_ae_notMem] at hP
  filter_upwards [hP] with ω hω hc'
  exact not_lt.1 fun h' => hω ⟨hc', h'⟩

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- The sandbox agent does not stop before a `G`-stopping level `τ0 ≤ ℓ̄`, for any learning process
whose sandbox response truncated at `τ0` is a `G`-stopping level. -/
lemma sb_ge_gen {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    (hminG : IsStopLevel S.G (fun ω => min (lstar S F u (sandbox ℓbar) ω) (τ0 ω))) :
    ∀ᵐ ω ∂M.P, τ0 ω ≤ lstar S F u (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hsb := sandbox_inPhi_v2 hτ
  have hL : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar)
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => sandbox ℓbar (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hsb.2.1 F h
  have h0 : (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) = fun _ => (0 : ℝ) := by
    funext ω; simp [sandbox_apply]
  have hτI : Integrable (fun ω => (sandbox ℓbar (ℓbar ω) ω).toReal) M.P := by
    rw [h0]; exact integrable_const _
  have hτf : ∀ᵐ ω ∂M.P, sandbox ℓbar (ℓbar ω) ω ≠ ⊤ ∧ sandbox ℓbar (ℓbar ω) ω ≠ ⊥ :=
    ae_of_all _ fun ω => by simp [sandbox_apply]
  have hLG : IsLStar S G0 u (sandbox ℓbar) (lstar S G0 u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 G0 u hu)
  have hGe := sandbox_noInfo hℓbar huniq hu
  refine ge_of_lstar2 huW hfin hL (hFG hτ0) (hFG hτ) hτ0b hmeasF hτI hτf ?_
  intro B hB
  have hstop : IsStopLevel S.G (fun ω => if ω ∈ B then ℓb ω else ℓbar ω) := by
    have hpc := isStopLevel_piece hminG hτ ((lt_mem_stopSigma hfin hminG hτ0).compl)
      (fun ω _ => (min_le_right _ _).trans (hτ0b ω))
    convert hpc using 1
    funext ω
    subst hB
    by_cases h : ℓb ω < τ0 ω
    · have hmm : min (ℓb ω) (τ0 ω) = ℓb ω := min_eq_left h.le
      simp [h, hmm]
    · have hmm : min (ℓb ω) (τ0 ω) = τ0 ω := min_eq_right (not_lt.1 h)
      simp [h, hmm]
  have h1 := hLG.1.2 _ hstop
  rw [agentObj_congr G0 huW hsb.2.1 hLG.1.1 hτ hGe,
    agentObj_eq G0 huW hstop (phi_stop_measurable hsb.2.1 G0 hstop),
    agentObj_eq G0 huW hτ (phi_stop_measurable hsb.2.1 G0 hτ)] at h1
  exact h1

lemma stopSigma_le_SgC {S : Setting M L} {hfin : L.carrier.Finite} {h : Ω → L.Lvl}
    {hh : IsStopLevel S.G h} {C : Set Ω} {hC : MeasurableSet C} {σ : Ω → L.Lvl}
    (hσ : IsStopLevel (fullRevL S hfin hh hC).F σ) {A : Set Ω}
    (hA : MeasurableSet[stopSigma (fullRevL S hfin hh hC).F σ] A) : MeasurableSet[SgC S h C] A :=
  (iSup_le fun l => fullRevL_le l) _ (measurableSet_stopSigma_iff_aux hσ hA).1

lemma Gstop_SgC {S : Setting M L} {h : Ω → L.Lvl} {C : Set Ω} {σ : Ω → L.Lvl}
    (hσ : IsStopLevel S.G σ) : Measurable[SgC S h C] σ :=
  (measurable_stop_G hσ).mono (G_le_SgC S h C _) le_rfl

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- A function that is a.e. positive on `Y` and has nonpositive integral over `Y` forces `Y` null. -/
lemma null_of_pos_setIntegral_nonpos {P : Measure Ω} {Y : Set Ω} (hY : MeasurableSet Y)
    {f : Ω → ℝ} (hf : IntegrableOn f Y P) (hpos : ∀ᵐ ω ∂P, ω ∈ Y → 0 < f ω)
    (hle : ∫ ω in Y, f ω ∂P ≤ 0) : P Y = 0 := by
  by_contra hne
  have hnn : 0 ≤ᵐ[P.restrict Y] f := by
    rw [EventuallyLE, ae_restrict_iff' hY]
    filter_upwards [hpos] with ω h1 h2; exact (h1 h2).le
  have := (setIntegral_pos_iff_support_of_nonneg_ae hnn hf).2 (by
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono_ae ?_)
    filter_upwards [hpos] with ω h1 h2
    exact ⟨(h1 h2).ne', h2⟩)
  linarith

lemma integrable_ind_diff {w : StatePayoff} (hw : ContW L w) {q : Ω → ℝ} (hq : Integrable q M.P)
    {a b : Ω → L.Lvl} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun ω => w.ind (q ω) (a ω) - w.ind (q ω) (b ω)) M.P := by
  haveI := M.isProb
  obtain ⟨K1, hK1⟩ := exists_bound _ hw.1
  obtain ⟨K2, hK2⟩ := exists_bound _ hw.2
  have e : (fun ω => w.ind (q ω) (a ω) - w.ind (q ω) (b ω)) = fun ω =>
      ((w.good (a ω) - w.bad (a ω)) - (w.good (b ω) - w.bad (b ω))) * q ω +
        (w.bad (a ω) - w.bad (b ω)) := by
    funext ω; simp only [StatePayoff.ind]; ring
  rw [e]
  have hm1 : Measurable (fun ω => (w.good (a ω) - w.bad (a ω)) - (w.good (b ω) - w.bad (b ω))) :=
    ((measurable_comp_lvl ha hw.1).sub (measurable_comp_lvl ha hw.2)).sub
      ((measurable_comp_lvl hb hw.1).sub (measurable_comp_lvl hb hw.2))
  have hm2 : Measurable (fun ω => w.bad (a ω) - w.bad (b ω)) :=
    (measurable_comp_lvl ha hw.2).sub (measurable_comp_lvl hb hw.2)
  refine Integrable.add (hq.bdd_mul hm1.aestronglyMeasurable (c := 2 * K1 + 2 * K2)
    (ae_of_all _ fun ω => ?_)) (Integrable.of_bound hm2.aestronglyMeasurable (2 * K2)
    (ae_of_all _ fun ω => ?_))
  · have := hK1 (a ω); have := hK1 (b ω); have := hK2 (a ω); have := hK2 (b ω)
    rw [Real.norm_eq_abs, abs_le] at *; constructor <;> linarith
  · have := hK2 (a ω); have := hK2 (b ω)
    rw [Real.norm_eq_abs, abs_le] at *; constructor <;> linarith

/-- With a low posterior a strictly later level is strictly worse. -/
lemma lowpost {q δ C1 mg dg db : ℝ} (hq : q ≤ δ) (hδ : 0 ≤ δ) (hdg0 : 0 ≤ dg) (hdg : dg ≤ C1)
    (hdb : db ≤ -mg) (hmg : 0 < mg) (hkey : δ * (C1 + mg) < mg) : q * dg + (1 - q) * db < 0 := by
  have hC1 : 0 ≤ C1 := hdg0.trans hdg
  have hδ1 : δ < 1 := by
    by_contra h; push_neg at h; nlinarith
  have h1 : q * dg ≤ δ * C1 := by
    rcases le_or_gt 0 q with hq0 | hq0
    · calc q * dg ≤ δ * dg := mul_le_mul_of_nonneg_right hq hdg0
        _ ≤ δ * C1 := mul_le_mul_of_nonneg_left hdg hδ
    · have : q * dg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0.le hdg0
      nlinarith
  have h2 : (1 - q) * db ≤ (1 - δ) * (-mg) := by
    have hdb0 : db ≤ 0 := by linarith
    calc (1 - q) * db ≤ (1 - δ) * db := by nlinarith
      _ ≤ (1 - δ) * (-mg) := mul_le_mul_of_nonneg_left hdb (by linarith)
  nlinarith

/-- With a high posterior a later level is strictly better. -/
lemma highpost {q γ dgv dg db : ℝ} (hq : 1 - γ ≤ q) (hγ1 : γ ≤ 1) (hdg : dgv ≤ dg) (hdgv : 0 ≤ dgv)
    (hdb : db ≤ 0) (hkey : 0 < (1 - γ) * dgv + γ * db) : 0 < q * dg + (1 - q) * db := by
  have h1 : 0 ≤ (q - (1 - γ)) * (dg - db) := mul_nonneg (by linarith) (by linarith)
  have h2 : (1 - γ) * dgv ≤ (1 - γ) * dg := mul_le_mul_of_nonneg_left hdg (by linarith)
  nlinarith

lemma ind_sub (w : StatePayoff) (q : ℝ) (a b : ℝ) :
    w.ind q a - w.ind q b = q * (w.good a - w.good b) + (1 - q) * (w.bad a - w.bad b) := by
  simp only [StatePayoff.ind]; ring

open Classical in
/-- **Lemma 9 (core).** Suppose `φ` weakly conditionally dominates the sandbox on the stopping
event at `h`. Then a `G`-stopping level `s` cannot carry a finite transfer `φ_s ≤ n` on a
`G_L`-event `A' ⊆ {h < ℓ̄ = l1 < l2 = s}` on which `φ_h ≥ -n`, the posterior `P(θ = 1 | G_L)` is
at most `1 - γ`, and the good state has positive mass. -/
theorem cond_stop_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : ∀ a b : L.Lvl, a < b → γ * (M.v.bad a - M.v.bad b) < (1 - γ) * (M.v.good b - M.v.good a))
    {l1 l2 : L.Lvl} (hl12 : l1 < l2) {n : ℝ} (hn : 0 ≤ n)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A')
    (hA'θ : 0 < ∫ ω in A', M.θ ω ∂M.P)
    (hA' : ∀ ω ∈ A', h ω < ℓbar ω ∧ ℓbar ω = l1 ∧ s ω = l2 ∧
      (M.P[M.θ | S.G ⟨L.top, top_mem L⟩]) ω ≤ 1 - γ ∧ φ (s ω) ω ≤ (n : EReal) ∧
      ((-n : ℝ) : EReal) ≤ φ (h ω) ω) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hθI := theta_integrable (M := M)
  -- the posterior given `G_L`
  set μ : Ω → ℝ := M.P[M.θ | S.G topL] with hμdef
  have hμm : Measurable[S.G topL] μ := stronglyMeasurable_condExp.measurable
  have hμI : Integrable μ M.P := integrable_condExp
  have hset : ∀ E, MeasurableSet[S.G topL] E → ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P :=
    fun E hE => (setIntegral_condExp hGm hθI hE).symm
  -- constants
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  obtain ⟨C0', hC0'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  set C0 : ℝ := 2 * C0' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC0 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C0 := fun a b => by
    have := hC0' a; have := hC0' b; rw [abs_le] at *; simp only [C0]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  have hC0pos : 0 < C0 := by have := (abs_nonneg _).trans (hC0' topL); simp only [C0]; linarith
  obtain ⟨mg, hmg, hgap⟩ := bad_gap hfin M.hv
  set δ' : ℝ := mg / (2 * (C1 + mg)) with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'key : δ' * (C1 + mg) < mg := by
    rw [hδ'def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ'def, div_le_one (by positivity)]; linarith
  set p : ℝ := γ * δ' with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    calc p = γ * δ' := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ1.le hδ'1 hδ'0.le zero_le_one
      _ = 1 := one_mul 1
  have hpγ : p / γ = δ' := by rw [hpdef]; field_simp
  -- the signal cell and the learning process
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  set C : Set Ω := sigC M μ ξ γ p with hCdef
  have hCm : MeasurableSet C := sigC_meas (hμm.mono hGm le_rfl) hξm γ p
  set F : Learning S := fullRevL S hfin hh hCm with hFdef
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hτF := hFG hτ
  have hsF := hFG hs
  have hSgm : SgC S h C ≤ m0 := SgC_le S hh hCm
  set q : Ω → ℝ := M.P[M.θ | SgC S h C] with hqdef
  have hqI : Integrable q M.P := integrable_condExp
  have hqC : ∀ᵐ ω ∂M.P, ω ∈ C → q ω ≤ δ' := by
    have := post_q_C S hh hμm hμI hset hξm hmap hind hγ0 hp0 hp1
    filter_upwards [this] with ω h1 h2; rw [← hpγ]; exact h1 h2
  have hqCc : ∀ᵐ ω ∂M.P, ω ∉ C → 1 - γ ≤ q ω := post_q_Cc S hh hμm hμI hset hξm hγ0.le
  have hGS : ∀ {E : Set Ω}, MeasurableSet[S.G topL] E → MeasurableSet[SgC S h C] E :=
    fun hE => G_le_SgC S h C topL _ hE
  have hhS : Measurable[SgC S h C] h := Gstop_SgC hh
  have hτS : Measurable[SgC S h C] ℓbar := Gstop_SgC hτ
  have hsS : Measurable[SgC S h C] s := Gstop_SgC hs
  -- the event `X` and the mass of the good state on it
  set X : Set Ω := C ∩ A' with hXdef
  have hXS : MeasurableSet[SgC S h C] X := (C_SgC S h C).inter (hGS hA'G)
  have hXm : MeasurableSet X := hSgm _ hXS
  have hXθ : ∫ ω in X, M.θ ω ∂M.P = p * ∫ ω in A', M.θ ω ∂M.P := by
    have e1 : X.indicator M.θ = fun ω => A'.indicator M.θ ω * {ω | ξ ω < p}.indicator 1 ω := by
      funext ω
      rcases theta_cases (M := M) ω with h0 | h1
      · simp only [Set.indicator, h0]; split_ifs <;> simp
      · by_cases hA : ω ∈ A'
        · have hC : ω ∈ C ↔ ξ ω < p := by
            simp only [hCdef, sigC, mem_setOf_eq, h1, one_ne_zero, false_or, true_and]
            exact ⟨fun h => h.2, fun h => ⟨(hA' ω hA).2.2.2.1, h⟩⟩
          simp only [Set.indicator, hXdef, mem_inter_iff, hC, hA, and_true, h1, Pi.one_apply,
            if_true, one_mul, mem_setOf_eq]
        · simp only [Set.indicator, hXdef, mem_inter_iff, hA, and_false, if_false, zero_mul]
    rw [← integral_indicator hXm, e1, integral_mul_xi S hξm hind
      ((θ_meas_Mg S).indicator (set_Mg S hA'G)) p, integral_indicator hA'm,
      realMeas_xi M hξm hmap hp0 hp1, mul_comm]
  set tX : ℝ := ∫ ω in X, M.θ ω ∂M.P with htXdef
  have htX : 0 < tX := by
    rw [hXθ]
    have : 0 < p := by positivity
    positivity
  set PX : ℝ := M.P.real X with hPXdef
  have hPX : 0 < PX := by
    have h1 : tX ≤ PX := by
      have := setIntegral_mono_on hθI.integrableOn (integrable_const (1 : ℝ)).integrableOn hXm
        (fun ω _ => θ_le_one M ω)
      rwa [setIntegral_const, smul_eq_mul, mul_one] at this
    linarith
  have hXpos : M.P X ≠ 0 := by
    intro h0; rw [hPXdef, measureReal_def, h0, ENNReal.toReal_zero] at hPX; exact lt_irrefl _ hPX
  -- the kinked preference
  set y0 : ℝ := (M.v.good l1 + M.v.good l2) / 2 with hy0def
  set c2 : ℝ := (M.v.good l2 - M.v.good l1) / 2 with hc2def
  have hc2 : 0 < c2 := by have := good_lt M.hv hl12; rw [hc2def]; linarith
  set β : ℝ := (C0 + 2 * n + 1) * PX / (c2 * tX) with hβdef
  have hβ : 0 ≤ β := by positivity
  have hβc : β * c2 * tX = (C0 + 2 * n + 1) * PX := by
    rw [hβdef]; field_simp
  set u : StatePayoff := M.v.comp (kink2 y0 β) with hudef
  have hu : u ∈ AgentPrefs M.v := kink2_mem hβ
  have huW : ContW L u := contW_of_prefs L M.hv hu
  have hug : ∀ x, u.good x = kink2 y0 β (M.v.good x) := fun x => rfl
  have hy0 : ∀ l : L.Lvl, M.v.bad l ≤ y0 := fun l => by
    have h1 := (v_sign M.hv l).2; have h2 := (v_sign M.hv l1).1; have h3 := (v_sign M.hv l2).1
    rw [hy0def]; linarith
  have hub : ∀ l : L.Lvl, u.bad l = M.v.bad l := fun l => kink2_of_le (hy0 l)
  have hul : ∀ l : L.Lvl, l ≤ l1 → u.good l = M.v.good l := fun l hl => by
    rw [hug]; apply kink2_of_le
    have := good_le M.hv hl; have := good_lt M.hv hl12; rw [hy0def]; linarith
  have hugap : ∀ a b : L.Lvl, a ≤ b → M.v.good b - M.v.good a ≤ u.good b - u.good a :=
    fun a b hab => by rw [hug, hug]; exact kink2_mono_gap hβ (good_le M.hv hab)
  have hus : ∀ a : L.Lvl, a ≤ l1 → β * c2 ≤ u.good l2 - u.good a := fun a ha => by
    rw [hul a ha, hug]
    have h1 := kink2_ge (y0 := y0) (y := M.v.good l2) hβ
    have h2 := good_le M.hv (ha.trans hl12.le)
    have e : M.v.good l2 - y0 = c2 := by rw [hy0def, hc2def]; ring
    rw [e] at h1; linarith
  -- the region and its measurability
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hRS : MeasurableSet[SgC S h C] R := hGS hRG
  have hXR : ∀ ω ∈ X, ω ∈ R := fun ω hω => (hA' ω hω.2).1
  -- the sandbox agent
  have hsb := sandbox_inPhi_v2 hτ
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hℓbS : Measurable[SgC S h C] ℓb := fullRevL_meas hℓbF
  have hℓbm : Measurable ℓb := measurable_stop hℓbF
  have hble := sb_le hτ F hu
  have hbge : ∀ᵐ ω ∂M.P, min (h ω) (ℓbar ω) ≤ ℓb ω := by
    refine sb_ge_gen hℓbar huniq hfin F hu (isStopLevel_min hh hτ) (fun ω => min_le_right _ _) ?_
    have e : (fun ω => min (ℓb ω) (min (h ω) (ℓbar ω))) =
        fun ω => min (min (ℓb ω) (h ω)) (ℓbar ω) := funext fun ω => (min_assoc _ _ _).symm
    rw [e]; exact isStopLevel_min (fullRevL_min_G hℓbF) hτ
  have hτm := measurable_stop hτ
  have hhm := measurable_stop hh
  have hsm := measurable_stop hs
  -- Step 1: off the signal cell, the sandbox agent does not stop at `h` on `R`
  set Y : Set Ω := R ∩ Cᶜ ∩ {ω | ℓb ω = h ω} with hYdef
  have hYS : MeasurableSet[SgC S h C] Y := by
    refine (hRS.inter (C_SgC S h C).compl).inter ?_
    have e : {ω | ℓb ω = h ω} = {ω | ℓb ω ≤ h ω} ∩ {ω | h ω ≤ ℓb ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓbS hhS).inter (measurableSet_le hhS hℓbS)
  have hYm : MeasurableSet Y := hSgm _ hYS
  have hY0 : M.P Y = 0 := by
    have hYb : MeasurableSet[stopSigma F.F ℓb] Y :=
      fullRevL_mem_stopSigma hYS hℓbF fun ω hω => le_of_eq hω.2.symm
    set m : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓb ω with hmdef
    have hmF : IsStopLevel F.F m := isStopLevel_piece2 hℓbF hτF hYb fun ω hω => by
      rw [show ℓb ω = h ω from hω.2]; exact (show h ω < ℓbar ω from hω.1.1).le
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hmdef]; split_ifs
      · exact le_rfl
      · exact h1
    have h1 := hLb.1.2 m hmF
    rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at h1
    have hJ := J_diff_C M huW (measurable_stop hmF) hℓbm (C := Y) (ℓ1' := ℓbar) (ℓ2' := h)
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
      (ae_of_all _ fun ω hω => hω.2)
    rw [integral_indicator hYm, setIntegral_rv_condExp S hh hCm huW hYS hτS hhS] at hJ
    refine null_of_pos_setIntegral_nonpos hYm
      (integrable_ind_diff huW hqI hτm hhm).integrableOn ?_ (by linarith)
    filter_upwards [hqCc] with ω hq hω
    rw [ind_sub, hub, hub]
    have hlt : h ω < ℓbar ω := hω.1.1
    refine highpost (hq hω.1.2) hγ1.le (hugap _ _ hlt.le) (sub_nonneg.2 (good_le M.hv hlt.le))
      (sub_nonpos.2 (bad_le M.hv hlt.le)) ?_
    have := hγs _ _ hlt
    linarith
  -- Step 2: on `X` the sandbox agent stops at `h`
  set D' : Set Ω := X ∩ {ω | h ω < ℓb ω} with hD'def
  have hD'S : MeasurableSet[SgC S h C] D' := hXS.inter (measurableSet_lt hhS hℓbS)
  have hD'm : MeasurableSet D' := hSgm _ hD'S
  have hD'0 : M.P D' = 0 := by
    have hWh : MeasurableSet[stopSigma F.F h] D' := fullRevL_mem_stopSigma hD'S hhF fun _ _ => le_rfl
    have hWb : MeasurableSet[stopSigma F.F ℓb] D' :=
      fullRevL_mem_stopSigma hD'S hℓbF fun ω hω => (show h ω < ℓb ω from hω.2).le
    set m : Ω → L.Lvl := fun ω => if ω ∈ D' then h ω else ℓb ω with hmdef
    have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hhF hℓbF hWh hWb fun _ _ => le_rfl
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hmdef]; split_ifs with hd
      · exact (hA' ω hd.1.2).1.le
      · exact h1
    have h1 := hLb.1.2 m hmF
    rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at h1
    have hJ := J_diff_C M huW (measurable_stop hmF) hℓbm (C := D') (ℓ1' := h) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    rw [integral_indicator hD'm, setIntegral_rv_condExp S hh hCm huW hD'S hhS hℓbS] at hJ
    refine null_of_pos_setIntegral_nonpos hD'm
      (integrable_ind_diff huW hqI hhm hℓbm).integrableOn ?_ (by linarith)
    filter_upwards [hqC, hble] with ω hq hb hω
    have hlt : h ω < ℓb ω := hω.2
    have hb1 : ℓb ω ≤ l1 := (hA' ω hω.1.2).2.1 ▸ hb
    have hh1 : h ω ≤ l1 := hlt.le.trans hb1
    rw [ind_sub, hub, hub, hul _ hh1, hul _ hb1]
    have key := lowpost (hq hω.1.1) hδ'0.le (sub_nonneg.2 (good_le M.hv hlt.le)) (hC1 _ _)
      (show M.v.bad (ℓb ω) - M.v.bad (h ω) ≤ -mg by have := hgap _ _ hlt; linarith) hmg hδ'key
    nlinarith
  -- the continuation response to `φ`
  have hρ : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have hℓ'S : Measurable[SgC S h C] ℓ' := fullRevL_meas hℓ'F
  have hℓ'm : Measurable ℓ' := measurable_stop hℓ'F
  have hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  -- Step 3: the principal's comparison on `R ∩ {ℓ_b = h}`
  set D : Set Ω := R ∩ {ω | ℓb ω = h ω} with hDdef
  have hDS : MeasurableSet[SgC S h C] D := by
    refine hRS.inter ?_
    have e : {ω | ℓb ω = h ω} = {ω | ℓb ω ≤ h ω} ∩ {ω | h ω ≤ ℓb ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓbS hhS).inter (measurableSet_le hhS hℓbS)
  have hDm : MeasurableSet D := hSgm _ hDS
  set D2 : Set Ω := D ∩ {ω | h ω < ℓ' ω} with hD2def
  have hD2S : MeasurableSet[SgC S h C] D2 := hDS.inter (measurableSet_lt hhS hℓ'S)
  have hD2m : MeasurableSet D2 := hSgm _ hD2S
  have hD20 : M.P D2 = 0 := by
    have h1 := hW F u hu R hR
    have eD : R ∩ stopEvent S (sandbox ℓbar) h F u = D := rfl
    rw [eD] at h1
    have hDb : MeasurableSet[stopSigma F.F ℓb] D :=
      fullRevL_mem_stopSigma hDS hℓbF fun ω hω => le_of_eq hω.2.symm
    have L1 : ∫ ω in D, princRV M F.F ℓb ω ∂M.P = ∫ ω in D, rv M M.v h ω ∂M.P := by
      unfold princRV
      rw [setIntegral_ind_belief M hℓbF hvW hDb]
      exact setIntegral_congr_fun hDm fun ω hω => by simp only [rv, show ℓb ω = h ω from hω.2]
    have hB2 : MeasurableSet[stopSigma F.F ℓ'] (D ∩ {ω | h ω ≤ ℓ' ω}) :=
      fullRevL_mem_stopSigma (hDS.inter (measurableSet_le hhS hℓ'S)) hℓ'F fun ω hω => hω.2
    have hB2ae : (D ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] D := by
      filter_upwards [hℓ'h] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in D, princRV M F.F ℓ' ω ∂M.P = ∫ ω in D, rv M M.v ℓ' ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    have hdiff : 0 ≤ ∫ ω in D, (rv M M.v ℓ' ω - rv M M.v h ω) ∂M.P := by
      rw [integral_sub (integrable_rv M hvW hℓ'm).integrableOn (integrable_rv M hvW hhm).integrableOn]
      linarith
    rw [setIntegral_rv_condExp S hh hCm hvW hDS hℓ'S hhS] at hdiff
    set f : Ω → ℝ := fun ω => M.v.ind (q ω) (ℓ' ω) - M.v.ind (q ω) (h ω) with hfdef
    have hfI : Integrable f M.P := integrable_ind_diff hvW hqI hℓ'm hhm
    have hYc : ∀ᵐ ω ∂M.P, ω ∈ D → ω ∈ C := by
      rw [measure_eq_zero_iff_ae_notMem] at hY0
      filter_upwards [hY0] with ω h1 h2
      by_contra hc; exact h1 ⟨⟨h2.1, hc⟩, h2.2⟩
    have hfle : ∀ᵐ ω ∂M.P, ω ∈ D → f ω ≤ 0 := by
      filter_upwards [hYc, hqC, hℓ'h] with ω h1 h2 h3 hω
      rcases eq_or_lt_of_le h3 with he | hlt
      · simp only [hfdef, he, sub_self, le_refl]
      · simp only [hfdef]; rw [ind_sub]
        exact (lowpost (h2 (h1 hω)) hδ'0.le (sub_nonneg.2 (good_le M.hv hlt.le)) (hC1 _ _)
          (show M.v.bad (ℓ' ω) - M.v.bad (h ω) ≤ -mg by have := hgap _ _ hlt; linarith)
          hmg hδ'key).le
    refine null_of_pos_setIntegral_nonpos (f := fun ω => -f ω) hD2m hfI.neg.integrableOn ?_ ?_
    · filter_upwards [hYc, hqC] with ω h1 h2 hω
      have hlt : h ω < ℓ' ω := hω.2
      show 0 < -f ω
      simp only [hfdef]; rw [ind_sub]
      have := lowpost (h2 (h1 hω.1)) hδ'0.le (sub_nonneg.2 (good_le M.hv hlt.le)) (hC1 _ _)
        (show M.v.bad (ℓ' ω) - M.v.bad (h ω) ≤ -mg by have := hgap _ _ hlt; linarith) hmg hδ'key
      linarith
    · have hmono : ∫ ω in D2, -f ω ∂M.P ≤ ∫ ω in D, -f ω ∂M.P := by
        refine setIntegral_mono_set hfI.neg.integrableOn ?_ (ae_of_all _ fun ω hω => hω.1)
        rw [EventuallyLE, ae_restrict_iff' hDm]
        filter_upwards [hfle] with ω h1 h2
        simp only [Pi.zero_apply]; linarith [h1 h2]
      have : ∫ ω in D, -f ω ∂M.P = -∫ ω in D, f ω ∂M.P := integral_neg _
      linarith
  -- Step 4: on `X`, the agent facing `φ` stops at `h`
  have hXeq : ∀ᵐ ω ∂M.P, ω ∈ X → ℓ' ω = h ω := by
    rw [measure_eq_zero_iff_ae_notMem] at hD'0 hD20
    filter_upwards [hD'0, hD20, hbge, hℓ'h] with ω h1 h2 h3 h4 hω
    have hR' := hXR ω hω
    have hmin : min (h ω) (ℓbar ω) = h ω := min_eq_left (show h ω < ℓbar ω from hR').le
    rw [hmin] at h3
    have hbe : ℓb ω = h ω := le_antisymm (not_lt.1 fun hc => h1 ⟨hω, hc⟩) h3
    exact le_antisymm (not_lt.1 fun hc => h2 ⟨⟨hR', hbe⟩, hc⟩) h4
  -- Step 5: the transfer of the deviation is not `-∞`
  have hmeasF : ∀ ℓ'', IsStopLevel F.F ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
    fun ℓ'' h' => phi_stop_measurable hφ.2.1 F h'
  have hΨ : eExp M.P (fun ω => -φ (ℓ' ω) ω) ≠ ⊥ := by
    intro hbot
    have hobj : agentObj S F u φ ℓ' = ⊥ := by
      rw [agentObj_eq F huW hℓ'F (hmeasF _ hℓ'F), hbot, EReal.add_bot]
    have hT : IsContOpt S F u φ h (fun _ => topL) := by
      refine ⟨isStopLevel_const F.F topL, ae_of_all _ fun ω => le_top' (h ω), fun ℓ'' h1 h2 => ?_⟩
      exact (hρ.1.2.2 ℓ'' h1 h2).trans (hobj ▸ bot_le)
    have h1 := hρ.2 _ hT
    apply hXpos
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1, hXeq] with ω ht he hω
    have := he hω
    have hlt : h ω < ℓbar ω := hXR ω hω
    have : ((ℓbar ω : L.Lvl) : ℝ) ≤ L.top := le_top' _
    have h2 : ((topL : L.Lvl) : ℝ) ≤ ((ℓ' ω : L.Lvl) : ℝ) := ht
    rw [he hω] at h2
    have h3 : ((h ω : L.Lvl) : ℝ) < ((ℓbar ω : L.Lvl) : ℝ) := hlt
    change L.top ≤ ((h ω : L.Lvl) : ℝ) at h2
    linarith
  -- Step 6: continuing to `s` on `X` is a profitable deviation
  set Z : Set Ω := X ∩ {ω | ℓ' ω = h ω} with hZdef
  have hZS : MeasurableSet[SgC S h C] Z := by
    refine hXS.inter ?_
    have e : {ω | ℓ' ω = h ω} = {ω | ℓ' ω ≤ h ω} ∩ {ω | h ω ≤ ℓ' ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓ'S hhS).inter (measurableSet_le hhS hℓ'S)
  have hZm : MeasurableSet Z := hSgm _ hZS
  have hZX : (Z : Set Ω) =ᵐ[M.P] X := by
    filter_upwards [hXeq] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 h2⟩⟩
  have hZh : MeasurableSet[stopSigma F.F h] Z := fullRevL_mem_stopSigma hZS hhF fun _ _ => le_rfl
  have hZl : MeasurableSet[stopSigma F.F ℓ'] Z :=
    fullRevL_mem_stopSigma hZS hℓ'F fun ω hω => le_of_eq hω.2.symm
  have hsZ : ∀ ω ∈ Z, h ω ≤ s ω := fun ω hω => by
    obtain ⟨hlt, e1, e2, -⟩ := hA' ω hω.1.2
    have : ℓbar ω < s ω := by rw [e1, e2]; exact hl12
    exact (hlt.trans this).le
  set P1 : Ω → L.Lvl := fun ω => if ω ∈ Z then s ω else ℓ' ω with hP1def
  have hP1F : IsStopLevel F.F P1 := isStopLevel_ite_mixed hhF hsF hℓ'F hZh hZl hsZ
  have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
    filter_upwards [hℓ'h] with ω h1
    simp only [hP1def]; split_ifs with hz
    · exact hsZ ω hz
    · exact h1
  have hopt := hρ.1.2.2 P1 hP1F hP1h
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓ'F (hmeasF _ hℓ'F)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ'' ω => -φ (ℓ'' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓ' : ℝ) : EReal) + eExp M.P (Φ ℓ') at hopt
  have eoff : Zᶜ.indicator (Φ P1) = Zᶜ.indicator (Φ ℓ') := by
    funext ω; by_cases h' : ω ∈ Zᶜ
    · simp only [indicator_of_mem h', Φ, hP1def, if_neg (show ω ∉ Z from h')]
    · simp only [indicator_of_notMem h']
  obtain ⟨b, hb⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨ Zᶜ hZm.compl)
    (eExp_negphi_ne_top_fin hfin hφ hninf ℓ' Zᶜ)
  set PZ : ℝ := M.P.real Z with hPZdef
  have hPZ : PZ = PX := by
    rw [hPZdef, hPXdef, measureReal_def, measureReal_def, measure_congr hZX]
  have hx1 : (((-n) * PZ : ℝ) : EReal) ≤ eExp M.P (Z.indicator (Φ P1)) := by
    have e := eExp_indicator_coe M.P (integrable_const (-n)) (X := fun _ => (((-n : ℝ)) : EReal))
      (ae_of_all _ fun _ => rfl) hZm
    rw [integral_indicator_const _ hZm, smul_eq_mul, mul_comm] at e
    rw [hPZdef, ← e]
    refine eExp_mono_ae M.P (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ Z
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ, hP1def, if_pos h']
      have := (hA' ω h'.1.2).2.2.2.2.1
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 this
    · rw [indicator_of_notMem h', indicator_of_notMem h']
  have hx2 : eExp M.P (Z.indicator (Φ ℓ')) ≤ (((n * PZ : ℝ)) : EReal) := by
    have e := eExp_indicator_coe M.P (integrable_const n) (X := fun _ => ((n : ℝ) : EReal))
      (ae_of_all _ fun _ => rfl) hZm
    rw [integral_indicator_const _ hZm, smul_eq_mul, mul_comm] at e
    rw [hPZdef, ← e]
    refine eExp_mono_ae M.P (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ Z
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ]
      rw [show ℓ' ω = h ω from h'.2]
      have := (hA' ω h'.1.2).2.2.2.2.2
      have h2 := EReal.neg_le_neg_iff.2 this
      rwa [← EReal.coe_neg, neg_neg] at h2
    · rw [indicator_of_notMem h', indicator_of_notMem h']
  rw [eExp_split M.P (Φ P1) hZm, eExp_split M.P (Φ ℓ') hZm, eoff, hb] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((((-n) * PZ : ℝ) : EReal) + (b : EReal)) ≤
      ((J M u ℓ' : ℝ) : EReal) + ((((n * PZ : ℝ)) : EReal) + (b : EReal)) :=
    (add_le_add le_rfl (add_le_add hx1 le_rfl)).trans (hopt.trans (add_le_add le_rfl (add_le_add hx2 le_rfl)))
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJd := J_diff_C M huW (measurable_stop hP1F) hℓ'm (C := Z) (ℓ1' := s) (ℓ2' := h)
    (ae_of_all _ fun ω hz => by simp only [hP1def, if_neg hz])
    (ae_of_all _ fun ω hz => by simp only [hP1def, if_pos hz])
    (ae_of_all _ fun ω hz => hz.2)
  -- lower bound on the gain
  have hIg : Integrable (fun ω => rv M u s ω - rv M u h ω) M.P :=
    (integrable_rv M huW hsm).sub (integrable_rv M huW hhm)
  have hlow : ∀ ω ∈ Z, β * c2 * M.θ ω - C0 ≤ rv M u s ω - rv M u h ω := by
    intro ω hz
    obtain ⟨hlt, e1, e2, -⟩ := hA' ω hz.1.2
    have hh1 : h ω ≤ l1 := e1 ▸ hlt.le
    rcases theta_cases (M := M) ω with h0 | h1
    · rw [rv_zero u h0, rv_zero u h0, h0, hub, hub]
      have := hC0 (h ω) (s ω)
      linarith
    · rw [rv_one u h1, rv_one u h1, h1, e2]
      have := hus _ hh1
      linarith
  have hlowI : β * c2 * tX - C0 * PZ ≤ ∫ ω in Z, (rv M u s ω - rv M u h ω) ∂M.P := by
    have h1 := setIntegral_mono_on (f := fun ω => β * c2 * M.θ ω - C0)
      ((hθI.const_mul (β * c2)).sub (integrable_const C0)).integrableOn
      hIg.integrableOn hZm (fun ω hz => hlow ω hz)
    have e1 : ∫ ω in Z, (β * c2 * M.θ ω - C0) ∂M.P =
        β * c2 * ∫ ω in Z, M.θ ω ∂M.P - C0 * PZ := by
      rw [integral_sub (hθI.const_mul _).integrableOn (integrable_const _).integrableOn,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm C0]
    have e2 : ∫ ω in Z, M.θ ω ∂M.P = tX := setIntegral_congr_set hZX
    rw [e1, e2] at h1
    exact h1
  rw [integral_indicator hZm] at hJd
  rw [hPZ] at hopt2 hlowI
  nlinarith

lemma good_gap' (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : L.Lvl, a < b → m ≤ v.good b - v.good a := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set T : Finset (L.Lvl × L.Lvl) := Finset.univ.filter (fun p => p.1 < p.2)
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := T.exists_min_image (fun p => v.good p.2 - v.good p.1) hT
    have hp' : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨v.good p.2 - v.good p.1, sub_pos.2 (good_lt hv hp'), fun a b hab => hmin (a, b) ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩⟩ hT⟩

/-- For a finite technology space, a small enough bad-state weight `γ` makes every later level
strictly better at posterior `1 - γ`. -/
lemma exists_gamma (hfin : L.carrier.Finite) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 < 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ a b : L.Lvl, a < b → γ * (v.bad a - v.bad b) < (1 - γ) * (v.good b - v.good a) := by
  obtain ⟨mg, hmg, hgap⟩ := good_gap' hfin hv
  obtain ⟨C0', hC0'⟩ := exists_bound _ (contW_of_principal L hv).2
  have hC0n : 0 ≤ C0' := (abs_nonneg _).trans (hC0' (Classical.arbitrary L.Lvl))
  have hC0 : ∀ a b : L.Lvl, v.bad a - v.bad b ≤ 2 * C0' := fun a b => by
    have := hC0' a; have := hC0' b; rw [abs_le] at *; linarith
  refine ⟨mg / (2 * (2 * C0' + mg)), by positivity, ?_, fun γ hγ hγ0 a b hab => ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have hγ2 : γ ≤ 1 / 2 := hγ0.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have h1 : γ * (v.bad a - v.bad b) ≤ γ * (2 * C0') := mul_le_mul_of_nonneg_left (hC0 a b) hγ.le
    have h2 : γ * (2 * C0') < mg / 2 := by
      have h3 : γ * (2 * (2 * C0' + mg)) ≤ mg := by
        rwa [le_div_iff₀ (by positivity)] at hγ0
      nlinarith
    have h4 : (1 - γ) * mg ≤ (1 - γ) * (v.good b - v.good a) :=
      mul_le_mul_of_nonneg_left (hgap a b hab) (by linarith)
    nlinarith

/-- **Lemma 9 (pathwise), finite technology space.** If `φ` weakly conditionally dominates the
sandbox on the stopping event at `h`, then `φ_s = +∞` a.s. on `{h < ℓ̄ < s}` for every `G`-stopping
level `s`. -/
theorem cond_stop_limit {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {s : Ω → L.Lvl} (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ := hℓbar.1.1
  by_contra hcon
  set B : Set Ω := {ω | h ω < ℓbar ω ∧ ℓbar ω < s ω ∧ φ (s ω) ω ≠ ⊤}
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, _root_.not_imp] at hω
    exact hω
  have hGle : S.G topL ≤ m0 := S.G.le topL
  have hθI := theta_integrable (M := M)
  set μ : Ω → ℝ := M.P[M.θ | S.G topL]
  have hμm : Measurable[S.G topL] μ := stronglyMeasurable_condExp.measurable
  have hsetq : ∀ E : Set Ω, MeasurableSet[S.G topL] E →
      ∫ ω in E, (1 - M.θ ω) ∂M.P = ∫ ω in E, (1 - μ ω) ∂M.P := by
    intro E hE
    rw [integral_sub (integrable_const _) hθI.integrableOn,
      integral_sub (integrable_const _) integrable_condExp.integrableOn,
      setIntegral_condExp hGle hθI hE]
  have hq1 : ∀ᵐ ω ∂M.P, μ ω < 1 := by
    set E : Set Ω := {ω | 1 ≤ μ ω}
    have hE : MeasurableSet[S.G topL] E := measurableSet_le measurable_const hμm
    by_contra hc
    have hEpos : M.P E ≠ 0 := by
      intro h0; apply hc; rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h0
      simp only [mem_setOf_eq, not_lt] at hω ⊢; exact hω
    have h1 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hE) hEpos
    have hle : ∫ ω in E, (1 - μ ω) ∂M.P ≤ 0 :=
      setIntegral_nonpos (hGle _ hE) (fun ω hω => by simp only [E, mem_setOf_eq] at hω; linarith)
    have hge : 0 < ∫ ω in E, (1 - M.θ ω) ∂M.P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun ω => sub_nonneg.2 (θ_le_one M ω)) ((integrable_const 1).sub hθI).integrableOn]
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 h1) (measure_mono fun ω hω => ⟨?_, hω.1⟩)
      have : M.θ ω = 0 := hω.2
      simp [Function.mem_support, this]
    rw [hsetq E hE] at hge
    linarith
  obtain ⟨γ0, hγ0, hγ01, hγs⟩ := exists_gamma hfin M.hv
  set γk : ℕ → ℝ := fun k => γ0 / ((k : ℝ) + 1) with hγkdef
  have hγk0 : ∀ k, 0 < γk k := fun k => by positivity
  have hγk1 : ∀ k, γk k ≤ γ0 := fun k => by
    rw [hγkdef]; exact div_le_self hγ0.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hτG := measurable_stop_G hτ
  have hhG := measurable_stop_G hh
  have hsG := measurable_stop_G hs
  have hφs := phi_stop_meas_G hφ.2.1 hs
  have hφh := phi_stop_meas_G hφ.2.1 hh
  set A : ℕ × L.Lvl × L.Lvl → Set Ω := fun t => B ∩ {ω | ℓbar ω = t.2.1} ∩ {ω | s ω = t.2.2} ∩
    {ω | φ (s ω) ω ≤ (((t.1 : ℝ)) : EReal)} ∩ {ω | ((-(t.1 : ℝ) : ℝ) : EReal) ≤ φ (h ω) ω} ∩
    {ω | μ ω ≤ 1 - γk t.1}
  have hAG : ∀ t, MeasurableSet[S.G topL] (A t) := by
    intro t
    refine (((((((measurableSet_lt hhG hτG).inter ((measurableSet_lt hτG hsG).inter
      (hφs (measurableSet_singleton ⊤).compl))).inter (hτG (measurableSet_singleton _))).inter
      (hsG (measurableSet_singleton _))).inter (measurableSet_le hφs measurable_const)).inter
      (measurableSet_le measurable_const hφh)).inter (measurableSet_le hμm measurable_const))
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ t, ω ∈ A t := by
    filter_upwards [hq1, hninf s hs, hninf h hh] with ω hq hsb hhb hB
    obtain ⟨h1, h2, hst⟩ := hB
    set a := (φ (s ω) ω).toReal
    set t := (φ (h ω) ω).toReal
    obtain ⟨k, hk⟩ := exists_nat_ge (|a| + |t| + γ0 / (1 - μ ω))
    have h1q : 0 < 1 - μ ω := by linarith
    have hdq : 0 ≤ γ0 / (1 - μ ω) := by positivity
    refine ⟨(k, ℓbar ω, s ω), ⟨⟨⟨⟨⟨⟨h1, h2, hst⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · show φ (s ω) ω ≤ (((k : ℝ)) : EReal)
      refine (EReal.le_coe_toReal hst).trans ?_
      rw [EReal.coe_le_coe_iff]; linarith [le_abs_self a, abs_nonneg t]
    · show ((-(k : ℝ) : ℝ) : EReal) ≤ φ (h ω) ω
      by_cases ht : φ (h ω) ω = ⊤
      · rw [ht]; exact le_top
      · by_cases hb : φ (h ω) ω = ⊥
        · exact absurd hb hhb
        · rw [← EReal.coe_toReal ht hb, EReal.coe_le_coe_iff]
          linarith [neg_abs_le t, abs_nonneg a]
    · show μ ω ≤ 1 - γk k
      have hk1 : γ0 / (1 - μ ω) ≤ k := by linarith [abs_nonneg a, abs_nonneg t]
      rw [div_le_iff₀ h1q] at hk1
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : γk k ≤ 1 - μ ω := by
        rw [hγkdef, div_le_iff₀ hk0]; nlinarith
      linarith
  have hex : ∃ t, M.P (A t) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hBpos
    have hU : M.P (⋃ t, A t) = 0 := measure_iUnion_null hall
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hAsub) hU)
    by_cases h' : ∃ t, ω ∈ A t
    · exact Or.inr (mem_iUnion.2 h')
    · exact Or.inl fun h'' => h' (h'' hω)
  obtain ⟨⟨k, l1, l2⟩, hk⟩ := hex
  obtain ⟨ω0, hω0⟩ := nonempty_of_measure_ne_zero hk
  have hl12 : l1 < l2 := by
    obtain ⟨⟨⟨⟨⟨⟨_, h2, _⟩, e1⟩, e2⟩, _⟩, _⟩, _⟩ := hω0
    have e1' : ℓbar ω0 = l1 := e1
    have e2' : s ω0 = l2 := e2
    rw [← e1', ← e2']; exact h2
  have hAθ : 0 < ∫ ω in A (k, l1, l2), M.θ ω ∂M.P := by
    have hgood := pos_good (S := S) hp0 (Gtop_le_top' S _ (hAG _)) hk
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω => θ_nonneg M ω)
      hθI.integrableOn]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hgood) (measure_mono fun ω hω => ⟨?_, hω.1⟩)
    have : M.θ ω = 1 := hω.2
    simp [Function.mem_support, this]
  refine cond_stop_core hℓbar huniq hfin hφ hwp hninf hh hW hs (hγk0 k)
    (lt_of_le_of_lt (hγk1 k) hγ01) (hγs _ (hγk0 k) (hγk1 k)) hl12 (n := (k : ℝ)) (Nat.cast_nonneg k)
    (hAG _) hAθ ?_
  intro ω hω
  obtain ⟨⟨⟨⟨⟨⟨h1, _, _⟩, e1⟩, e2⟩, h3⟩, h4⟩, h5⟩ := hω
  exact ⟨h1, e1, e2, h5, h3, h4⟩

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- The posterior `P(θ = 1 | G_L)`. -/
noncomputable abbrev postL (S : Setting M L) : Ω → ℝ := M.P[M.θ | S.G ⟨L.top, top_mem L⟩]

lemma postL_meas (S : Setting M L) : Measurable (postL S) :=
  (stronglyMeasurable_condExp.measurable).mono (S.G.le _) le_rfl

/-- The signal cell of the stopping adversary. -/
abbrev stopC (S : Setting M L) (ξ : Ω → ℝ) (γ δ : ℝ) : Set Ω := sigC M (postL S) ξ γ (γ * δ)

lemma stopC_meas (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ) (γ δ : ℝ) :
    MeasurableSet (stopC S ξ γ δ) := sigC_meas (postL_meas S) hξ γ (γ * δ)

open Classical in
/-- **The stopping adversary.** Suppose `φ` weakly conditionally dominates the sandbox on the
stopping event at `h`. An agent who learns `G_L` and the signal cell `C` at `h` and whose
preference prefers continuing at posterior `≥ 1 - γ` and stopping at posterior `≤ δ` (below `l1`)
stops at `h` facing `φ`, a.s. on `C ∩ A'` for every `G_L`-event `A' ⊆ {h < ℓ̄ ≤ l1}` on which
`P(θ = 1 | G_L) ≤ 1 - γ`. If `C ∩ A'` is not null, the agent's transfer is not `+∞`-penalized:
`E[-φ_{ℓ'}] ≠ -∞`. -/
theorem cond_stop_S3 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {ξ : Ω → ℝ} (hξm : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδv : ∀ a b : L.Lvl, a < b → ∀ q : ℝ, q ≤ δ →
      q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a) < 0)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {l1 : L.Lvl}
    (hU1 : ∀ a b : L.Lvl, a < b → ∀ q : ℝ, 1 - γ ≤ q →
      0 < q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a))
    (hU2 : ∀ a b : L.Lvl, a < b → b ≤ l1 → ∀ q : ℝ, q ≤ δ →
      q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a) < 0)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A')
    (hA' : ∀ ω ∈ A', h ω < ℓbar ω ∧ ℓbar ω ≤ l1 ∧ postL S ω ≤ 1 - γ) :
    (∀ᵐ ω ∂M.P, ω ∈ stopC S ξ γ δ ∩ A' →
      contLStar S (fullRevL S hfin hh (stopC_meas S hξm γ δ)) u φ h ω = h ω) ∧
    (M.P (stopC S ξ γ δ ∩ A') ≠ 0 →
      eExp M.P (fun ω => -φ (contLStar S (fullRevL S hfin hh (stopC_meas S hξm γ δ)) u φ h ω) ω)
        ≠ ⊥) := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have huW : ContW L u := contW_of_prefs L M.hv hu
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hθI := theta_integrable (M := M)
  set μ : Ω → ℝ := postL S with hμdef
  have hμm : Measurable[S.G topL] μ := stronglyMeasurable_condExp.measurable
  have hμI : Integrable μ M.P := integrable_condExp
  have hset : ∀ E, MeasurableSet[S.G topL] E → ∫ ω in E, M.θ ω ∂M.P = ∫ ω in E, μ ω ∂M.P :=
    fun E hE => (setIntegral_condExp hGm hθI hE).symm
  set p : ℝ := γ * δ with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    calc p = γ * δ := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ1.le hδ1 hδ0.le zero_le_one
      _ = 1 := one_mul 1
  have hpγ : p / γ = δ := by rw [hpdef]; field_simp
  set C : Set Ω := stopC S ξ γ δ with hCdef
  have hCm : MeasurableSet C := stopC_meas S hξm γ δ
  set F : Learning S := fullRevL S hfin hh hCm with hFdef
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hτF := hFG hτ
  have hSgm : SgC S h C ≤ m0 := SgC_le S hh hCm
  set q : Ω → ℝ := M.P[M.θ | SgC S h C] with hqdef
  have hqI : Integrable q M.P := integrable_condExp
  have hqC : ∀ᵐ ω ∂M.P, ω ∈ C → q ω ≤ δ := by
    have := post_q_C S hh hμm hμI hset hξm hmap hind hγ0 hp0 hp1
    filter_upwards [this] with ω h1 h2; rw [← hpγ]; exact h1 h2
  have hqCc : ∀ᵐ ω ∂M.P, ω ∉ C → 1 - γ ≤ q ω := post_q_Cc S hh hμm hμI hset hξm hγ0.le
  have hGS : ∀ {E : Set Ω}, MeasurableSet[S.G topL] E → MeasurableSet[SgC S h C] E :=
    fun hE => G_le_SgC S h C topL _ hE
  have hhS : Measurable[SgC S h C] h := Gstop_SgC hh
  have hτS : Measurable[SgC S h C] ℓbar := Gstop_SgC hτ
  set X : Set Ω := C ∩ A' with hXdef
  have hXS : MeasurableSet[SgC S h C] X := (C_SgC S h C).inter (hGS hA'G)
  have hXm : MeasurableSet X := hSgm _ hXS
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hRS : MeasurableSet[SgC S h C] R := hGS hRG
  have hXR : ∀ ω ∈ X, ω ∈ R := fun ω hω => (hA' ω hω.2).1
  -- the sandbox agent
  have hsb := sandbox_inPhi_v2 hτ
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar (hsb.2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hℓbS : Measurable[SgC S h C] ℓb := fullRevL_meas hℓbF
  have hℓbm : Measurable ℓb := measurable_stop hℓbF
  have hble := sb_le hτ F hu
  have hbge : ∀ᵐ ω ∂M.P, min (h ω) (ℓbar ω) ≤ ℓb ω := by
    refine sb_ge_gen hℓbar huniq hfin F hu (isStopLevel_min hh hτ) (fun ω => min_le_right _ _) ?_
    have e : (fun ω => min (ℓb ω) (min (h ω) (ℓbar ω))) =
        fun ω => min (min (ℓb ω) (h ω)) (ℓbar ω) := funext fun ω => (min_assoc _ _ _).symm
    rw [e]; exact isStopLevel_min (fullRevL_min_G hℓbF) hτ
  have hτm := measurable_stop hτ
  have hhm := measurable_stop hh
  -- Step 1
  set Y : Set Ω := R ∩ Cᶜ ∩ {ω | ℓb ω = h ω} with hYdef
  have hYS : MeasurableSet[SgC S h C] Y := by
    refine (hRS.inter (C_SgC S h C).compl).inter ?_
    have e : {ω | ℓb ω = h ω} = {ω | ℓb ω ≤ h ω} ∩ {ω | h ω ≤ ℓb ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓbS hhS).inter (measurableSet_le hhS hℓbS)
  have hYm : MeasurableSet Y := hSgm _ hYS
  have hY0 : M.P Y = 0 := by
    have hYb : MeasurableSet[stopSigma F.F ℓb] Y :=
      fullRevL_mem_stopSigma hYS hℓbF fun ω hω => le_of_eq hω.2.symm
    set m : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓb ω with hmdef
    have hmF : IsStopLevel F.F m := isStopLevel_piece2 hℓbF hτF hYb fun ω hω => by
      rw [show ℓb ω = h ω from hω.2]; exact (show h ω < ℓbar ω from hω.1.1).le
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hmdef]; split_ifs
      · exact le_rfl
      · exact h1
    have h1 := hLb.1.2 m hmF
    rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at h1
    have hJ := J_diff_C M huW (measurable_stop hmF) hℓbm (C := Y) (ℓ1' := ℓbar) (ℓ2' := h)
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
      (ae_of_all _ fun ω hω => hω.2)
    rw [integral_indicator hYm, setIntegral_rv_condExp S hh hCm huW hYS hτS hhS] at hJ
    refine null_of_pos_setIntegral_nonpos hYm
      (integrable_ind_diff huW hqI hτm hhm).integrableOn ?_ (by linarith)
    filter_upwards [hqCc] with ω hq hω
    rw [ind_sub]
    exact hU1 _ _ hω.1.1 _ (hq hω.1.2)
  -- Step 2
  set D' : Set Ω := X ∩ {ω | h ω < ℓb ω} with hD'def
  have hD'S : MeasurableSet[SgC S h C] D' := hXS.inter (measurableSet_lt hhS hℓbS)
  have hD'm : MeasurableSet D' := hSgm _ hD'S
  have hD'0 : M.P D' = 0 := by
    have hWh : MeasurableSet[stopSigma F.F h] D' := fullRevL_mem_stopSigma hD'S hhF fun _ _ => le_rfl
    have hWb : MeasurableSet[stopSigma F.F ℓb] D' :=
      fullRevL_mem_stopSigma hD'S hℓbF fun ω hω => (show h ω < ℓb ω from hω.2).le
    set m : Ω → L.Lvl := fun ω => if ω ∈ D' then h ω else ℓb ω with hmdef
    have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hhF hℓbF hWh hWb fun _ _ => le_rfl
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hmdef]; split_ifs with hd
      · exact (hA' ω hd.1.2).1.le
      · exact h1
    have h1 := hLb.1.2 m hmF
    rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at h1
    have hJ := J_diff_C M huW (measurable_stop hmF) hℓbm (C := D') (ℓ1' := h) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
      (ae_of_all _ fun _ _ => rfl)
    rw [integral_indicator hD'm, setIntegral_rv_condExp S hh hCm huW hD'S hhS hℓbS] at hJ
    refine null_of_pos_setIntegral_nonpos hD'm
      (integrable_ind_diff huW hqI hhm hℓbm).integrableOn ?_ (by linarith)
    filter_upwards [hqC, hble] with ω hq hb hω
    have hlt : h ω < ℓb ω := hω.2
    have hb1 : ℓb ω ≤ l1 := hb.trans (hA' ω hω.1.2).2.1
    rw [ind_sub]
    have key := hU2 _ _ hlt hb1 _ (hq hω.1.1)
    nlinarith
  -- the continuation response to `φ`
  have hρ : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have hℓ'S : Measurable[SgC S h C] ℓ' := fullRevL_meas hℓ'F
  have hℓ'm : Measurable ℓ' := measurable_stop hℓ'F
  have hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  -- Step 3
  set D : Set Ω := R ∩ {ω | ℓb ω = h ω} with hDdef
  have hDS : MeasurableSet[SgC S h C] D := by
    refine hRS.inter ?_
    have e : {ω | ℓb ω = h ω} = {ω | ℓb ω ≤ h ω} ∩ {ω | h ω ≤ ℓb ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓbS hhS).inter (measurableSet_le hhS hℓbS)
  have hDm : MeasurableSet D := hSgm _ hDS
  set D2 : Set Ω := D ∩ {ω | h ω < ℓ' ω} with hD2def
  have hD2S : MeasurableSet[SgC S h C] D2 := hDS.inter (measurableSet_lt hhS hℓ'S)
  have hD2m : MeasurableSet D2 := hSgm _ hD2S
  have hD20 : M.P D2 = 0 := by
    have h1 := hW F u hu R hR
    have eD : R ∩ stopEvent S (sandbox ℓbar) h F u = D := rfl
    rw [eD] at h1
    have hDb : MeasurableSet[stopSigma F.F ℓb] D :=
      fullRevL_mem_stopSigma hDS hℓbF fun ω hω => le_of_eq hω.2.symm
    have L1 : ∫ ω in D, princRV M F.F ℓb ω ∂M.P = ∫ ω in D, rv M M.v h ω ∂M.P := by
      unfold princRV
      rw [setIntegral_ind_belief M hℓbF hvW hDb]
      exact setIntegral_congr_fun hDm fun ω hω => by simp only [rv, show ℓb ω = h ω from hω.2]
    have hB2 : MeasurableSet[stopSigma F.F ℓ'] (D ∩ {ω | h ω ≤ ℓ' ω}) :=
      fullRevL_mem_stopSigma (hDS.inter (measurableSet_le hhS hℓ'S)) hℓ'F fun ω hω => hω.2
    have hB2ae : (D ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] D := by
      filter_upwards [hℓ'h] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in D, princRV M F.F ℓ' ω ∂M.P = ∫ ω in D, rv M M.v ℓ' ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    have hdiff : 0 ≤ ∫ ω in D, (rv M M.v ℓ' ω - rv M M.v h ω) ∂M.P := by
      rw [integral_sub (integrable_rv M hvW hℓ'm).integrableOn (integrable_rv M hvW hhm).integrableOn]
      linarith
    rw [setIntegral_rv_condExp S hh hCm hvW hDS hℓ'S hhS] at hdiff
    set f : Ω → ℝ := fun ω => M.v.ind (q ω) (ℓ' ω) - M.v.ind (q ω) (h ω) with hfdef
    have hfI : Integrable f M.P := integrable_ind_diff hvW hqI hℓ'm hhm
    have hYc : ∀ᵐ ω ∂M.P, ω ∈ D → ω ∈ C := by
      rw [measure_eq_zero_iff_ae_notMem] at hY0
      filter_upwards [hY0] with ω h1 h2
      by_contra hc; exact h1 ⟨⟨h2.1, hc⟩, h2.2⟩
    have hfle : ∀ᵐ ω ∂M.P, ω ∈ D → f ω ≤ 0 := by
      filter_upwards [hYc, hqC, hℓ'h] with ω h1 h2 h3 hω
      rcases eq_or_lt_of_le h3 with he | hlt
      · simp only [hfdef, he, sub_self, le_refl]
      · simp only [hfdef]; rw [ind_sub]
        exact (hδv _ _ hlt _ (h2 (h1 hω))).le
    refine null_of_pos_setIntegral_nonpos (f := fun ω => -f ω) hD2m hfI.neg.integrableOn ?_ ?_
    · filter_upwards [hYc, hqC] with ω h1 h2 hω
      have hlt : h ω < ℓ' ω := hω.2
      show 0 < -f ω
      simp only [hfdef]; rw [ind_sub]
      have := hδv _ _ hlt _ (h2 (h1 hω.1))
      linarith
    · have hmono : ∫ ω in D2, -f ω ∂M.P ≤ ∫ ω in D, -f ω ∂M.P := by
        refine setIntegral_mono_set hfI.neg.integrableOn ?_ (ae_of_all _ fun ω hω => hω.1)
        rw [EventuallyLE, ae_restrict_iff' hDm]
        filter_upwards [hfle] with ω h1 h2
        simp only [Pi.zero_apply]; linarith [h1 h2]
      have : ∫ ω in D, -f ω ∂M.P = -∫ ω in D, f ω ∂M.P := integral_neg _
      linarith
  -- Step 4
  have hXeq : ∀ᵐ ω ∂M.P, ω ∈ X → ℓ' ω = h ω := by
    rw [measure_eq_zero_iff_ae_notMem] at hD'0 hD20
    filter_upwards [hD'0, hD20, hbge, hℓ'h] with ω h1 h2 h3 h4 hω
    have hR' := hXR ω hω
    have hmin : min (h ω) (ℓbar ω) = h ω := min_eq_left (show h ω < ℓbar ω from hR').le
    rw [hmin] at h3
    have hbe : ℓb ω = h ω := le_antisymm (not_lt.1 fun hc => h1 ⟨hω, hc⟩) h3
    exact le_antisymm (not_lt.1 fun hc => h2 ⟨⟨hR', hbe⟩, hc⟩) h4
  refine ⟨hXeq, fun hXpos => ?_⟩
  -- Step 5
  have hmeasF : ∀ ℓ'', IsStopLevel F.F ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
    fun ℓ'' h' => phi_stop_measurable hφ.2.1 F h'
  intro hbot
  have hobj : agentObj S F u φ ℓ' = ⊥ := by
    rw [agentObj_eq F huW hℓ'F (hmeasF _ hℓ'F)]
    change ((J M u ℓ' : ℝ) : EReal) + eExp M.P (fun ω => -φ (ℓ' ω) ω) = ⊥
    rw [hbot, EReal.add_bot]
  have hT : IsContOpt S F u φ h (fun _ => topL) := by
    refine ⟨isStopLevel_const F.F topL, ae_of_all _ fun ω => le_top' (h ω), fun ℓ'' h1 h2 => ?_⟩
    exact (hρ.1.2.2 ℓ'' h1 h2).trans (hobj ▸ bot_le)
  have h1 := hρ.2 _ hT
  apply hXpos
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1, hXeq] with ω ht he hω
  have hlt : h ω < ℓbar ω := hXR ω hω
  have : ((ℓbar ω : L.Lvl) : ℝ) ≤ L.top := le_top' _
  have h2 : ((topL : L.Lvl) : ℝ) ≤ ((ℓ' ω : L.Lvl) : ℝ) := ht
  rw [he hω] at h2
  have h3 : ((h ω : L.Lvl) : ℝ) < ((ℓbar ω : L.Lvl) : ℝ) := hlt
  change L.top ≤ ((h ω : L.Lvl) : ℝ) at h2
  linarith

/-- `ε v` is an admissible agent preference. -/
lemma scaled_mem {ε : ℝ} (hε : 0 < ε) : M.v.comp (fun y => ε * y) ∈ AgentPrefs M.v := by
  refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hε, ⟨convex_univ, ?_⟩, rfl⟩
  intro x _ y _ a b _ _ _
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

open Classical in
/-- **Option at `h` upon stopping (core).** Suppose `φ` weakly conditionally dominates the sandbox
on the stopping event at `h`. Then no level `l2 ∈ (h, ℓ̄]` can be cheaper than `h` by a margin `d`
on a non-null `G_L`-event `A'` on which `P(θ = 1 | G_L) ≤ 1 - γ`. -/
theorem cond_stop_opt_core {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγs : ∀ a b : L.Lvl, a < b → γ * (M.v.bad a - M.v.bad b) < (1 - γ) * (M.v.good b - M.v.good a))
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'pos : M.P A' ≠ 0)
    {l2 : L.Lvl} {r d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', h ω < l2 ∧ l2 ≤ ℓbar ω ∧ postL S ω ≤ 1 - γ ∧ φ l2 ω ≤ (r : EReal) ∧
      ((r + d : ℝ) : EReal) ≤ φ (h ω) ω) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hvW := contW_of_principal L M.hv
  have hGm : S.G topL ≤ m0 := S.G.le topL
  have hA'm : MeasurableSet A' := hGm _ hA'G
  have hθI := theta_integrable (M := M)
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  obtain ⟨C0', hC0'⟩ := exists_bound _ hvW.2
  set C1 : ℝ := 2 * C1' + 1
  set C0 : ℝ := 2 * C0' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC0 : ∀ a b : L.Lvl, M.v.bad a - M.v.bad b ≤ C0 := fun a b => by
    have := hC0' a; have := hC0' b; rw [abs_le] at *; simp only [C0]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  have hC0pos : 0 < C0 := by have := (abs_nonneg _).trans (hC0' topL); simp only [C0]; linarith
  obtain ⟨mg, hmg, hgap⟩ := bad_gap hfin M.hv
  set δ' : ℝ := mg / (2 * (C1 + mg)) with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'key : δ' * (C1 + mg) < mg := by
    rw [hδ'def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ'def, div_le_one (by positivity)]; linarith
  have hδv : ∀ a b : L.Lvl, a < b → ∀ q : ℝ, q ≤ δ' →
      q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a) < 0 :=
    fun a b hab q hq => lowpost hq hδ'0.le (sub_nonneg.2 (good_le M.hv hab.le)) (hC1 _ _)
      (by have := hgap _ _ hab; linarith) hmg hδ'key
  -- the agent's preference `u = ε v`
  set ε : ℝ := d / (2 * C0) with hεdef
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C0 = d / 2 := by rw [hεdef]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := scaled_mem hεpos
  have huW : ContW L u := contW_of_prefs L M.hv hu
  have hug : ∀ x, u.good x = ε * M.v.good x := fun x => rfl
  have hub : ∀ x, u.bad x = ε * M.v.bad x := fun x => rfl
  have hU1 : ∀ a b : L.Lvl, a < b → ∀ q : ℝ, 1 - γ ≤ q →
      0 < q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a) := by
    intro a b hab q hq
    have e : q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a) =
        ε * (q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a)) := by
      rw [hug, hug, hub, hub]; ring
    rw [e]
    refine mul_pos hεpos (highpost hq hγ1.le le_rfl (sub_nonneg.2 (good_le M.hv hab.le))
      (sub_nonpos.2 (bad_le M.hv hab.le)) ?_)
    have := hγs _ _ hab; linarith
  have hU2 : ∀ a b : L.Lvl, a < b → b ≤ topL → ∀ q : ℝ, q ≤ δ' →
      q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a) < 0 := by
    intro a b hab _ q hq
    have e : q * (u.good b - u.good a) + (1 - q) * (u.bad b - u.bad a) =
        ε * (q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a)) := by
      rw [hug, hug, hub, hub]; ring
    rw [e]; exact mul_neg_of_pos_of_neg hεpos (hδv a b hab q hq)
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  have hA'' : ∀ ω ∈ A', h ω < ℓbar ω ∧ ℓbar ω ≤ topL ∧ postL S ω ≤ 1 - γ := fun ω hω =>
    ⟨(hA' ω hω).1.trans_le (hA' ω hω).2.1, le_top' _, (hA' ω hω).2.2.1⟩
  have hS3 := cond_stop_S3 hℓbar huniq hfin hφ hwp hh hW hξm hmap hind hγ0 hγ1 hδ'0 hδ'1 hδv hu
    hU1 hU2 hA'G hA''
  set C : Set Ω := stopC S ξ γ δ' with hCdef
  have hCm : MeasurableSet C := stopC_meas S hξm γ δ'
  set F : Learning S := fullRevL S hfin hh hCm with hFdef
  set X : Set Ω := C ∩ A' with hXdef
  have hSgm : SgC S h C ≤ m0 := SgC_le S hh hCm
  have hXS : MeasurableSet[SgC S h C] X := (C_SgC S h C).inter (G_le_SgC S h C topL _ hA'G)
  have hXm : MeasurableSet X := hSgm _ hXS
  have hXpos : M.P X ≠ 0 := by
    have h0 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hA'G) hA'pos
    refine fun hX => h0 (measure_mono_null (fun ω hω => ?_) hX)
    have h2 : M.θ ω = 0 := hω.2
    show ω ∈ sigC M (postL S) ξ γ (γ * δ') ∩ A'
    exact ⟨⟨(hA' ω hω.1).2.2.1, Or.inl h2⟩, hω.1⟩
  obtain ⟨hXeq, hΨ'⟩ := hS3
  have hΨ := hΨ' hXpos
  have hρ : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have hℓ'S : Measurable[SgC S h C] ℓ' := fullRevL_meas hℓ'F
  have hℓ'm : Measurable ℓ' := measurable_stop hℓ'F
  have hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  have hhS : Measurable[SgC S h C] h := Gstop_SgC hh
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hhm := measurable_stop hh
  have hmeasF : ∀ ℓ'', IsStopLevel F.F ℓ'' → Measurable (fun ω => φ (ℓ'' ω) ω) :=
    fun ℓ'' h' => phi_stop_measurable hφ.2.1 F h'
  -- the deviation to `l2` on `X`
  set Z : Set Ω := X ∩ {ω | ℓ' ω = h ω} with hZdef
  have hZS : MeasurableSet[SgC S h C] Z := by
    refine hXS.inter ?_
    have e : {ω | ℓ' ω = h ω} = {ω | ℓ' ω ≤ h ω} ∩ {ω | h ω ≤ ℓ' ω} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff]; exact le_antisymm_iff
    rw [e]; exact (measurableSet_le hℓ'S hhS).inter (measurableSet_le hhS hℓ'S)
  have hZm : MeasurableSet Z := hSgm _ hZS
  have hZX : (Z : Set Ω) =ᵐ[M.P] X := by
    filter_upwards [hXeq] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 h2⟩⟩
  have hZh : MeasurableSet[stopSigma F.F h] Z := fullRevL_mem_stopSigma hZS hhF fun _ _ => le_rfl
  have hZl : MeasurableSet[stopSigma F.F ℓ'] Z :=
    fullRevL_mem_stopSigma hZS hℓ'F fun ω hω => le_of_eq hω.2.symm
  have hsZ : ∀ ω ∈ Z, h ω ≤ l2 := fun ω hω => (hA' ω hω.1.2).1.le
  set P1 : Ω → L.Lvl := fun ω => if ω ∈ Z then l2 else ℓ' ω with hP1def
  have hP1F : IsStopLevel F.F P1 :=
    isStopLevel_ite_mixed hhF (isStopLevel_const F.F l2) hℓ'F hZh hZl hsZ
  have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
    filter_upwards [hℓ'h] with ω h1
    simp only [hP1def]; split_ifs with hz
    · exact hsZ ω hz
    · exact h1
  have hopt := hρ.1.2.2 P1 hP1F hP1h
  rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓ'F (hmeasF _ hℓ'F)] at hopt
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ'' ω => -φ (ℓ'' ω) ω
  change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
    ((J M u ℓ' : ℝ) : EReal) + eExp M.P (Φ ℓ') at hopt
  have eoff : Zᶜ.indicator (Φ P1) = Zᶜ.indicator (Φ ℓ') := by
    funext ω; by_cases h' : ω ∈ Zᶜ
    · simp only [indicator_of_mem h', Φ, hP1def, if_neg (show ω ∉ Z from h')]
    · simp only [indicator_of_notMem h']
  obtain ⟨b, hb⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨ Zᶜ hZm.compl)
    (eExp_negphi_ne_top_fin hfin hφ hninf ℓ' Zᶜ)
  set PZ : ℝ := M.P.real Z with hPZdef
  have hPZ : 0 < PZ := by
    rw [hPZdef, measureReal_def, measure_congr hZX]
    exact ENNReal.toReal_pos hXpos (measure_ne_top _ _)
  have hx1 : (((-r) * PZ : ℝ) : EReal) ≤ eExp M.P (Z.indicator (Φ P1)) := by
    have e := eExp_indicator_coe M.P (integrable_const (-r)) (X := fun _ => (((-r : ℝ)) : EReal))
      (ae_of_all _ fun _ => rfl) hZm
    rw [integral_indicator_const _ hZm, smul_eq_mul, mul_comm] at e
    rw [hPZdef, ← e]
    refine eExp_mono_ae M.P (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ Z
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ, hP1def, if_pos h']
      have := (hA' ω h'.1.2).2.2.2.1
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 this
    · rw [indicator_of_notMem h', indicator_of_notMem h']
  have hx2 : eExp M.P (Z.indicator (Φ ℓ')) ≤ (((-(r + d)) * PZ : ℝ) : EReal) := by
    have e := eExp_indicator_coe M.P (integrable_const (-(r + d)))
      (X := fun _ => (((-(r + d) : ℝ)) : EReal)) (ae_of_all _ fun _ => rfl) hZm
    rw [integral_indicator_const _ hZm, smul_eq_mul, mul_comm] at e
    rw [hPZdef, ← e]
    refine eExp_mono_ae M.P (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ Z
    · rw [indicator_of_mem h', indicator_of_mem h']
      simp only [Φ]
      rw [show ℓ' ω = h ω from h'.2]
      have := (hA' ω h'.1.2).2.2.2.2
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 this
    · rw [indicator_of_notMem h', indicator_of_notMem h']
  rw [eExp_split M.P (Φ P1) hZm, eExp_split M.P (Φ ℓ') hZm, eoff, hb] at hopt
  have hopt2 : ((J M u P1 : ℝ) : EReal) + ((((-r) * PZ : ℝ) : EReal) + (b : EReal)) ≤
      ((J M u ℓ' : ℝ) : EReal) + ((((-(r + d)) * PZ : ℝ)) + (b : EReal)) :=
    (add_le_add le_rfl (add_le_add hx1 le_rfl)).trans (hopt.trans (add_le_add le_rfl (add_le_add hx2 le_rfl)))
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hopt2
  have hJd := J_diff_C M huW (measurable_stop hP1F) hℓ'm (C := Z) (ℓ1' := fun _ => l2) (ℓ2' := h)
    (ae_of_all _ fun ω hz => by simp only [hP1def, if_neg hz])
    (ae_of_all _ fun ω hz => by simp only [hP1def, if_pos hz])
    (ae_of_all _ fun ω hz => hz.2)
  have hIg : Integrable (fun ω => rv M u (fun _ => l2) ω - rv M u h ω) M.P :=
    (integrable_rv M huW measurable_const).sub (integrable_rv M huW hhm)
  have hlow : ∀ ω ∈ Z, -(ε * C0) ≤ rv M u (fun _ => l2) ω - rv M u h ω := by
    intro ω hz
    have hle : h ω ≤ l2 := hsZ ω hz
    rcases theta_cases (M := M) ω with h0 | h1
    · rw [rv_zero u h0, rv_zero u h0, hub, hub]
      have := hC0 (h ω) l2
      nlinarith
    · rw [rv_one u h1, rv_one u h1, hug, hug]
      have := good_le M.hv hle
      have : 0 ≤ ε * (M.v.good l2 - M.v.good (h ω)) := mul_nonneg hεpos.le (by linarith)
      nlinarith
  have hlowI : -(ε * C0) * PZ ≤ ∫ ω in Z, (rv M u (fun _ => l2) ω - rv M u h ω) ∂M.P := by
    have h1 := setIntegral_mono_on (f := fun _ => -(ε * C0)) (integrable_const _).integrableOn
      hIg.integrableOn hZm (fun ω hz => hlow ω hz)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  rw [integral_indicator hZm] at hJd
  rw [hεC] at hlowI
  nlinarith

/-- The posterior given `G_L` is a.s. below one. -/
lemma postL_lt_one {S : Setting M L} (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ∀ᵐ ω ∂M.P, postL S ω < 1 := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hGle : S.G topL ≤ m0 := S.G.le topL
  have hθI := theta_integrable (M := M)
  have hμm : Measurable[S.G topL] (postL S) := stronglyMeasurable_condExp.measurable
  set E : Set Ω := {ω | 1 ≤ postL S ω}
  have hE : MeasurableSet[S.G topL] E := measurableSet_le measurable_const hμm
  by_contra hc
  have hEpos : M.P E ≠ 0 := by
    intro h0; apply hc; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_setOf_eq, not_lt] at hω ⊢; exact hω
  have h1 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ hE) hEpos
  have hle : ∫ ω in E, (1 - postL S ω) ∂M.P ≤ 0 :=
    setIntegral_nonpos (hGle _ hE) (fun ω hω => by simp only [E, mem_setOf_eq] at hω; linarith)
  have hge : 0 < ∫ ω in E, (1 - M.θ ω) ∂M.P := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun ω => sub_nonneg.2 (θ_le_one M ω)) ((integrable_const 1).sub hθI).integrableOn]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 h1) (measure_mono fun ω hω => ⟨?_, hω.1⟩)
    have : M.θ ω = 0 := hω.2
    simp [Function.mem_support, this]
  have hset : ∫ ω in E, (1 - M.θ ω) ∂M.P = ∫ ω in E, (1 - postL S ω) ∂M.P := by
    rw [integral_sub (integrable_const _) hθI.integrableOn,
      integral_sub (integrable_const _) integrable_condExp.integrableOn,
      setIntegral_condExp hGle hθI hE]
  linarith

/-- **Option at `h` upon stopping (Theorem 3, Case B), finite technology space.** If `φ` weakly
conditionally dominates the sandbox on the stopping event at `h`, then a.s. on `{h < ℓ̄}` the
transfer at `h` is at most the transfer at every level `l ∈ [h, ℓ̄]`. -/
theorem cond_stop_option {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (h ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ := hℓbar.1.1
  by_contra hcon
  set B : Set Ω := {ω | ¬ (h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (h ω) ω ≤ φ l ω)}
  have hBpos : M.P B ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]; exact h0
  obtain ⟨γ0, hγ0, hγ01, hγs⟩ := exists_gamma hfin M.hv
  set γk : ℕ → ℝ := fun k => γ0 / ((k : ℝ) + 1) with hγkdef
  have hγk0 : ∀ k, 0 < γk k := fun k => by positivity
  have hγk1 : ∀ k, γk k ≤ γ0 := fun k => by
    rw [hγkdef]; exact div_le_self hγ0.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hτG := measurable_stop_G hτ
  have hhG := measurable_stop_G hh
  have hφh := phi_stop_meas_G hφ.2.1 hh
  have hφl : ∀ l : L.Lvl, Measurable[S.G topL] (fun ω => φ l ω) := fun l =>
    phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G l)
  have hμm : Measurable[S.G topL] (postL S) := stronglyMeasurable_condExp.measurable
  set A : ℕ × L.Lvl × ℚ × ℕ → Set Ω := fun t =>
    {ω | h ω < t.2.1} ∩ {ω | t.2.1 ≤ ℓbar ω} ∩ {ω | postL S ω ≤ 1 - γk t.1} ∩
      {ω | φ t.2.1 ω ≤ (((t.2.2.1 : ℝ)) : EReal)} ∩
      {ω | ((((t.2.2.1 : ℝ) + 1 / ((t.2.2.2 : ℝ) + 1) : ℝ)) : EReal) ≤ φ (h ω) ω}
  have hAG : ∀ t, MeasurableSet[S.G topL] (A t) := by
    intro t
    exact (((measurableSet_lt hhG measurable_const).inter (measurableSet_le measurable_const hτG)).inter
      (measurableSet_le hμm measurable_const)).inter (measurableSet_le (hφl _) measurable_const) |>.inter
      (measurableSet_le measurable_const hφh)
  have hl : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
    ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
  have hAsub : ∀ᵐ ω ∂M.P, ω ∈ B → ∃ t, ω ∈ A t := by
    filter_upwards [postL_lt_one (S := S) hp0 hp1, hl] with ω hq hlb hB
    simp only [B, mem_setOf_eq, Classical.not_imp, not_forall, not_le] at hB
    obtain ⟨_, l, hhl, hlb', hlt⟩ := hB
    have hne : h ω ≠ l := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hhl' : h ω < l := lt_of_le_of_ne hhl hne
    have hlt' : φ l ω ≠ ⊤ := ne_top_of_lt hlt
    set a := (φ l ω).toReal
    have hae : φ l ω = (a : EReal) := (EReal.coe_toReal hlt' (hlb l)).symm
    -- choose `r` and `m`
    obtain ⟨r, m, har, hrb⟩ : ∃ (r : ℚ) (m : ℕ), a ≤ r ∧
        ((((r : ℝ) + 1 / ((m : ℝ) + 1) : ℝ)) : EReal) ≤ φ (h ω) ω := by
      by_cases ht : φ (h ω) ω = ⊤
      · obtain ⟨r, hr1, _⟩ := exists_rat_btwn (show a < a + 1 by linarith)
        exact ⟨r, 0, hr1.le, by rw [ht]; exact le_top⟩
      · have hb := hninf h hh
        set b := (φ (h ω) ω).toReal
        have hbot : φ (h ω) ω ≠ ⊥ := fun e => by rw [e] at hlt; exact absurd hlt (not_lt_bot)
        have hbe : φ (h ω) ω = (b : EReal) := (EReal.coe_toReal ht hbot).symm
        have hab : a < b := by rw [hae, hbe] at hlt; exact EReal.coe_lt_coe_iff.1 hlt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (b - a) / 2 by linarith)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show a < a + (b - a) / 2 by linarith)
        refine ⟨r, m, hr1.le, ?_⟩
        rw [hbe, EReal.coe_le_coe_iff]; linarith
    obtain ⟨k, hk⟩ := exists_nat_ge (γ0 / (1 - postL S ω))
    have h1q : 0 < 1 - postL S ω := by linarith
    refine ⟨(k, l, r, m), ⟨⟨⟨⟨hhl', hlb'⟩, ?_⟩, ?_⟩, hrb⟩⟩
    · show postL S ω ≤ 1 - γk k
      rw [div_le_iff₀ h1q] at hk
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : γk k ≤ 1 - postL S ω := by
        rw [hγkdef, div_le_iff₀ hk0]; nlinarith
      linarith
    · show φ l ω ≤ (((r : ℝ)) : EReal)
      rw [hae, EReal.coe_le_coe_iff]; exact har
  have hex : ∃ t, M.P (A t) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hBpos
    have hU : M.P (⋃ t, A t) = 0 := measure_iUnion_null hall
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hAsub) hU)
    by_cases h' : ∃ t, ω ∈ A t
    · exact Or.inr (mem_iUnion.2 h')
    · exact Or.inl fun h'' => h' (h'' hω)
  obtain ⟨⟨k, l2, r, m⟩, hk⟩ := hex
  refine cond_stop_opt_core hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW (hγk0 k)
    (lt_of_le_of_lt (hγk1 k) hγ01) (hγs _ (hγk0 k) (hγk1 k)) (hAG _) hk (l2 := l2) (r := (r : ℝ))
    (d := 1 / ((m : ℝ) + 1)) (by positivity) ?_
  intro ω hω
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hω
  exact ⟨h1, h2, h3, h4, h5⟩

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma firstHit_mem (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) {ω : Ω} (hex : ∃ k, ω ∈ R k) :
    ω ∈ R (firstHit hfin R ω) := by
  rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
  · have h2 : firstHit hfin R ω ≤ k := (firstHit_le_iff hfin R ω k).2 (Or.inl ⟨k, le_rfl, hkR⟩)
    rwa [le_antisymm h2 hk]
  · obtain ⟨k, hk⟩ := hex; exact absurd hk (hno k)

lemma firstHit_none (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) {ω : Ω} (hno : ∀ k, ω ∉ R k) :
    firstHit hfin R ω = ⟨L.top, top_mem L⟩ := by
  rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, _, hkR⟩ | ⟨_, ht⟩
  · exact absurd hkR (hno k)
  · exact le_antisymm (le_top' _) ht

/-- The scaled principal payoff `ε v` with `ε = 1`: both posterior conditions of the stopping
adversary hold for `u = v`. -/
lemma stop_prefs_v (hfin : L.carrier.Finite) {γ : ℝ} (hγ1 : γ < 1)
    (hγs : ∀ a b : L.Lvl, a < b → γ * (M.v.bad a - M.v.bad b) < (1 - γ) * (M.v.good b - M.v.good a)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ a b : L.Lvl, a < b → ∀ q : ℝ, q ≤ δ →
        q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a) < 0) ∧
      (∀ a b : L.Lvl, a < b → ∀ q : ℝ, 1 - γ ≤ q →
        0 < q * (M.v.good b - M.v.good a) + (1 - q) * (M.v.bad b - M.v.bad a)) := by
  have hvW := contW_of_principal L M.hv
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by
    have := (abs_nonneg _).trans (hC1' (Classical.arbitrary L.Lvl)); simp only [C1]; linarith
  obtain ⟨mg, hmg, hgap⟩ := bad_gap hfin M.hv
  refine ⟨mg / (2 * (C1 + mg)), by positivity, ?_, fun a b hab q hq => ?_, fun a b hab q hq => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · refine lowpost hq (by positivity) (sub_nonneg.2 (good_le M.hv hab.le)) (hC1 _ _)
      (by have := hgap _ _ hab; linarith) hmg ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  · refine highpost hq hγ1.le le_rfl (sub_nonneg.2 (good_le M.hv hab.le))
      (sub_nonpos.2 (bad_le M.hv hab.le)) ?_
    have := hγs _ _ hab; linarith

/-- **Finite objective upon stopping.** If `φ` weakly conditionally dominates the sandbox on the
stopping event at `h` and `{h < ℓ̄}` is not null, then for every learning process and preference
the transfer of the agent's continuation response has `E[-φ_{ℓ'}] ≠ -∞`. -/
theorem cond_stop_finite {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    (hR : M.P {ω | h ω < ℓbar ω} ≠ 0) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) :
    eExp M.P (fun ω => -φ (contLStar S F u φ h ω) ω) ≠ ⊥ := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ := hℓbar.1.1
  have hGm : S.G topL ≤ m0 := S.G.le topL
  obtain ⟨γ0, hγ0, hγ01, hγs⟩ := exists_gamma hfin M.hv
  set γk : ℕ → ℝ := fun k => γ0 / ((k : ℝ) + 1) with hγkdef
  have hγk0 : ∀ k, 0 < γk k := fun k => by positivity
  have hγk1 : ∀ k, γk k ≤ γ0 := fun k => by
    rw [hγkdef]; exact div_le_self hγ0.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hμm : Measurable[S.G topL] (postL S) := stronglyMeasurable_condExp.measurable
  set A : ℕ → Set Ω := fun k => {ω | h ω < ℓbar ω} ∩ {ω | postL S ω ≤ 1 - γk k}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := fun k =>
    (measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)).inter
      (measurableSet_le hμm measurable_const)
  have hex : ∃ k, M.P (A k) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hR
    have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hall
    have hq := postL_lt_one (S := S) hp0 hp1
    rw [ae_iff] at hq
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hq hU)
    by_cases hlt : postL S ω < 1
    · right
      obtain ⟨k, hk⟩ := exists_nat_ge (γ0 / (1 - postL S ω))
      have h1q : 0 < 1 - postL S ω := by linarith
      refine mem_iUnion.2 ⟨k, hω, ?_⟩
      show postL S ω ≤ 1 - γk k
      rw [div_le_iff₀ h1q] at hk
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : γk k ≤ 1 - postL S ω := by rw [hγkdef, div_le_iff₀ hk0]; nlinarith
      linarith
    · left; exact hlt
  obtain ⟨k, hk⟩ := hex
  obtain ⟨δ, hδ0, hδ1, hδv, hU1⟩ := stop_prefs_v hfin (lt_of_le_of_lt (hγk1 k) hγ01)
    (hγs _ (hγk0 k) (hγk1 k))
  have hv : M.v.comp (fun y => 1 * y) ∈ AgentPrefs M.v := scaled_mem one_pos
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  have hS3 := cond_stop_S3 hℓbar huniq hfin hφ hwp hh hW hξm hmap hind (hγk0 k)
    (lt_of_le_of_lt (hγk1 k) hγ01) hδ0 hδ1 hδv hv (l1 := topL)
    (fun a b hab q hq => by simpa only [StatePayoff.comp, Function.comp, one_mul] using hU1 a b hab q hq)
    (fun a b hab _ q hq => by simpa only [StatePayoff.comp, Function.comp, one_mul] using hδv a b hab q hq)
    (hAG k) (fun ω hω => ⟨hω.1, le_top' _, hω.2⟩)
  have hXpos : M.P (stopC S ξ (γk k) δ ∩ A k) ≠ 0 := by
    have h0 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ (hAG k)) hk
    refine fun hX => h0 (measure_mono_null (fun ω hω => ?_) hX)
    have h2 : M.θ ω = 0 := hω.2
    exact ⟨⟨hω.1.2, Or.inl h2⟩, hω.1⟩
  have hΨ := hS3.2 hXpos
  set F' : Learning S := fullRevL S hfin hh (stopC_meas S hξm (γk k) δ)
  set ℓa := contLStar S F' (M.v.comp (fun y => 1 * y)) φ h
  have hρa := isContLStar_contLStar (hwp F' _ hv h hh)
  -- the event where every level after `h` is forbidden is null
  set Q : Set Ω := {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤}
  have hQ : M.P Q = 0 := by
    have hB : MeasurableSet {ω | φ (ℓa ω) ω = ⊤} :=
      phi_stop_measurable hφ.2.1 F' hρa.1.1 (measurableSet_singleton ⊤)
    by_contra hQ
    apply hΨ
    refine eExp_eq_bot_of_ae M.P hB ?_ (ae_of_all _ fun ω hω => ?_)
    · intro h0; apply hQ
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hρa.1.2.1) h0)
      by_cases hle : h ω ≤ ℓa ω
      · right; exact hω _ hle
      · left; exact hle
    · simp only [mem_setOf_eq] at hω; rw [hω]; rfl
  -- the first non-forbidden level
  set Rh : L.Lvl → Set Ω := fun l => {ω | h ω ≤ l ∧ φ l ω ≠ ⊤}
  have hRh : ∀ l, MeasurableSet[S.G l] (Rh l) := fun l =>
    (measurableSet_stop_le hh l).inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ρ : Ω → L.Lvl := firstHit hfin Rh
  have hρG : IsStopLevel S.G ρ := firstHit_stop hfin hRh
  have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rh k
    · exact (firstHit_mem hfin Rh hex).1
    · push_neg at hex; rw [show ρ ω = topL from firstHit_none hfin Rh hex]; exact le_top' _
  have hρfin : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    have hex : ∃ k, ω ∈ Rh k := by
      by_contra hno; push_neg at hno
      exact hω fun l hl => by
        by_contra hne; exact hno l ⟨hl, hne⟩
    exact (firstHit_mem hfin Rh hex).2
  have hρI : Integrable (fun ω => (φ (ρ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ρ, hρG⟩)
  have hρe : eExp M.P (fun ω => -φ (ρ ω) ω) =
      ((∫ ω, -(φ (ρ ω) ω).toReal ∂M.P : ℝ) : EReal) := by
    refine eExp_eq_coe_of_ae M.P hρI.neg ?_
    filter_upwards [hρfin, hninf ρ hρG] with ω h1 h2
    rw [EReal.coe_neg, EReal.coe_toReal h1 h2]
  -- comparison with the agent's continuation response
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hρF : IsStopLevel F.F ρ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρG i)
  have hge := hρ.1.2.2 ρ hρF (ae_of_all _ hρh)
  rw [agentObj_eq F huW hρF (phi_stop_measurable hφ.2.1 F hρF),
    agentObj_eq F huW hρ.1.1 (phi_stop_measurable hφ.2.1 F hρ.1.1)] at hge
  change ((J M u ρ : ℝ) : EReal) + eExp M.P (fun ω => -φ (ρ ω) ω) ≤
    ((J M u (contLStar S F u φ h) : ℝ) : EReal) + eExp M.P (fun ω => -φ (contLStar S F u φ h ω) ω)
    at hge
  intro hbot
  rw [hbot, EReal.add_bot, hρe, ← EReal.coe_add] at hge
  exact absurd hge (not_le.2 (EReal.bot_lt_coe _))

/-- **Corollary 2 upon stopping below the limit.** Under conditional weak dominance of the sandbox
on the stopping event at `h`, every agent's continuation response stays below `ℓ̄` on `{h < ℓ̄}`. -/
theorem cond_stop_le {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S F u φ h ω ≤ ℓbar ω := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  by_cases hR : M.P {ω | h ω < ℓbar ω} = 0
  · rw [measure_eq_zero_iff_ae_notMem] at hR
    filter_upwards [hR] with ω h1 h2; exact absurd h2 h1
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, h ω < ℓbar ω → ℓbar ω < l → φ l ω = ⊤ :=
    ae_all_iff.2 fun l =>
      cond_stop_limit hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW (isStopLevel_const S.G l)
  have hfin' := cond_stop_finite hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW hR F hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h
  by_contra hcon
  have hB : MeasurableSet {ω | φ (ℓ' ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 F hρ.1.1 (measurableSet_singleton ⊤)
  apply hfin'
  refine eExp_eq_bot_of_ae M.P hB ?_ (ae_of_all _ fun ω hω => ?_)
  · intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hall) h0)
    simp only [mem_setOf_eq, Classical.not_imp, not_le] at hω
    by_cases ht : ∀ l : L.Lvl, h ω < ℓbar ω → ℓbar ω < l → φ l ω = ⊤
    · right; exact ht _ hω.1 hω.2
    · left; exact ht
  · simp only [mem_setOf_eq] at hω; rw [hω]; rfl

/-- **Stopping upon stopping.** Under conditional weak dominance of the sandbox on the stopping
event at `h`, the agent facing `φ` stops at `h` whenever the sandbox agent does, for every
learning process and preference. -/
theorem cond_stop_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, lstar S F u (sandbox ℓbar) ω = h ω → contLStar S F u φ h ω = h ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hτ
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hLb.1.1
  have hble := sb_le hτ F hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  -- on `{h = ℓ̄}`
  have hcor := (RobustTechReg.theorem3_cond_corollary2_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).2 hW F u hu
  -- on `{h < ℓ̄}`
  have hRpart : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓs ω = h ω → ℓ' ω = h ω := by
    by_cases hR : M.P {ω | h ω < ℓbar ω} = 0
    · rw [measure_eq_zero_iff_ae_notMem] at hR
      filter_upwards [hR] with ω h1 h2; exact absurd h2 h1
    have hle := cond_stop_le hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW F hu
    have hopt0 := cond_stop_option hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW
    have hfin' := cond_stop_finite hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW hR F hu
    have hRF : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓbar ω} :=
      stopSigma_le_of_le F.finer h _ (lt_mem_stopSigma hfin hh hτ)
    have hEF : MeasurableSet[stopSigma F.F h] {ω | h ω = ℓs ω} := eq_mem_stopSigma hfin hhF hℓsF
    set D : Set Ω := {ω | h ω < ℓbar ω} ∩ {ω | h ω = ℓs ω} ∩ {ω | h ω ≤ ℓ' ω} with hDdef
    have hDh : MeasurableSet[stopSigma F.F h] D :=
      (hRF.inter hEF).inter (le_mem_stopSigma hfin hhF hℓ'F)
    have hDl : MeasurableSet[stopSigma F.F ℓ'] D :=
      measurableSet_stopSigma_inter_le' hhF hℓ'F (hRF.inter hEF)
    have hDs : MeasurableSet[stopSigma F.F ℓs] D :=
      stopSigma_of_eq_on hhF hDh fun ω hω => hω.1.2.symm
    have hDm : MeasurableSet D := stopSigma_le _ _ _ hDh
    have hhm := measurable_stop hh
    have hℓ'm := measurable_stop hℓ'F
    -- the agent facing `φ` does not gain by continuing on `D`
    set σ : Ω → L.Lvl := fun ω => if ω ∈ D then h ω else ℓ' ω with hσdef
    have hσF : IsStopLevel F.F σ := isStopLevel_ite_mixed hhF hhF hℓ'F hDh hDl fun _ _ => le_rfl
    have hσh : ∀ᵐ ω ∂M.P, h ω ≤ σ ω := by
      filter_upwards [hℓ'h] with ω h1
      simp only [hσdef]; split_ifs
      · exact le_rfl
      · exact h1
    have hopt := hρ.1.2.2 σ hσF hσh
    rw [agentObj_eq F huW hσF (phi_stop_measurable hφ.2.1 F hσF),
      agentObj_eq F huW hℓ'F (phi_stop_measurable hφ.2.1 F hℓ'F)] at hopt
    have hmono : eExp M.P (fun ω => -φ (ℓ' ω) ω) ≤ eExp M.P (fun ω => -φ (σ ω) ω) := by
      refine eExp_mono_ae M.P ?_
      filter_upwards [hle, hopt0] with ω h1 h2
      simp only [hσdef]
      split_ifs with hd
      · exact EReal.neg_le_neg_iff.2 (h2 hd.1.1 _ hd.2 (h1 hd.1.1))
      · exact le_rfl
    have htop : eExp M.P (fun ω => -φ (ℓ' ω) ω) ≠ ⊤ := by
      have := eExp_negphi_ne_top_fin hfin hφ hninf ℓ' univ
      rwa [indicator_univ] at this
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P hfin' htop
    have h1 : ((J M u σ : ℝ) : EReal) + (y : EReal) ≤ ((J M u ℓ' : ℝ) : EReal) + (y : EReal) := by
      rw [hy] at hopt hmono
      exact (add_le_add le_rfl hmono).trans hopt
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hJ1 := J_diff_C M huW (measurable_stop hσF) hℓ'm (C := D) (ℓ1' := h) (ℓ2' := ℓ')
      (ae_of_all _ fun ω hω => by simp only [hσdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hσdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
    -- the sandbox agent does not gain by continuing on `D`
    set m : Ω → L.Lvl := fun ω => if ω ∈ D then ℓ' ω else ℓs ω with hmdef
    have hmF : IsStopLevel F.F m := isStopLevel_piece2 hℓsF hℓ'F hDs fun ω hω => by
      rw [← hω.1.2]; exact hω.2
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble, hle] with ω h1 h2
      simp only [hmdef]; split_ifs with hd
      · exact h2 hd.1.1
      · exact h1
    have h2 := hLb.1.2 m hmF
    rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓsF, if_pos hble,
      EReal.coe_le_coe_iff] at h2
    have hJ2 := J_diff_C M huW (measurable_stop hmF) (measurable_stop hℓsF) (C := D) (ℓ1' := ℓ')
      (ℓ2' := h) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
      (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω])
      (ae_of_all _ fun ω hω => hω.1.2.symm)
    have hneg : ∫ ω, D.indicator (fun ω => rv M u h ω - rv M u ℓ' ω) ω ∂M.P =
        -∫ ω, D.indicator (fun ω => rv M u ℓ' ω - rv M u h ω) ω ∂M.P := by
      rw [← integral_neg]; congr 1; funext ω
      by_cases hd : ω ∈ D
      · simp only [indicator_of_mem hd]; ring
      · simp only [indicator_of_notMem hd, neg_zero]
    have hJeq : J M u m = J M u ℓs := by linarith
    have hOpt : IsOpt S F u (sandbox ℓbar) m := by
      refine ⟨hmF, fun ℓ'' h'' => (hLb.1.2 ℓ'' h'').trans (le_of_eq ?_)⟩
      rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓsF, if_pos hble,
        hJeq]
    have h3 := hLb.2 m hOpt
    filter_upwards [h3, hℓ'h] with ω h4 h5 hR' hE
    have hd : ω ∈ D := ⟨⟨hR', hE.symm⟩, h5⟩
    simp only [hmdef, if_pos hd] at h4
    exact le_antisymm (h4.trans (le_of_eq hE)) h5
  filter_upwards [hcor, hRpart, hble] with ω h1 h2 h3 hE
  rcases lt_trichotomy (h ω) (ℓbar ω) with hl | he | hg
  · exact h2 hl hE
  · exact (h1 he).trans he.symm
  · exact absurd (hE ▸ h3) (not_le.2 hg)

/-- **Time-consistency upon stopping, finite technology space.** No mechanism of `Φ` with
well-posed continuation problems and no infinite subsidies conditionally dominates the adaptive
sandbox on the stopping event at any `G`-stopping level `h`. -/
theorem cond_stop_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  classical
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hvW := contW_of_principal L M.hv
  have hτ := hℓbar.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hLb.1.1
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have heq := cond_stop_eq hℓbar huniq hfin hp0 hp1 hφ hwp hninf hh hW F hu
  set B : Set Ω := A ∩ {ω | h ω = ℓs ω} with hBdef
  have eB : A ∩ stopEvent S (sandbox ℓbar) h F u = B := by
    ext ω; simp only [stopEvent, mem_inter_iff, mem_setOf_eq, hBdef]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [eB] at hlt
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hBh : MeasurableSet[stopSigma F.F h] B := hAF.inter (eq_mem_stopSigma hfin hhF hℓsF)
  have hBs : MeasurableSet[stopSigma F.F ℓs] B := stopSigma_of_eq_on hhF hBh fun ω hω => hω.2.symm
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  have L1 : ∫ ω in B, princRV M F.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓsF hvW hBs
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hBh
  have hB2ae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρ.1.2.1] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M F.F ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  have L3 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hBm ?_
    filter_upwards [heq] with ω h1 hω
    have e1 : ℓ' ω = h ω := h1 hω.2.symm
    simp only [rv]; rw [e1, hω.2]
  rw [L1, L2, L3] at hlt
  exact lt_irrefl _ hlt

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Finite transfer at `ℓ̄` on `R`.** If the uninformed agent's continuation response is `ℓ̄`
on `R` and `ℓ̄` is not a.s. the top level on `R`, the transfer at `ℓ̄` is a.s. not `+∞` on `R`. -/
lemma cond_fin_bar_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥) :
    ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≠ ⊤ := by
  classical
  by_contra hcon
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρc := isContLStar_contLStar (hwp G0 u hu h hh)
  set ℓc := contLStar S G0 u φ h
  have hB : MeasurableSet {ω | φ (ℓc ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 G0 hρc.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓc ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hK0u) h0)
    simp only [mem_setOf_eq, _root_.not_imp, ne_eq, not_not] at hω
    by_cases he : ℓc ω = ℓbar ω
    · right; show φ (ℓc ω) ω = ⊤; rw [he]; exact hω.2
    · left; simp only [mem_setOf_eq, _root_.not_imp]; exact ⟨hω.1, he⟩
  apply hcbot
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

/-- **Conditional option property (Lemma 5 at a continuation node), finite technology space.**
If `φ` weakly conditionally dominates the sandbox on the continuation event at a `G`-stopping
level `h`, and `ℓ̄` is below the top level with positive probability on `{h < ℓ̄}`, then a.s. on
`{h < ℓ̄}` the transfer at `ℓ̄` is at most the transfer at every level `l ∈ [h, ℓ̄]`. -/
theorem cond_option_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (RobustTechReg.theorem3_cond_hard_limit_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hK0 hlim F hu
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => hndA u hu
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar_nd hφ hwp hh hu1 (hK0 _ hu1) (hndA _ hu1)
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω ≤ a → a < ℓbar ω → φ (ℓbar ω) ω ≤ φ a ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω ≤ a} ∩ {ω | a < ℓbar ω} ∩
      ({ω | φ a ω ≠ ⊤ ∧ φ a ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥}) ∩
      {ω | ((((φ a ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ (ℓbar ω) ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iic)).inter (hτG measurableSet_Ioi)).inter
        (((hφa (measurableSet_singleton ⊤).compl).inter (hφa (measurableSet_singleton ⊥).compl)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl)))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφa.ereal_toReal.add measurable_const)) hφτ
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_option_core hℓbar huniq hp0 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2, min_eq_left hω.1.1.2.le]
      rw [hta]
      exact ⟨hω.1.1.2, (EReal.coe_toReal hω.1.2.1.1 hω.1.2.1.2).symm,
        (EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2).symm, by
          have h1 := hω.2
          simp only [mem_setOf_eq] at h1
          rw [← EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2] at h1
          exact EReal.coe_le_coe_iff.1 h1⟩
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb, hninf _ (isStopLevel_const S.G a)] with ω hω hf hb hab hR' hha ha
    by_contra hne
    have hgt : φ a ω < φ (ℓbar ω) ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    have hat : φ a ω ≠ ⊤ := ne_top_of_lt hgt
    set x := (φ a ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal hat hab).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    rw [hx, hy] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    apply hω
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, ⟨hat, hab⟩, ⟨hft, hb⟩⟩, ?_⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev] with ω hω hR' l hl1 hl2
  rcases eq_or_lt_of_le hl2 with e | e
  · rw [e]
  · exact hω l hR' hl1 e

/-- **Conditional flatness, finite technology space.** If `φ` weakly conditionally dominates the
sandbox on the continuation event at `h` (and `ℓ̄` is below the top level with positive probability
on `{h < ℓ̄}`), then a.s. on `{h < ℓ̄}` the transfer is constant on `(h, ℓ̄]` and the transfer at `h`
is at least the transfer at `ℓ̄`. -/
theorem cond_flat_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω ∧
      ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hlim := (RobustTechReg.theorem3_cond_hard_limit_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW
  have hcor : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F u hu => cond_cor2 hfin hφ hwp hh hK0 hlim F hu
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => hndA u hu
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar_nd hφ hwp hh hu1 (hK0 _ hu1) (hndA _ hu1)
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hopt := cond_option_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hndA hW
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω < a → a ≤ ℓbar ω → φ a ω ≤ φ (ℓbar ω) ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω < a} ∩ {ω | a ≤ ℓbar ω} ∩
      {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥} ∩
      {ω | ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iio)).inter (hτG measurableSet_Ici)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφτ.ereal_toReal.add measurable_const)) hφa
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_reverse_core hℓbar huniq hp0 hp1 hfin hφ hwp hninf hh hR hRle hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2.le, min_eq_left hω.1.1.2]
      rw [hta]
      have h1 : ((((φ (ℓbar ω) ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ a ω := hω.2
      refine ⟨hω.1.1.1.2, (EReal.coe_toReal hω.1.2.1 hω.1.2.2).symm, ?_⟩
      by_cases htop : φ a ω = ⊤
      · exact Or.inl htop
      · have hbot : φ a ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
        right
        refine ⟨(EReal.coe_toReal htop hbot).symm, ?_⟩
        rw [← EReal.coe_toReal htop hbot] at h1
        have := EReal.coe_le_coe_iff.1 h1
        linarith
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb] with ω hω hf hb hR' hha ha
    by_contra hne
    have hgt : φ (ℓbar ω) ω < φ a ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    set y := (φ (ℓbar ω) ω).toReal
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    apply hω
    by_cases htop : φ a ω = ⊤
    · refine mem_iUnion.2 ⟨0, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
      show _ ≤ φ a ω
      rw [htop]; exact le_top
    have hab : φ a ω ≠ ⊥ := ne_bot_of_gt hgt
    set x := (φ a ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal htop hab).symm
    rw [hx, hy] at hgt
    have hxy : y < x := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - y))
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, hft, hb⟩, ?_⟩
    show ((y + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ a ω
    rw [hx]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < x - y := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ x - y := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev, hopt] with ω hω ho hR'
  refine ⟨ho hR' (h ω) le_rfl hR'.le, fun l hl1 hl2 => le_antisymm (hω l hR' hl1 hl2) ?_⟩
  exact ho hR' l hl1.le hl2


open Classical in
/-- **The continuation response coincides with the sandbox response on the continuation event.**
If `φ` weakly conditionally dominates the sandbox on the continuation event at `h` (finite `L`,
no infinite subsidy, `ℓ̄` below the top level with positive probability on `{h < ℓ̄}`), then for every
learning process and preference the agent's continuation response to `φ` equals the sandbox response
a.s. on `{h < ℓ*(sandbox)}`. -/
theorem cond_cont_eq_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < lstar S F u (sandbox ℓbar) ω →
      contLStar S F u φ h ω = lstar S F u (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hτm := measurable_stop hτ
  have huW : ContW L u := contW_of_prefs L M.hv hu
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S G0 u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  have hnd : agentObj S G0 u φ (contLStar S G0 u φ h) ≠ ⊥ :=
    hndA u hu
  have hflat := cond_flat_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hndA hW
  have hcor := (RobustTechReg.theorem3_cond_corollary2_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf).1 hW F u hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hhF := hFG hh
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  -- the agent's continuation response to `φ`
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 u hu h hh)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd (le_bot_iff.1 hobjge)
  have hΨt : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊤ := by
    have := eExp_negphi_ne_top_fin hfin hφ hninf ℓs univ
    rwa [indicator_univ] at this
  obtain ⟨yΨ, hyΨ⟩ := eExp_real_of_ne M.P hΨℓ hΨt
  -- the sandbox response
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hℓbm := measurable_stop hℓbF
  have hble := sb_le hτ F hu
  set E : Set Ω := {ω | h ω < ℓb ω} with hEdef
  have hEh : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hℓbF
  have hEb : MeasurableSet[stopSigma F.F ℓb] E := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hEh
    have e : E ∩ {ω | h ω ≤ ℓb ω} = E := inter_eq_left.2 fun ω (hω : ω ∈ E) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω).le
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hEh
  -- facts on `E`
  have hEfacts : ∀ᵐ ω ∂M.P, ω ∈ E → h ω < ℓbar ω ∧ ℓb ω ≤ ℓbar ω ∧ h ω ≤ ℓs ω ∧ ℓs ω ≤ ℓbar ω ∧
      φ (ℓbar ω) ω ≤ φ (h ω) ω ∧ ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by
    filter_upwards [hble, hℓh, hcor, hflat] with ω h1 h2 h3 h4 hE
    have hR : h ω < ℓbar ω := lt_of_lt_of_le hE h1
    exact ⟨hR, h1, h2, h3 hR, (h4 hR).1, (h4 hR).2⟩
  -- the sandbox objective is `J` below `ℓ̄`
  have hsb : ∀ m : Ω → L.Lvl, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      J M u m ≤ J M u ℓb := by
    intro m hmF hmle
    have := hLb.1.2 m hmF
    rwa [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
      EReal.coe_le_coe_iff] at this
  have hIs := integrable_rv M huW hℓsm
  have hIb := integrable_rv M huW hℓbm
  have hImax := integrable_rv M huW (measurable_stop (isStopLevel_max hℓsF hℓbF))
  have hImin := integrable_rv M huW (measurable_stop (isStopLevel_min hℓsF hℓbF))
  have hid := rv_max_min' (M := M) u ℓs ℓb
  -- Claim A: `ℓb ≤ ℓs` on `E`
  have hA : ∀ᵐ ω ∂M.P, ω ∈ E → ℓb ω ≤ ℓs ω := by
    set ν0 : Ω → L.Lvl := fun ω => if ω ∈ E then ℓb ω else h ω with hν0def
    have hν0F : IsStopLevel F.F ν0 :=
      isStopLevel_ite_mixed hhF hℓbF hhF hEh hEh fun ω hω => (show h ω < ℓb ω from hω).le
    set σ : Ω → L.Lvl := fun ω => max (ℓs ω) (ν0 ω) with hσdef
    have hσF : IsStopLevel F.F σ := isStopLevel_max hℓsF hν0F
    have hσh : ∀ᵐ ω ∂M.P, h ω ≤ σ ω := by
      filter_upwards [hℓh] with ω h1; exact h1.trans (le_max_left _ _)
    -- the sandbox comparison
    set κ : Ω → L.Lvl := fun ω => if ω ∈ E then max (h ω) (min (ℓs ω) (ℓb ω)) else ℓb ω with hκdef
    have hκF : IsStopLevel F.F κ := isStopLevel_ite_mixed hhF
      (isStopLevel_max hhF (isStopLevel_min hℓsF hℓbF)) hℓbF hEh hEb fun ω _ => le_max_left _ _
    have hκle : ∀ᵐ ω ∂M.P, κ ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hκdef]
      split_ifs with hE
      · exact max_le ((show h ω < ℓb ω from hE).le.trans h1) ((min_le_right _ _).trans h1)
      · exact h1
    have hJκ := hsb κ hκF hκle
    have hdκ := J_diff_C M huW (measurable_stop hκF) hℓbm (C := E)
      (ℓ1' := fun ω => min (ℓs ω) (ℓb ω)) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hω => by simp only [hκdef, if_neg hω])
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hκdef, if_pos hE]
          exact max_eq_right (le_min h1 (show h ω < ℓb ω from hE).le))
      (ae_of_all _ fun _ _ => rfl)
    have hdσ := J_diff_C M huW (measurable_stop hσF) hℓsm (C := E)
      (ℓ1' := fun ω => max (ℓs ω) (ℓb ω)) (ℓ2' := ℓs)
      (by filter_upwards [hℓh] with ω h1 hE
          simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1)
      (ae_of_all _ fun ω hE => by simp only [hσdef, hν0def, if_pos hE])
      (ae_of_all _ fun _ _ => rfl)
    have heq : (fun ω => E.indicator (fun ω => rv M u (fun ω => max (ℓs ω) (ℓb ω)) ω - rv M u ℓs ω) ω) =
        fun ω => -E.indicator (fun ω => rv M u (fun ω => min (ℓs ω) (ℓb ω)) ω - rv M u ℓb ω) ω := by
      funext ω
      by_cases hE : ω ∈ E
      · simp only [indicator_of_mem hE]; have := hid ω; linarith
      · simp only [indicator_of_notMem hE, neg_zero]
    rw [heq, integral_neg, ← hdκ] at hdσ
    have hJσ : J M u ℓs ≤ J M u σ := by linarith
    -- transfers
    have hφσ : ∀ᵐ ω ∂M.P, -φ (ℓs ω) ω ≤ -φ (σ ω) ω := by
      filter_upwards [hEfacts, hℓh] with ω hf h1
      rw [EReal.neg_le_neg_iff]
      by_cases hE : ω ∈ E
      · obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
        have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
        rw [hσω]
        rcases le_total (ℓb ω) (ℓs ω) with hc | hc
        · rw [max_eq_left hc]
        · rw [max_eq_right hc, hfl _ hE hb]
          rcases eq_or_lt_of_le hs with e | e
          · rw [← e]; exact hh'
          · rw [hfl _ e hsb']
      · have hσω : σ ω = ℓs ω := by simp only [hσdef, hν0def, if_neg hE]; exact max_eq_left h1
        rw [hσω]
    have hge : agentObj S F u φ ℓs ≤ agentObj S F u φ σ := by
      rw [agentObj_eq F huW hσF (hmeasF _ hσF), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)]
      exact add_le_add (EReal.coe_le_coe_iff.2 hJσ) (eExp_mono_ae M.P hφσ)
    have hopt : IsContOpt S F u φ h σ :=
      ⟨hσF, hσh, fun m hm hmh => (hρs.1.2.2 m hm hmh).trans hge⟩
    filter_upwards [hρs.2 σ hopt] with ω h1 hE
    have hσω : σ ω = max (ℓs ω) (ℓb ω) := by simp only [hσdef, hν0def, if_pos hE]
    rw [hσω] at h1
    exact (le_max_right _ _).trans h1
  -- Claim B: `ℓs ≤ ℓb` on `E`
  have hB : ∀ᵐ ω ∂M.P, ω ∈ E → ℓs ω ≤ ℓb ω := by
    set ν : Ω → L.Lvl := fun ω => if ω ∈ Eᶜ then topL else ℓb ω with hνdef
    have hνF : IsStopLevel F.F ν :=
      isStopLevel_piece2 hℓbF (isStopLevel_const F.F topL) hEb.compl fun ω _ => le_top' (ℓb ω)
    set μ : Ω → L.Lvl := fun ω => min (ℓs ω) (ν ω) with hμdef
    have hμF : IsStopLevel F.F μ := isStopLevel_min hℓsF hνF
    have hμoff : ∀ ω, ω ∉ E → μ ω = ℓs ω := fun ω hE => by
      simp only [hμdef, hνdef, if_pos (show ω ∈ Eᶜ from hE)]; exact min_eq_left (le_top' _)
    have hμon : ∀ ω, ω ∈ E → μ ω = min (ℓs ω) (ℓb ω) := fun ω hE => by
      simp only [hμdef, hνdef, if_neg (show ω ∉ Eᶜ from fun h' => h' hE)]
    have hμh : ∀ᵐ ω ∂M.P, h ω ≤ μ ω := by
      filter_upwards [hℓh] with ω h1
      by_cases hE : ω ∈ E
      · rw [hμon ω hE]; exact le_min h1 (show h ω < ℓb ω from hE).le
      · rw [hμoff ω hE]; exact h1
    have hφμ : ∀ᵐ ω ∂M.P, -φ (μ ω) ω = -φ (ℓs ω) ω := by
      filter_upwards [hEfacts] with ω hf
      by_cases hE : ω ∈ E
      · obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
        rw [hμon ω hE]
        rcases le_total (ℓs ω) (ℓb ω) with hc | hc
        · rw [min_eq_left hc]
        · rw [min_eq_right hc, hfl _ hE hb]
          rcases eq_or_lt_of_le hc with e | e
          · rw [← e, hfl _ hE hb]
          · rw [hfl _ (lt_of_lt_of_le (show h ω < ℓb ω from hE) e.le) hsb']
      · rw [hμoff ω hE]
    have hle := hρs.1.2.2 μ hμF hμh
    rw [agentObj_eq F huW hμF (hmeasF _ hμF), agentObj_eq F huW hℓsF (hmeasF _ hℓsF),
      eExp_congr_ae M.P hφμ, hyΨ, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hJμ : J M u μ ≤ J M u ℓs := by linarith
    have hdμ := J_diff_C M huW (measurable_stop hμF) hℓsm (C := E)
      (ℓ1' := fun ω => min (ℓs ω) (ℓb ω)) (ℓ2' := ℓs)
      (ae_of_all _ fun ω hE => hμoff ω hE) (ae_of_all _ fun ω hE => hμon ω hE)
      (ae_of_all _ fun _ _ => rfl)
    -- the sandbox deviation
    set τ : Ω → L.Lvl := fun ω => if ω ∈ E then max (h ω) (min (ℓs ω) (ℓbar ω)) else ℓb ω with hτdef
    have hτF' : IsStopLevel F.F τ := isStopLevel_ite_mixed hhF
      (isStopLevel_max hhF (isStopLevel_min hℓsF hτF)) hℓbF hEh hEb fun ω _ => le_max_left _ _
    set σ' : Ω → L.Lvl := fun ω => max (ℓb ω) (τ ω) with hσ'def
    have hσ'F : IsStopLevel F.F σ' := isStopLevel_max hℓbF hτF'
    have hσ'le : ∀ᵐ ω ∂M.P, σ' ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      refine max_le h1 ?_
      simp only [hτdef]
      split_ifs with hE
      · exact max_le ((show h ω < ℓb ω from hE).le.trans h1) (min_le_right _ _)
      · exact h1
    have hJσ' := hsb σ' hσ'F hσ'le
    have hdσ' := J_diff_C M huW (measurable_stop hσ'F) hℓbm (C := E)
      (ℓ1' := fun ω => max (ℓs ω) (ℓb ω)) (ℓ2' := ℓb)
      (ae_of_all _ fun ω hE => by simp only [hσ'def, hτdef, if_neg hE, max_self])
      (by filter_upwards [hEfacts] with ω hf hE
          obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
          simp only [hσ'def, hτdef, if_pos hE]
          rw [min_eq_left hsb', max_eq_right hs, max_comm])
      (ae_of_all _ fun _ _ => rfl)
    have heq : (fun ω => E.indicator (fun ω => rv M u (fun ω => max (ℓs ω) (ℓb ω)) ω - rv M u ℓb ω) ω) =
        fun ω => -E.indicator (fun ω => rv M u (fun ω => min (ℓs ω) (ℓb ω)) ω - rv M u ℓs ω) ω := by
      funext ω
      by_cases hE : ω ∈ E
      · simp only [indicator_of_mem hE]; have := hid ω; linarith
      · simp only [indicator_of_notMem hE, neg_zero]
    rw [heq, integral_neg, ← hdμ] at hdσ'
    have hge : agentObj S F u (sandbox ℓbar) ℓb ≤ agentObj S F u (sandbox ℓbar) σ' := by
      rw [agentObj_sandbox F huW hτm hσ'F, if_pos hσ'le, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
        EReal.coe_le_coe_iff]
      linarith
    have hopt : IsOpt S F u (sandbox ℓbar) σ' := ⟨hσ'F, fun m hm => (hLb.1.2 m hm).trans hge⟩
    filter_upwards [hLb.2 σ' hopt, hEfacts] with ω h1 hf hE
    obtain ⟨hR, hb, hs, hsb', hh', hfl⟩ := hf hE
    have : τ ω = ℓs ω := by
      simp only [hτdef, if_pos hE]; rw [min_eq_left hsb', max_eq_right hs]
    have h2 : σ' ω = max (ℓb ω) (ℓs ω) := by simp only [hσ'def]; rw [this]
    rw [h2] at h1
    exact (le_max_right _ _).trans h1
  filter_upwards [hA, hB] with ω h1 h2 hE
  exact le_antisymm (h2 hE) (h1 hE)

/-- **The sandbox is time-consistent upon continuing**, against deviations without infinite
subsidies, finite technology space, `0 < p < 1`, and `ℓ̄` below the top level with positive
probability on `{h < ℓ̄}`. -/
theorem cond_cont_noDom_nd {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have heq := cond_cont_eq_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf hndA hW F hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  set W : Set Ω := A ∩ contEvent S (sandbox ℓbar) h F u with hWdef
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hWh : MeasurableSet[stopSigma F.F h] W := hAF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
  have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓsF hWh
  have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
    filter_upwards [hℓh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
      setIntegral_congr_set hB2ae]
  change ∫ ω in W, princRV M F.F ℓb ω ∂M.P < ∫ ω in W, princRV M F.F ℓs ω ∂M.P at hlt
  rw [L1, L2] at hlt
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  have : ∫ ω in W, rv M M.v ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hWm ?_
    filter_upwards [heq] with ω h1 hω
    simp only [rv]; rw [h1 hω.2]
  linarith

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Finite continuation objective.** If a.s. some level `l ≥ h` is not prohibited by `φ`, the
uninformed agent's continuation objective is not `-∞`. -/
lemma cont_nd_of_Q_null {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ := by
  classical
  haveI := M.isProb
  intro u hu
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set Rh : L.Lvl → Set Ω := fun l => {ω | h ω ≤ l ∧ φ l ω ≠ ⊤}
  have hRh : ∀ l, MeasurableSet[S.G l] (Rh l) := fun l =>
    (measurableSet_stop_le hh l).inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ρ : Ω → L.Lvl := firstHit hfin Rh
  have hρG : IsStopLevel S.G ρ := firstHit_stop hfin hRh
  have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rh k
    · exact (firstHit_mem hfin Rh hex).1
    · push_neg at hex; rw [show ρ ω = topL from firstHit_none hfin Rh hex]; exact le_top' _
  have hρfin : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    have hex : ∃ k, ω ∈ Rh k := by
      by_contra hno; push_neg at hno
      exact hω fun l hl => by
        by_contra hne; exact hno l ⟨hl, hne⟩
    exact (firstHit_mem hfin Rh hex).2
  have hρI : Integrable (fun ω => (φ (ρ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ρ, hρG⟩)
  have hρe : eExp M.P (fun ω => -φ (ρ ω) ω) =
      ((∫ ω, -(φ (ρ ω) ω).toReal ∂M.P : ℝ) : EReal) := by
    refine eExp_eq_coe_of_ae M.P hρI.neg ?_
    filter_upwards [hρfin, hninf ρ hρG] with ω h1 h2
    rw [EReal.coe_neg, EReal.coe_toReal h1 h2]
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp G0 u hu h hh)
  have hge := hρ.1.2.2 ρ hρG (ae_of_all _ hρh)
  rw [agentObj_eq G0 huW hρG (phi_stop_measurable hφ.2.1 G0 hρG)] at hge
  intro hbot
  rw [hbot, hρe, ← EReal.coe_add] at hge
  exact absurd hge (not_le.2 (EReal.bot_lt_coe _))

/-- **Forced top response.** If with positive probability every level `l ≥ h` is prohibited,
every continuation objective is `-∞`, so the agent's largest continuation solution is the top
level. -/
lemma cont_top_of_Q_pos {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} ≠ 0) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩ := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hbot : ∀ ℓ, IsStopLevel F.F ℓ → (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = ⊥ := by
    intro ℓ hℓ hhℓ
    have hB : MeasurableSet {ω | φ (ℓ ω) ω = ⊤} :=
      phi_stop_measurable hφ.2.1 F hℓ (measurableSet_singleton ⊤)
    unfold agentObj
    refine eExp_eq_bot_of_ae M.P hB ?_ (ae_of_all _ fun ω hω => ?_)
    · intro h0; apply hQ
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hhℓ) h0)
      by_cases hle : h ω ≤ ℓ ω
      · right; exact hω _ hle
      · left; exact hle
    · simp only [mem_setOf_eq] at hω; rw [hω]; exact EReal.sub_top _
  have hcF : IsStopLevel F.F (fun _ => topL) := isStopLevel_const _ _
  have hopt : IsContOpt S F u φ h (fun _ => topL) :=
    ⟨hcF, ae_of_all _ fun ω => le_top' (h ω), fun ℓ' hℓ' hh' => by
      rw [hbot ℓ' hℓ' hh', hbot _ hcF (ae_of_all _ fun ω => le_top' (h ω))]⟩
  filter_upwards [hρ.2 _ hopt] with ω hω
  exact le_antisymm (le_top' _) hω

/-- If, under conditional weak dominance on the continuation event, every agent's continuation
response to `φ` coincides with the sandbox response on the continuation event, then `φ` does not
conditionally dominate the sandbox there. -/
theorem cont_noDom_of_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (heqA : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, h ω < lstar S F u (sandbox ℓbar) ω →
        contLStar S F u φ h ω = lstar S F u (sandbox ℓbar) ω) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have heq := heqA hW F u hu
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F u hu h hh)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  set W : Set Ω := A ∩ contEvent S (sandbox ℓbar) h F u with hWdef
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hWh : MeasurableSet[stopSigma F.F h] W := hAF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
  have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓsF hWh
  have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
    filter_upwards [hℓh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
      setIntegral_congr_set hB2ae]
  change ∫ ω in W, princRV M F.F ℓb ω ∂M.P < ∫ ω in W, princRV M F.F ℓs ω ∂M.P at hlt
  rw [L1, L2] at hlt
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  have : ∫ ω in W, rv M M.v ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hWm ?_
    filter_upwards [heq] with ω h1 hω
    simp only [rv]; rw [h1 hω.2]
  linarith

/-- **The adversary of the top-limit continuation case.** Suppose the agent facing `φ` always
continues to the top level, `ℓ̄ = L` a.s. on `{h < ℓ̄}`, and with positive probability on
`{h < ℓ̄}` there is a level strictly between `h` and `L`. Reveal the bad state at the first level
`τ₀` after `h`: the principal-type sandbox agent then stops at `τ₀ < L` in the bad state, which the
principal strictly prefers to continuing to `L`. This contradicts conditional weak dominance. -/
theorem cont_top_reveal {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    (hall : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩)
    (htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hN : M.P {ω | h ω < ℓbar ω ∧
      firstHit hfin (fun l => {ω' | h ω' < l}) ω < ⟨L.top, top_mem L⟩} ≠ 0) :
    False := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hτm := measurable_stop hτ
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hvW := contW_of_principal L M.hv
  -- the first level above `h`
  set Hl : L.Lvl → Set Ω := fun l => {ω' | h ω' < l} with hHldef
  have hHl : ∀ l, MeasurableSet[S.G l] (Hl l) := by
    intro l
    have e : Hl l = ⋃ k : L.Lvl, ⋃ (_ : k < l), {ω | h ω ≤ k} := by
      ext ω; simp only [hHldef, mem_setOf_eq, mem_iUnion, exists_prop]
      exact ⟨fun hl => ⟨h ω, hl, le_rfl⟩, fun ⟨k, hk, hk'⟩ => lt_of_le_of_lt hk' hk⟩
    rw [e]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      S.G.mono hk.le _ (measurableSet_stop_le hh k)
  set ρ1 : Ω → L.Lvl := firstHit hfin Hl with hρ1def
  have hρ1 : IsStopLevel S.G ρ1 := firstHit_stop hfin hHl
  have hρ1lt : ∀ ω, ρ1 ω < topL → h ω < ρ1 ω := fun ω hlt => by
    by_cases hex : ∃ k, ω ∈ Hl k
    · exact firstHit_mem hfin Hl hex
    · push_neg at hex
      rw [show ρ1 ω = topL from firstHit_none hfin Hl hex] at hlt
      exact absurd hlt (lt_irrefl _)
  set τ0 : Ω → L.Lvl := fun ω => min (ρ1 ω) (ℓbar ω) with hτ0def
  have hτ0 : IsStopLevel S.G τ0 := isStopLevel_min hρ1 hτ
  have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
  set C : Set Ω := {ω | M.θ ω = 0} with hCdef
  have hCm : MeasurableSet C := M.θ_meas (measurableSet_singleton 0)
  set F : Learning S := revealL S hfin hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hτ0F := hFG hτ0
  have hLb : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v hvprefs)
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hLb.1.1
  have hℓsm := measurable_stop hℓsF
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F hvprefs
  have hge : ∀ᵐ ω ∂M.P, τ0 ω ≤ ℓs ω := sb_ge0 hℓbar huniq hfin hvprefs hτ0 hτ0b hCm
  -- the sandbox objective
  have hobj : ∀ m, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m = ((J M M.v m : ℝ) : EReal) := fun m hm hmb => by
    rw [agentObj_sandbox F hvW hτm hm, if_pos hmb]
  have hJs := hobj ℓs hℓsF hble
  have hJopt : ∀ m, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      J M M.v m ≤ J M M.v ℓs := fun m hm hmb => by
    have := hLb.1.2 m hm
    rw [hobj m hm hmb, hJs] at this
    exact EReal.coe_le_coe_iff.1 this
  have hJlarge : ∀ m, IsStopLevel F.F m → (∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) →
      J M M.v ℓs ≤ J M M.v m → ∀ᵐ ω ∂M.P, m ω ≤ ℓs ω := fun m hm hmb hle => by
    refine hLb.2 m ⟨hm, fun ℓ' hℓ' => (hLb.1.2 ℓ' hℓ').trans ?_⟩
    rw [hJs, hobj m hm hmb]
    exact EReal.coe_le_coe_iff.2 hle
  have hbadI : ∀ {t : Ω → L.Lvl}, Measurable t → Integrable (fun ω => M.v.bad (t ω)) M.P := by
    intro t ht
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl ht hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  -- (b) informed of the bad state at `τ0`, the agent stops there
  set D' : Set Ω := C ∩ {ω | τ0 ω < ℓs ω} with hD'def
  have hD'τ : MeasurableSet[stopSigma F.F τ0] D' :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (lt_mem_stopSigma hfin hτ0F hℓsF)
  have hD's : MeasurableSet[stopSigma F.F ℓs] D' := by
    have := measurableSet_stopSigma_inter_le' hτ0F hℓsF hD'τ
    have e : D' ∩ {ω | τ0 ω ≤ ℓs ω} = D' := inter_eq_left.2 fun ω hω =>
      show τ0 ω ≤ ℓs ω from (show τ0 ω < ℓs ω from hω.2).le
    rwa [e] at this
  have hD'm : MeasurableSet D' := stopSigma_le _ _ _ hD'τ
  set m' : Ω → L.Lvl := fun ω => if ω ∈ D' then τ0 ω else ℓs ω with hm'def
  have hm' : IsStopLevel F.F m' :=
    isStopLevel_ite_mixed hτ0F hτ0F hℓsF hD'τ hD's fun ω _ => le_rfl
  have hm'b : ∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hm'def]; split_ifs
    · exact hτ0b ω
    · exact h1
  have hm'm := measurable_stop hm'
  have hI1 := integrable_rv M hvW hm'm
  have hI2 := integrable_rv M hvW hℓsm
  have hdiff : J M M.v m' - J M M.v ℓs = ∫ ω in D', (M.v.bad (τ0 ω) - M.v.bad (ℓs ω)) ∂M.P := by
    unfold J
    rw [← integral_sub hI1 hI2]
    have e : (fun ω => rv M M.v m' ω - rv M M.v ℓs ω) =
        D'.indicator (fun ω => M.v.bad (τ0 ω) - M.v.bad (ℓs ω)) := by
      ext ω
      by_cases hω : ω ∈ D'
      · rw [indicator_of_mem hω]
        have h0 : M.θ ω = 0 := hω.1
        have e1 : m' ω = τ0 ω := by simp only [hm'def, if_pos hω]
        rw [rv_zero M.v h0, rv_zero M.v h0, e1]
      · rw [indicator_of_notMem hω]
        have e1 : m' ω = ℓs ω := by simp only [hm'def, if_neg hω]
        simp only [rv, e1, sub_self]
    rw [e, integral_indicator hD'm]
  have hD'0 : M.P D' = 0 := by
    refine null_of_pos_setIntegral_nonpos hD'm
      (((hbadI (measurable_stop hτ0F)).sub (hbadI hℓsm)).integrableOn)
      (ae_of_all _ fun ω hω => sub_pos.2 (bad_lt M.hv hω.2)) ?_
    show ∫ ω in D', (M.v.bad (τ0 ω) - M.v.bad (ℓs ω)) ∂M.P ≤ 0
    rw [← hdiff]; linarith [hJopt m' hm' hm'b]
  have hCeq : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω ≤ τ0 ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD'0] with ω hω hC
    by_contra hlt
    exact hω ⟨hC, lt_of_not_ge hlt⟩
  -- the bad part of `N` has positive probability
  set N : Set Ω := {ω | h ω < ℓbar ω ∧ ρ1 ω < topL} with hNdef
  have hNG : MeasurableSet[S.G topL] N :=
    (measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)).inter
      (show MeasurableSet[S.G topL] {ω | ρ1 ω < topL} from measurable_stop_G hρ1 measurableSet_Iio)
  have hNC : M.P (N ∩ {ω | M.θ ω = 0}) ≠ 0 := pos_bad hp0 hp1 (Gtop_le_top' S _ hNG) hN
  -- (c) pasting the top level on the continuation event
  set E : Set Ω := {ω | h ω < ℓs ω} with hEdef
  have hEh : MeasurableSet[stopSigma F.F h] E := lt_mem_stopSigma hfin hhF hℓsF
  have hEs : MeasurableSet[stopSigma F.F ℓs] E := by
    have := measurableSet_stopSigma_inter_le' hhF hℓsF hEh
    have e : E ∩ {ω | h ω ≤ ℓs ω} = E := inter_eq_left.2 fun ω hω => (show h ω < ℓs ω from hω).le
    rwa [e] at this
  have hEm : MeasurableSet E := stopSigma_le _ _ _ hEh
  set m : Ω → L.Lvl := fun ω => if ω ∈ E then topL else ℓs ω with hmdef
  have hm : IsStopLevel F.F m :=
    isStopLevel_piece2 hℓsF (isStopLevel_const F.F topL) hEs (fun ω _ => le_top' _)
  have htopae := measure_eq_zero_iff_ae_notMem.1 htop
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble, htopae] with ω h1 h2
    simp only [hmdef]; split_ifs with hE
    · have hR : h ω < ℓbar ω := lt_of_lt_of_le hE h1
      have : ¬ (((ℓbar ω : L.Lvl) : ℝ) < L.top) := fun hc => h2 ⟨hR, hc⟩
      exact not_lt.1 this
    · exact h1
  have hJm : J M M.v m < J M M.v ℓs := by
    by_contra hcon
    have hle := hJlarge m hm hmb (not_lt.1 hcon)
    apply hNC
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hle, hge, hCeq] with ω h1 h2 h3
    rintro ⟨⟨hN1, hN2⟩, hC⟩
    have hhρ := hρ1lt ω hN2
    have hhτ : h ω < τ0 ω := lt_min hhρ hN1
    have hE : ω ∈ E := lt_of_lt_of_le hhτ h2
    have e1 : m ω = topL := by simp only [hmdef, if_pos hE]
    rw [e1] at h1
    have h4 : ℓs ω ≤ ρ1 ω := (h3 hC).trans (min_le_left _ _)
    exact absurd (lt_of_le_of_lt (h1.trans h4) hN2) (lt_irrefl _)
  have hI0 := integrable_rv M hvW (measurable_const : Measurable fun _ : Ω => topL)
  have hdiff2 : J M M.v m - J M M.v ℓs =
      ∫ ω in E, (rv M M.v (fun _ => topL) ω - rv M M.v ℓs ω) ∂M.P := by
    unfold J
    rw [← integral_sub (integrable_rv M hvW (measurable_stop hm)) hI2]
    have e : (fun ω => rv M M.v m ω - rv M M.v ℓs ω) =
        E.indicator (fun ω => rv M M.v (fun _ => topL) ω - rv M M.v ℓs ω) := by
      ext ω
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]
        have e1 : m ω = topL := by simp only [hmdef, if_pos hω]
        simp only [rv, e1]
      · rw [indicator_of_notMem hω]
        have e1 : m ω = ℓs ω := by simp only [hmdef, if_neg hω]
        simp only [rv, e1, sub_self]
    rw [e, integral_indicator hEm]
  have hstrict : ∫ ω in E, rv M M.v (fun _ => topL) ω ∂M.P < ∫ ω in E, rv M M.v ℓs ω ∂M.P := by
    have := hdiff2 ▸ (sub_neg.2 hJm)
    rw [integral_sub hI0.integrableOn hI2.integrableOn] at this
    linarith
  -- (d) conditional weak dominance at `(F, v)` on the whole continuation event
  have hWv := hW F M.v hvprefs univ MeasurableSet.univ
  simp only [univ_inter] at hWv
  change ∫ ω in E, princRV M F.F ℓs ω ∂M.P ≤
    ∫ ω in E, princRV M F.F (contLStar S F M.v φ h) ω ∂M.P at hWv
  have hρs := isContLStar_contLStar (hwp F M.v hvprefs h hh)
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρs.1.1
  have hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρs.1.2.1
  have L1 : ∫ ω in E, princRV M F.F ℓs ω ∂M.P = ∫ ω in E, rv M M.v ℓs ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓsF hvW hEs
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] (E ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hEh
  have hB2ae : (E ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] E := by
    filter_upwards [hℓ'h] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in E, princRV M F.F ℓ' ω ∂M.P = ∫ ω in E, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  have L3 : ∫ ω in E, rv M M.v ℓ' ω ∂M.P = ∫ ω in E, rv M M.v (fun _ => topL) ω ∂M.P := by
    refine setIntegral_congr_ae hEm ?_
    filter_upwards [hall F M.v hvprefs] with ω h1 _
    have h1' : ℓ' ω = topL := h1
    simp only [rv]; rw [h1']
  rw [L1, L2, L3] at hWv
  linarith

/-- **Theorem 3, continuation case with the top limit.** If `ℓ̄ = L` a.s. on `{h < ℓ̄}`, the sandbox
is not conditionally dominated on the continuation event by deviations without infinite
subsidies. -/
theorem cont_top_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ)
    (htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  classical
  by_cases hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0
  · exact cond_cont_noDom_nd hℓbar huniq hfin hp0 hp1 hh hφ hwp hninf
      (cont_nd_of_Q_null hfin hφ hwp hninf hh hQ)
  have hall : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩ :=
    fun F u hu => cont_top_of_Q_pos hφ hwp hh hQ F hu
  refine cont_noDom_of_eq hℓbar hfin hh hwp fun hW F u hu => ?_
  by_cases hN : M.P {ω | h ω < ℓbar ω ∧
      firstHit hfin (fun l => {ω' | h ω' < l}) ω < ⟨L.top, top_mem L⟩} = 0
  · have hNae := measure_eq_zero_iff_ae_notMem.1 hN
    filter_upwards [hall F u hu, sb_le hℓbar.1.1 F hu, hNae] with ω h1 h2 h4 hlt
    have hR : h ω < ℓbar ω := lt_of_lt_of_le hlt h2
    have hρ1 : firstHit hfin (fun l => {ω' | h ω' < l}) ω ≤ lstar S F u (sandbox ℓbar) ω :=
      (firstHit_le_iff hfin _ ω _).2 (Or.inl ⟨_, le_rfl, hlt⟩)
    have hρtop : ¬ (firstHit hfin (fun l => {ω' | h ω' < l}) ω < ⟨L.top, top_mem L⟩) :=
      fun hc => h4 ⟨hR, hc⟩
    have hls : lstar S F u (sandbox ℓbar) ω = ⟨L.top, top_mem L⟩ :=
      le_antisymm (le_top' _) ((not_lt.1 hρtop).trans hρ1)
    rw [h1, hls]
  · exact (cont_top_reveal hℓbar huniq hfin hp0 hp1 hh hwp hall htop hW hN).elim

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma firstHit_mem' (hfin : L.carrier.Finite) (R : L.Lvl → Set Ω) {ω : Ω} (hex : ∃ k, ω ∈ R k) :
    ω ∈ R (firstHit hfin R ω) := by
  rcases (firstHit_le_iff hfin R ω (firstHit hfin R ω)).1 le_rfl with ⟨k, hk, hkR⟩ | ⟨hno, _⟩
  · have h2 : firstHit hfin R ω ≤ k := (firstHit_le_iff hfin R ω k).2 (Or.inl ⟨k, le_rfl, hkR⟩)
    rwa [le_antisymm h2 hk]
  · obtain ⟨k, hk⟩ := hex; exact absurd hk (hno k)

/-! ### Integrability of the transfers on a finite technology space -/

lemma integrable_phi_const {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi S φ) (l : L.Lvl) :
    Integrable (fun ω => (φ l ω).toReal) M.P :=
  memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨fun _ => l, isStopLevel_const _ _⟩)

lemma eExp_negphi_top {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {c : Ω → L.Lvl} (hcm : Measurable (fun ω => φ (c ω) ω))
    (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) :
    eExp M.P (fun ω => -φ (c ω) ω) = ⊤ := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set B : Ω → ℝ := fun ω => ∑ l, |(φ l ω).toReal|
  have hB : Integrable B M.P := integrable_finset_sum _ fun l _ => (integrable_phi_const hφ l).abs
  have hneg : ∫⁻ ω, (-(-φ (c ω) ω)).toENNReal ∂M.P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hnt] with ω hω
    simp only [neg_neg]
    induction h : φ (c ω) ω using EReal.rec with
    | bot => simp
    | top => exact absurd h hω
    | coe x =>
      rw [EReal.real_coe_toENNReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |(φ (c ω) ω).toReal| ≤ B ω :=
        Finset.single_le_sum (f := fun l => |(φ l ω).toReal|) (fun l _ => abs_nonneg _)
          (Finset.mem_univ (c ω))
      rw [h, EReal.toReal_coe] at h1
      exact (le_abs_self x).trans h1
  have hpos : ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P = ⊤ := by
    have hDm : MeasurableSet {ω | φ (c ω) ω = ⊥} := hcm (measurableSet_singleton ⊥)
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * M.P {ω | φ (c ω) ω = ⊥} := (ENNReal.top_mul hbot).symm
      _ = ∫⁻ ω, {ω | φ (c ω) ω = ⊥}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂M.P :=
          (lintegral_indicator_const hDm _).symm
      _ ≤ ∫⁻ ω, (-φ (c ω) ω).toENNReal ∂M.P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | φ (c ω) ω = ⊥}
        · rw [Set.indicator_of_mem hω]; simp only [mem_setOf_eq] at hω; rw [hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  unfold eExp
  rw [if_neg hneg, hpos, ← EReal.coe_ennreal_toReal hneg, EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- A stopping level with finite transfers that hits an infinite subsidy with positive
probability gives the agent the objective `+∞`. -/
lemma agentObj_top {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (hu : ContW L u) {c : Ω → L.Lvl}
    (hc : IsStopLevel F.F c) (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤)
    (hbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0) : agentObj S F u φ c = ⊤ := by
  have hcm := phi_stop_measurable hφ.2.1 F hc
  rw [agentObj_eq F hu hc hcm, eExp_negphi_top hfin hφ.1 hcm hnt hbot, EReal.coe_add_top]

/-- A stopping level whose objective is not `-∞` has finite-cost a.s. -/
lemma ae_ne_top_of_obj {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (F : Learning S) (u : StatePayoff) {c : Ω → L.Lvl} (hc : IsStopLevel F.F c)
    (h : agentObj S F u φ c ≠ ⊥) : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤ := by
  by_contra hne
  apply h
  unfold agentObj
  refine eExp_eq_bot M.P (B := {ω | φ (c ω) ω = ⊤})
    (phi_stop_measurable hφ.2.1 F hc (measurableSet_singleton _)) ?_ ?_
  · rw [ae_iff] at hne; simpa only [not_not] using hne
  · intro ω hω; simp only [mem_setOf_eq] at hω; rw [hω]; exact EReal.sub_top _

/-! ### The last non-prohibited level -/

open Classical in
/-- The last level not prohibited by `φ` on the path `ω` (the lowest level if all are). -/
noncomputable def lastNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) (ω : Ω) : L.Lvl :=
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  if h : (Finset.univ.filter (fun k => φ k ω ≠ ⊤)).Nonempty then
    (Finset.univ.filter (fun k => φ k ω ≠ ⊤)).max' h else L.bot

lemma le_lastNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) {ω : Ω} {k : L.Lvl}
    (hk : φ k ω ≠ ⊤) : k ≤ lastNP hfin φ ω := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold lastNP
  split_ifs with h
  · exact Finset.le_max' _ k (by simp [hk])
  · exact absurd ⟨k, by simp [hk]⟩ h

lemma lastNP_ne_top (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) {ω : Ω}
    (hex : ∃ k, φ k ω ≠ ⊤) : φ (lastNP hfin φ ω) ω ≠ ⊤ := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  unfold lastNP
  split_ifs with h
  · have hm := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  · obtain ⟨k, hk⟩ := hex; exact absurd ⟨k, by simp [hk]⟩ h

lemma lastNP_le_iff (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) (ω : Ω) (l : L.Lvl) :
    lastNP hfin φ ω ≤ l ↔ ∀ k, l < k → φ k ω = ⊤ := by
  constructor
  · intro h k hk
    by_contra hne
    exact absurd ((le_lastNP hfin φ hne).trans h) (not_le.2 hk)
  · intro h
    by_cases hex : ∃ k, φ k ω ≠ ⊤
    · by_contra hlt
      exact lastNP_ne_top hfin φ hex (h _ (not_le.1 hlt))
    · push_neg at hex
      have : lastNP hfin φ ω = L.bot := by
        classical
        haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
        unfold lastNP
        rw [dif_neg]
        rintro ⟨k, hk⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk (hex k)
      rw [this]; exact bot_le' l

lemma measurable_lastNP (hfin : L.carrier.Finite) {m : MeasurableSpace Ω} {φ : L.Lvl → Ω → EReal}
    (hφ : ∀ l, Measurable[m] (φ l)) : Measurable[m] (lastNP hfin φ) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hle : ∀ i : L.Lvl, MeasurableSet[m] {ω | lastNP hfin φ ω ≤ i} := by
    intro i
    have e : {ω | lastNP hfin φ ω ≤ i} = ⋂ k : L.Lvl, {ω | i < k → φ k ω = ⊤} := by
      ext ω; simp only [mem_setOf_eq, mem_iInter, lastNP_le_iff]
    rw [e]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : i < k
    · simp only [hk, true_implies]; exact hφ k (measurableSet_singleton ⊤)
    · simp only [hk, false_implies, setOf_true]; exact @MeasurableSet.univ _ m
  refine measurable_of_val (measurable_val_of_le fun r => ?_)
  rcases stop_real_le (lastNP hfin φ) r with ⟨i, _, heq⟩ | heq
  · rw [heq]; exact hle i
  · rw [heq]; exact @MeasurableSet.empty _ m

/-! ### The mixture learning process: omniscient on `Z`, principal's information (plus `P`)
off `Z` -/

/-- The σ-algebra generated by the measurable subsets of `Z` and the event `P`. -/
def zpSig (Z P : Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom ({B | MeasurableSet B ∧ B ⊆ Z} ∪ {P})

lemma zpSig_le {Z P : Set Ω} (hP : MeasurableSet P) : zpSig Z P ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun B hB => ?_
  rcases hB with ⟨hB, -⟩ | hB
  · exact hB
  · rw [mem_singleton_iff.1 hB]; exact hP

/-- The mixture filtration `F_l = G_l ∨ σ({B ⊆ Z}) ∨ σ(P)`. -/
def mixF (S : Setting M L) (Z P : Set Ω) (hP : MeasurableSet P) : Filtration L.Lvl m0 :=
  ⟨fun l => S.G l ⊔ zpSig Z P, fun _ _ hij => sup_le_sup_right (S.G.mono hij) _,
    fun l => sup_le (S.G.le l) (zpSig_le hP)⟩

/-- The mixture learning process. -/
def mixL (S : Setting M L) (hfin : L.carrier.Finite) (Z P : Set Ω) (hP : MeasurableSet P) :
    Learning S :=
  ⟨mixF S Z P hP, rc_of_finite hfin _, fun _ => le_sup_left⟩

lemma mixF_sub {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {B : Set Ω}
    (hB : MeasurableSet B) (hBZ : B ⊆ Z) : MeasurableSet[mixF S Z P hP l] B :=
  (le_sup_right : zpSig Z P ≤ S.G l ⊔ zpSig Z P) _
    (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hB, hBZ⟩))

lemma mixF_P {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) :
    MeasurableSet[mixF S Z P hP l] P :=
  (le_sup_right : zpSig Z P ≤ S.G l ⊔ zpSig Z P) _
    (MeasurableSpace.measurableSet_generateFrom (Or.inr rfl))

lemma mixF_G {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {B : Set Ω}
    (hB : MeasurableSet[S.G l] B) : MeasurableSet[mixF S Z P hP l] B :=
  (le_sup_left : S.G l ≤ S.G l ⊔ zpSig Z P) _ hB

lemma isStopLevel_mix_of_G {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P}
    {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) : IsStopLevel (mixF S Z P hP) τ :=
  isStopLevel_iff.2 fun i => mixF_G i (measurableSet_stop_le hτ i)

open Classical in
/-- Pasting an arbitrary measurable level on `Z` with a mixture stopping level off `Z`. -/
lemma isStopLevel_paste {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P}
    (hZ : MeasurableSet Z) {c₁ c₂ : Ω → L.Lvl} (h₁ : Measurable c₁)
    (h₂ : IsStopLevel (mixF S Z P hP) c₂) :
    IsStopLevel (mixF S Z P hP) (fun ω => if ω ∈ Z then c₁ ω else c₂ ω) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | (if ω ∈ Z then c₁ ω else c₂ ω) ≤ i} =
      (Z ∩ {ω | c₁ ω ≤ i}) ∪ (Zᶜ ∩ {ω | c₂ ω ≤ i}) := by
    ext ω; by_cases hω : ω ∈ Z <;> simp [hω]
  rw [e]
  refine MeasurableSet.union (mixF_sub i (hZ.inter (measurableSet_le h₁ measurable_const))
    inter_subset_left) (MeasurableSet.inter ?_ (measurableSet_stop_le h₂ i))
  exact (mixF_sub (S := S) (hP := hP) i hZ subset_rfl).compl

/-! ### Cells: off `Z` the mixture information is the principal's -/

/-- Events that agree on the cell `K` with an `m`-measurable event. -/
def cellSig (m : MeasurableSpace Ω) (K : Set Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ G, MeasurableSet[m] G ∧ A ∩ K = G ∩ K
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, by simp⟩
  measurableSet_compl A := by
    rintro ⟨G, hG, e⟩
    refine ⟨Gᶜ, hG.compl, ?_⟩
    ext ω
    have := congrArg (fun X => ω ∈ X) e
    simp only [mem_inter_iff, eq_iff_iff] at this
    simp only [mem_inter_iff, mem_compl_iff]
    tauto
  measurableSet_iUnion f hf := by
    choose G hG e using hf
    refine ⟨⋃ i, G i, MeasurableSet.iUnion hG, ?_⟩
    rw [iUnion_inter, iUnion_inter]
    exact iUnion_congr e

lemma mixF_le_cell {S : Setting M L} {Z P : Set Ω} {hP : MeasurableSet P} (l : L.Lvl) {K : Set Ω}
    (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P ∨ Disjoint K P) : mixF S Z P hP l ≤ cellSig (S.G l) K := by
  refine sup_le (fun A hA => ⟨A, hA, rfl⟩) (MeasurableSpace.generateFrom_le fun B hB => ?_)
  rcases hB with ⟨_, hBZ⟩ | hB
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hKZ hω.2 (hBZ hω.1)
  · rw [mem_singleton_iff.1 hB]
    rcases hKP with h | h
    · exact ⟨univ, @MeasurableSet.univ _ (S.G l), by rw [univ_inter, inter_eq_right.2 h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (S.G l), by rw [empty_inter, inter_comm, h.inter_eq]⟩

/-- On a cell `K ⊆ Zᶜ` inside `P` or `Pᶜ`, a mixture stopping level agrees with a
`G`-stopping level. -/
lemma cell_rep {S : Setting M L} (hfin : L.carrier.Finite) {Z P : Set Ω} {hP : MeasurableSet P}
    {K : Set Ω} (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P ∨ Disjoint K P) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (mixF S Z P hP) ℓ) :
    ∃ τ, IsStopLevel S.G τ ∧ ∀ ω ∈ K, ℓ ω = τ ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hc : ∀ l, ∃ G, MeasurableSet[S.G l] G ∧ {ω | ℓ ω ≤ l} ∩ K = G ∩ K := fun l =>
    mixF_le_cell l hKZ hKP _ (measurableSet_stop_le hℓ l)
  choose G hG e using hc
  set R : L.Lvl → Set Ω := fun l => ⋃ k, ⋃ (_ : k ≤ l), G k
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => S.G.mono hk _ (hG k)
  refine ⟨firstHit hfin R, firstHit_stop hfin hR, fun ω hω => (firstHit_eq hfin fun l => ?_).symm⟩
  have hk : ∀ k, ℓ ω ≤ k ↔ ω ∈ G k := fun k => by
    have := congrArg (fun X => ω ∈ X) (e k)
    simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff, hω, and_true] at this
    exact this
  simp only [R, mem_iUnion, exists_prop]
  constructor
  · intro h; exact ⟨l, le_rfl, (hk l).1 h⟩
  · rintro ⟨k, hkl, hkG⟩; exact ((hk k).2 hkG).trans hkl

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `P(B ∩ {ξ < c}) = P(B) c` for `B` observable by the principal or determined by the state. -/
lemma realMeas_inter_xi (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G] B)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    M.P.real (B ∩ {ω | ξ ω < c}) = M.P.real B * c := by
  have hMg : MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G ≤ m0 :=
    sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)
  have h := integral_mul_xi S hξ hind (h := B.indicator 1)
    (Measurable.indicator (m := MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G)
      (measurable_const (a := (1 : ℝ))) hB) c
  rw [realMeas_xi M hξ hmap hc0 hc1, integral_indicator_one (hMg _ hB)] at h
  rw [← h, ← integral_indicator_one (s := B ∩ {ω | ξ ω < c})
    ((hMg _ hB).inter (hξ measurableSet_Iio))]
  congr 1
  funext ω
  rw [inter_indicator_one]; rfl

lemma ae_exists_ne_top {φ : L.Lvl → Ω → EReal} (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0) :
    ∀ᵐ ω ∂M.P, ∃ k, φ k ω ≠ ⊤ := by
  rw [ae_iff]; simpa only [not_exists, not_not] using hQ0

open Classical in
/-- **The infinite-subsidy regime under the mixture learning process.** If `φ` grants an infinite
subsidy with positive probability at some principal stopping level and does not prohibit every
level, then under the learning process that is omniscient on `Z = {ξ < ε}` (and sees the
principal's information together with `P` off `Z`), the agent's largest optimal stopping level
is the last non-prohibited level on `Z`, has finite transfers, and lies above every mixture
stopping level with finite transfers off `Z`. -/
theorem mix_regime {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {P : Set Ω} (hP : MeasurableSet P)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl}
    (hℓ : IsLStar S (mixL S hfin {ω | ξ ω < ε} P hP) u φ ℓ)
    {ρ : Ω → L.Lvl} (hρ : IsStopLevel (mixF S {ω | ξ ω < ε} P hP) ρ)
    (hρf : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → φ (ρ ω) ω ≠ ⊤) :
    (∀ᵐ ω ∂M.P, ξ ω < ε → ℓ ω = lastNP hfin φ ω) ∧ (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧
      (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set F : Learning S := mixL S hfin Z P hP with hFdef
  set A : Set Ω := {ω | φ (s ω) ω = ⊥} with hAdef
  set lam : Ω → L.Lvl := lastNP hfin φ with hlam
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    phi_stop_meas_G hφ.2.1 hs (measurableSet_singleton ⊥)
  have hAMg := set_Mg S hAG
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  have hlamm : Measurable lam := measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.le l) le_rfl
  have hsm := measurable_stop hs
  -- the two halves of `Z`
  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  set Z2 : Set Ω := {ω | ε / 2 ≤ ξ ω ∧ ξ ω < ε} with hZ2
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hZ2m : MeasurableSet Z2 :=
    (measurableSet_le measurable_const hξ).inter (measurableSet_lt hξ measurable_const)
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hsb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind hAMg (by linarith) (by linarith)
  have hAZ : M.P.real (A ∩ Z) = M.P.real A * ε := realMeas_inter_xi S hξ hmap hind hAMg hε0.le hε1
  have hA2 : M.P.real (A ∩ Z2) = M.P.real A * (ε / 2) := by
    have e : A ∩ Z = (A ∩ Z1) ∪ (A ∩ Z2) := by
      ext ω; simp only [hZdef, hZ1, hZ2, mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨ha, hz⟩
        by_cases h : ξ ω < ε / 2
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, not_lt.1 h, hz⟩
      · rintro (⟨ha, h⟩ | ⟨ha, -, h⟩)
        · exact ⟨ha, by linarith⟩
        · exact ⟨ha, h⟩
    have hd : Disjoint (A ∩ Z1) (A ∩ Z2) := by
      rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨-, h2, -⟩
      simp only [hZ1, mem_setOf_eq] at h1; linarith
    have := measureReal_union (μ := M.P) hd (hAm.inter hZ2m)
    rw [← e, hAZ, hA1] at this
    linarith
  have hpos : ∀ T : Set Ω, MeasurableSet T → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      M.P (A ∩ T) ≠ 0 := by
    intro T _ hT h0
    have : M.P.real (A ∩ T) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hT] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  have hex := ae_exists_ne_top hQ0
  -- the candidates
  let c : Set Ω → Ω → L.Lvl := fun T ω => if ω ∈ Z then (if ω ∈ A ∩ T then s ω else lam ω) else ρ ω
  have hcF : ∀ T, MeasurableSet T → IsStopLevel F.F (c T) := fun T hT =>
    isStopLevel_paste hZm (Measurable.ite (hAm.inter hT) hsm hlamm) hρ
  have hcopt : ∀ T, MeasurableSet T → T ⊆ Z → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      agentObj S F u φ (c T) = ⊤ := by
    intro T hT hTZ hTr
    refine agentObj_top hfin hφ F hu (hcF T hT) ?_ ?_
    · filter_upwards [hex, hρf] with ω hω hωρ
      by_cases hz : ω ∈ Z
      · by_cases ha : ω ∈ A ∩ T
        · simp only [c, if_pos hz, if_pos ha]
          have : φ (s ω) ω = ⊥ := ha.1
          rw [this]; exact bot_ne_top
        · simp only [c, if_pos hz, if_neg ha]; exact lastNP_ne_top hfin φ hω
      · simp only [c, if_neg hz]
        exact hωρ (not_lt.1 hz)
    · refine fun h0 => hpos T hT hTr (measure_mono_null (fun ω hω => ?_) h0)
      have hz : ω ∈ Z := hTZ hω.2
      simp only [c, mem_setOf_eq, if_pos hz, if_pos hω]
      exact hω.1
  have hZ1Z : Z1 ⊆ Z := fun ω (h : ξ ω < ε / 2) => show ξ ω < ε by linarith
  have hZ2Z : Z2 ⊆ Z := fun ω h => h.2
  have hc1 := hcopt Z1 hZ1m hZ1Z hA1
  have hc2 := hcopt Z2 hZ2m hZ2Z hA2
  have hle : ∀ T, MeasurableSet T → agentObj S F u φ (c T) = ⊤ → ∀ᵐ ω ∂M.P, c T ω ≤ ℓ ω :=
    fun T hT htop => hℓ.2 _ ⟨hcF T hT, fun ℓ' _ => by rw [htop]; exact le_top⟩
  have hl1 := hle Z1 hZ1m hc1
  have hl2 := hle Z2 hZ2m hc2
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hc1 ▸ hℓ.1.2 _ (hcF Z1 hZ1m))
  have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)
  refine ⟨?_, hfin', ?_⟩
  · filter_upwards [hl1, hl2, hfin'] with ω h1 h2 hf hz
    have hzZ : ω ∈ Z := hz
    refine le_antisymm (le_lastNP hfin φ hf) ?_
    by_cases hz1 : ω ∈ Z1
    · have hn : ω ∉ A ∩ Z2 := fun h => by
        have := h.2.1; simp only [hZ1, mem_setOf_eq] at hz1; linarith
      simp only [c, if_pos hzZ, if_neg hn] at h2
      exact h2
    · have hn : ω ∉ A ∩ Z1 := fun h => hz1 h.2
      simp only [c, if_pos hzZ, if_neg hn] at h1
      exact h1
  · filter_upwards [hl1] with ω h1 hz
    have hz' : ω ∉ Z := fun h => absurd h (not_lt.2 hz)
    simp only [c, if_neg hz'] at h1
    exact h1

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `σ(θ) ∨ G_L`. -/
abbrev MgS (S : Setting M L) : MeasurableSpace Ω :=
  MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G

lemma MgS_le (S : Setting M L) : MgS S ≤ m0 := sup_le M.θ_meas.comap_le (Filtration.top'_le S.G)

lemma G_le_MgS (S : Setting M L) (l : L.Lvl) : S.G l ≤ MgS S := by
  unfold MgS Filtration.top'
  exact (le_iSup (fun l => S.G l) l).trans le_sup_right

lemma meas_MgS_of_stop {S : Setting M L} {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) :
    Measurable[MgS S] τ :=
  (measurable_stop_G hτ).mono ((Gtop_le_top' S).trans le_sup_right) le_rfl

lemma meas_MgS_lastNP {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : Measurable[MgS S] (lastNP hfin φ) :=
  measurable_lastNP hfin fun l => (hφ.1 l).mono (G_le_MgS S l) le_rfl

lemma measurable_rv_MgS (S : Setting M L) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[MgS S] ℓ) : Measurable[MgS S] (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  have hθ := θ_meas_Mg S
  exact (hθ.mul ha).add ((measurable_const.sub hθ).mul hb)

lemma integral_xi_ind (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ} (hf : Measurable[MgS S] f) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ ω, {ω | ξ ω < c}.indicator f ω ∂M.P = c * ∫ ω, f ω ∂M.P := by
  have h := integral_mul_xi S hξ hind hf c
  rw [realMeas_xi M hξ hmap hc0 hc1] at h
  rw [mul_comm, ← h]
  congr 1; funext ω
  by_cases hω : ξ ω < c <;> simp [Set.indicator, hω]

lemma J_paste (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {w : StatePayoff} (hw : ContW L w) {ℓ1 ℓ2 : Ω → L.Lvl} (h1 : Measurable[MgS S] ℓ1)
    (h2 : Measurable[MgS S] ℓ2) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    J M w (fun ω => if ξ ω < c then ℓ1 ω else ℓ2 ω) = c * J M w ℓ1 + (1 - c) * J M w ℓ2 := by
  haveI := M.isProb
  have hm1 := measurable_rv_MgS S hw h1
  have hm2 := measurable_rv_MgS S hw h2
  have hi1 : Integrable (rv M w ℓ1) M.P := integrable_rv M hw (h1.mono (MgS_le S) le_rfl)
  have hi2 : Integrable (rv M w ℓ2) M.P := integrable_rv M hw (h2.mono (MgS_le S) le_rfl)
  have hZ : MeasurableSet {ω | ξ ω < c} := hξ measurableSet_Iio
  have e : rv M w (fun ω => if ξ ω < c then ℓ1 ω else ℓ2 ω) = fun ω =>
      {ω | ξ ω < c}.indicator (rv M w ℓ1) ω +
        (rv M w ℓ2 ω - {ω | ξ ω < c}.indicator (rv M w ℓ2) ω) := by
    funext ω; by_cases hω : ξ ω < c <;> simp [rv, Set.indicator, hω]
  unfold J
  rw [e]
  rw [integral_add (f := fun ω => {ω | ξ ω < c}.indicator (rv M w ℓ1) ω)
    (g := fun ω => rv M w ℓ2 ω - {ω | ξ ω < c}.indicator (rv M w ℓ2) ω)
    (hi1.indicator hZ) (hi2.sub (hi2.indicator hZ)),
    integral_sub hi2 (hi2.indicator hZ), integral_xi_ind S hξ hmap hind hm1 hc0 hc1,
    integral_xi_ind S hξ hmap hind hm2 hc0 hc1]
  ring

lemma null_of_xi_ge (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MgS S] B) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h : M.P (B ∩ {ω | c ≤ ξ ω}) = 0) : M.P B = 0 := by
  have hBm : MeasurableSet B := MgS_le S _ hB
  have hl := lintegral_mul_xi S hξ hind (f := B.indicator 1)
    (Measurable.indicator (m := MgS S) (measurable_const (a := (1 : ℝ≥0∞))) hB) c
  rw [xi_ge M hξ hmap hc0 hc1.le] at hl
  have e : ∫⁻ ω, B.indicator 1 ω * {ω | c ≤ ξ ω}.indicator 1 ω ∂M.P = M.P (B ∩ {ω | c ≤ ξ ω}) := by
    rw [← lintegral_indicator_one (s := B ∩ {ω | c ≤ ξ ω}) (hBm.inter (hξ measurableSet_Ici))]
    congr 1; funext ω; rw [inter_indicator_one]; rfl
  rw [e, h, lintegral_indicator_one hBm] at hl
  have hne : ENNReal.ofReal (1 - c) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact (mul_eq_zero.1 hl.symm).resolve_right hne

lemma nonpos_of_eps {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * b ≤ ε * a) : b ≤ 0 := by
  by_contra hb; push_neg at hb
  have hd : 0 < 2 * (|a| + b + 1) := by positivity
  set ε := b / (2 * (|a| + b + 1)) with hεdef
  have hε0 : 0 < ε := div_pos hb hd
  have hε1 : ε < 1 := by rw [hεdef, div_lt_one hd]; linarith [abs_nonneg a]
  have h1 := h ε hε0 hε1
  have h2 : ε * (|a| + b) ≤ b / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num)]
    nlinarith [abs_nonneg a]
  have h3 : ε * a ≤ ε * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hε0.le
  nlinarith

lemma J_congr_ae {w : StatePayoff} {ℓ ℓ' : Ω → L.Lvl} (h : ℓ =ᵐ[M.P] ℓ') :
    J M w ℓ = J M w ℓ' :=
  integral_congr_ae (h.mono fun ω hω => by simp only [rv, hω])

lemma v_prefs (M : Model Ω) : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

/-- The sandbox lets the agent `u = v` reach any feasible stopping level below `ℓ̄`. -/
lemma sb_lb {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) (F : Learning S)
    {m : Ω → L.Lvl} (hm : IsStopLevel F.F m) (hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω) :
    J M M.v m ≤ outcome S F M.v (sandbox ℓbar) := by
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hℓbar
  obtain ⟨hL, he⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F M.v (v_prefs M))
  have h1 := hL.1.2 m hm
  rw [agentObj_sandbox F hvW hτm hm, if_pos hmle, agentObj_sandbox F hvW hτm hL.1.1] at h1
  rw [he, payVal_eq M hL.1.1 hvW]
  split_ifs at h1 with hc
  · exact EReal.coe_le_coe_iff.1 h1
  · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)

/-- The first non-prohibited level, a principal stopping level. -/
noncomputable def firstNP (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) : Ω → L.Lvl :=
  firstHit hfin (fun l => {ω | φ l ω ≠ ⊤})

lemma firstNP_stop {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : IsStopLevel S.G (firstNP hfin φ) :=
  firstHit_stop hfin fun l => (hφ.1 l (measurableSet_singleton ⊤)).compl

lemma firstNP_fin (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0) : ∀ᵐ ω ∂M.P, φ (firstNP hfin φ ω) ω ≠ ⊤ :=
  (ae_exists_ne_top hQ0).mono fun ω h => firstHit_mem' hfin (fun l => {ω | φ l ω ≠ ⊤}) h

/-- **Step 1 core.** Under the mixture learning process with `P = ∅`, the agent's choice off `Z`
is the largest finite-cost principal stopping level `τ`, and the principal obtains
`ε J(λ) + (1-ε) J(τ)`. -/
theorem mix_kappa {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ τ, IsStopLevel S.G τ ∧ (∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤) ∧
      (∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ τ ω) ∧
      outcome S (mixL S hfin {ω | ξ ω < ε} ∅ MeasurableSet.empty) M.v φ =
        ε * J M M.v (lastNP hfin φ) + (1 - ε) * J M M.v τ := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set F : Learning S := mixL S hfin {ω | ξ ω < ε} ∅ MeasurableSet.empty with hF
  obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F M.v (v_prefs M))
  set ℓ := lstar S F M.v φ with hℓdef
  have hρ0 := firstNP_stop hfin hφ.1
  have reg := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind hε0 hε1.le MeasurableSet.empty hvW hL
    (isStopLevel_mix_of_G hρ0) ((firstNP_fin hfin hQ0).mono fun ω h _ => h)
  obtain ⟨τ, hτ, hτeq⟩ := cell_rep hfin (Z := {ω | ξ ω < ε}) (P := ∅)
    (hP := MeasurableSet.empty) (K := {ω | ε ≤ ξ ω})
    (fun ω (h : ε ≤ ξ ω) (h' : ξ ω < ε) => absurd h' (not_lt.2 h))
    (Or.inr (disjoint_empty _)) hL.1.1
  have hτMg := meas_MgS_of_stop hτ
  -- `τ` has finite cost
  have hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    have hBm : MeasurableSet[MgS S] {ω | φ (τ ω) ω = ⊤} :=
      ((Gtop_le_top' S).trans le_sup_right) _ (phi_stop_meas_G hφ.2.1 hτ (measurableSet_singleton ⊤))
    have h0 : M.P ({ω | φ (τ ω) ω = ⊤} ∩ {ω | ε ≤ ξ ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 reg.2.1)
      simp only [mem_setOf_eq, not_not]
      rw [hτeq ω hω.2]; exact hω.1
    have := null_of_xi_ge S hξ hmap hind hBm hε0.le hε1 h0
    rw [ae_iff]; simpa only [not_not] using this
  refine ⟨τ, hτ, hτf, fun ρ hρ hρf => ?_, ?_⟩
  · have reg' := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind hε0 hε1.le MeasurableSet.empty hvW hL
      (isStopLevel_mix_of_G hρ) (hρf.mono fun ω h _ => h)
    have hBm : MeasurableSet[MgS S] {ω | τ ω < ρ ω} :=
      measurableSet_lt (meas_MgS_of_stop hτ) (meas_MgS_of_stop hρ)
    have h0 : M.P ({ω | τ ω < ρ ω} ∩ {ω | ε ≤ ξ ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 reg'.2.2)
      simp only [mem_setOf_eq, _root_.not_imp]
      refine ⟨hω.2, ?_⟩
      rw [hτeq ω hω.2]; exact not_le.2 hω.1
    have := null_of_xi_ge S hξ hmap hind hBm hε0.le hε1 h0
    rw [ae_iff]; simpa only [not_le] using this
  · rw [he, payVal_eq M hL.1.1 hvW, ← J_paste S hξ hmap hind hvW (meas_MgS_lastNP hfin hφ.1) hτMg
      hε0.le hε1.le]
    refine J_congr_ae ?_
    filter_upwards [reg.1] with ω h1
    by_cases hω : ξ ω < ε
    · simp only [if_pos hω]; exact h1 hω
    · simp only [if_neg hω]; exact hτeq ω (not_lt.1 hω)

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

open Classical in
/-- The omniscient sandbox plan: stop at once in the bad state, at `ℓ̄` in the good state. -/
noncomputable def omniPlan (M : Model Ω) (ℓbar : Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => if M.θ ω = 1 then ℓbar ω else L.bot

lemma omniPlan_le (ℓbar : Ω → L.Lvl) (ω : Ω) : omniPlan M ℓbar ω ≤ ℓbar ω := by
  unfold omniPlan; split_ifs
  · exact le_rfl
  · exact bot_le' _

lemma omniPlan_MgS {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    Measurable[MgS S] (omniPlan M ℓbar) := by
  classical
  exact Measurable.ite (m := MgS S) (θ_meas_Mg S (measurableSet_singleton 1))
    (meas_MgS_of_stop hℓbar) measurable_const

/-- **Step 1.** Under dominance, `ℓ̄` is the largest principal stopping level with finite
transfers, and it has finite transfers itself. -/
theorem step1 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ) :
    (∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω) ∧
      (∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) := by
  classical
  have hvW := contW_of_principal L M.hv
  obtain ⟨κ, hκ, hκf, hκmax, -⟩ :=
    mix_kappa hfin hφ hs hsb hQ0 hξ hmap hind (ε := 1 / 2) (by norm_num) (by norm_num)
  have hmo := omniPlan_MgS (S := S) hℓbar.1.1
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * (J M M.v ℓbar - J M M.v κ) ≤
      ε * (J M M.v (lastNP hfin φ) - J M M.v (omniPlan M ℓbar)) := by
    intro ε h0 h1
    obtain ⟨τ, hτ, hτf, hτmax, hout⟩ := mix_kappa hfin hφ hs hsb hQ0 hξ hmap hind h0 h1
    have heq : J M M.v τ = J M M.v κ := J_congr_ae (by
      filter_upwards [hτmax κ hκ hκf, hκmax τ hτ hτf] with ω a b
      exact le_antisymm b a)
    set F : Learning S := mixL S hfin {ω | ξ ω < ε} ∅ MeasurableSet.empty with hF
    have hm : IsStopLevel F.F (fun ω => if ω ∈ {ω | ξ ω < ε} then omniPlan M ℓbar ω else ℓbar ω) :=
      isStopLevel_paste (hP := MeasurableSet.empty) (hξ measurableSet_Iio)
        (hmo.mono (MgS_le S) le_rfl) (isStopLevel_mix_of_G (hP := MeasurableSet.empty) hℓbar.1.1)
    have hmle : ∀ᵐ ω ∂M.P,
        (fun ω => if ω ∈ {ω | ξ ω < ε} then omniPlan M ℓbar ω else ℓbar ω) ω ≤ ℓbar ω :=
      ae_of_all _ fun ω => by
        by_cases hω : ω ∈ {ω | ξ ω < ε}
        · simp only [if_pos hω]; exact omniPlan_le ℓbar ω
        · simp only [if_neg hω]; exact le_rfl
    have h1' := sb_lb hℓbar.1.1 F hm hmle
    have h2 := hdom F M.v (v_prefs M)
    rw [hout, heq] at h2
    have e : J M M.v (fun ω => if ω ∈ {ω | ξ ω < ε} then omniPlan M ℓbar ω else ℓbar ω) =
        ε * J M M.v (omniPlan M ℓbar) + (1 - ε) * J M M.v ℓbar :=
      J_paste S hξ hmap hind hvW hmo (meas_MgS_of_stop hℓbar.1.1) h0.le h1.le
    rw [e] at h1'
    nlinarith
  have hb := nonpos_of_eps hineq
  have hκopt : IsPrincipalOpt S κ := by
    refine ⟨hκ, fun ℓ' hℓ' => ?_⟩
    have := hℓbar.1.2 ℓ' hℓ'
    rw [payVal_eq M hℓ' hvW, payVal_eq M hℓbar.1.1 hvW] at this
    rw [payVal_eq M hℓ' hvW, payVal_eq M hκ hvW]
    linarith
  have hκeq : κ =ᵐ[M.P] ℓbar := huniq κ ℓbar hκopt hℓbar.1
  refine ⟨fun ρ hρ hρf => ?_, ?_⟩
  · filter_upwards [hκmax ρ hρ hρf, hκeq] with ω h1 h2
    rw [← h2]; exact h1
  · filter_upwards [hκf, hκeq] with ω h1 h2
    rw [← h2]; exact h1

/-- **Step 2.** Under dominance, `ℓ̄` stops at once almost surely: revealing the state off `Z`
leaves the agent's choice at `ℓ̄`, while the sandbox lets an informed agent stop at once in the
bad state. -/
theorem step2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    (hmax : ∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω)
    (hℓf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) :
    ∀ᵐ ω ∂M.P, ℓbar ω = L.bot := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hmo := omniPlan_MgS (S := S) hℓbar.1.1
  set P : Set Ω := {ω | M.θ ω = 1} with hPdef
  have hP : MeasurableSet P := M.θ_meas (measurableSet_singleton 1)
  have hPMg : MeasurableSet[MgS S] P := θ_meas_Mg S (measurableSet_singleton 1)
  -- a finite cost on one state transfers to the other
  have hfinG : ∀ τ, IsStopLevel S.G τ → (B : Set Ω) → MeasurableSet[MgS S] B →
      (∀ ω ∈ B, M.θ ω = 1) ∨ (∀ ω ∈ B, M.θ ω = 0) →
      M.P ({ω | φ (τ ω) ω = ⊤} ∩ B) = 0 → ((∀ ω, M.θ ω = 1 → ω ∈ B) ∨ (∀ ω, M.θ ω = 0 → ω ∈ B)) →
      ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    intro τ hτ B _ _ h0 hcov
    have hA : MeasurableSet[Filtration.top' S.G] {ω | φ (τ ω) ω = ⊤} :=
      (Gtop_le_top' S) _ (phi_stop_meas_G hφ.2.1 hτ (measurableSet_singleton ⊤))
    rw [ae_iff]; simp only [not_not]
    by_contra hne
    rcases hcov with h | h
    · refine pos_good hp0 hA hne (measure_mono_null (fun ω (hω : ω ∈ {ω | φ (τ ω) ω = ⊤} ∩
        {ω | M.θ ω = 1}) => ?_) h0)
      exact ⟨hω.1, h ω hω.2⟩
    · refine pos_bad hp0 hp1 hA hne (measure_mono_null (fun ω (hω : ω ∈ {ω | φ (τ ω) ω = ⊤} ∩
        {ω | M.θ ω = 0}) => ?_) h0)
      exact ⟨hω.1, h ω hω.2⟩
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * (J M M.v (omniPlan M ℓbar) - J M M.v ℓbar) ≤
      ε * (J M M.v (lastNP hfin φ) - J M M.v (omniPlan M ℓbar)) := by
    intro ε h0 h1
    set F : Learning S := mixL S hfin {ω | ξ ω < ε} P hP with hF
    obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F M.v (v_prefs M))
    set ℓ := lstar S F M.v φ with hℓdef
    have reg := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind h0 h1.le hP hvW hL
      (isStopLevel_mix_of_G hℓbar.1.1) (hℓf.mono fun ω h _ => h)
    obtain ⟨τ1, hτ1, e1⟩ := cell_rep hfin (Z := {ω | ξ ω < ε}) (P := P) (hP := hP)
      (K := {ω | ε ≤ ξ ω} ∩ P) (fun ω h h' => absurd (show ξ ω < ε from h') (not_lt.2 h.1))
      (Or.inl inter_subset_right) hL.1.1
    obtain ⟨τ0, hτ0, e0⟩ := cell_rep hfin (Z := {ω | ξ ω < ε}) (P := P) (hP := hP)
      (K := {ω | ε ≤ ξ ω} ∩ Pᶜ) (fun ω h h' => absurd (show ξ ω < ε from h') (not_lt.2 h.1))
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hL.1.1
    have hnull : ∀ τ, IsStopLevel S.G τ → ∀ K : Set Ω, MeasurableSet[MgS S] K →
        (∀ ω ∈ {ω | ε ≤ ξ ω} ∩ K, ℓ ω = τ ω) →
        M.P ({ω | φ (τ ω) ω = ⊤} ∩ K) = 0 := by
      intro τ hτ K hK hKe
      have hBm : MeasurableSet[MgS S] ({ω | φ (τ ω) ω = ⊤} ∩ K) :=
        (((Gtop_le_top' S).trans le_sup_right) _
          (phi_stop_meas_G hφ.2.1 hτ (measurableSet_singleton ⊤))).inter hK
      refine null_of_xi_ge S hξ hmap hind hBm h0.le h1 (measure_mono_null (fun ω hω => ?_)
        (ae_iff.1 reg.2.1))
      simp only [mem_setOf_eq, not_not]
      rw [hKe ω ⟨hω.2, hω.1.2⟩]; exact hω.1.1
    have hτ1f := hfinG τ1 hτ1 P hPMg (Or.inl fun ω h => h)
      (hnull τ1 hτ1 P hPMg e1) (Or.inl fun ω h => h)
    have hτ0f := hfinG τ0 hτ0 Pᶜ hPMg.compl
      (Or.inr fun ω h => (M.θ_binary ω).resolve_right h)
      (hnull τ0 hτ0 Pᶜ hPMg.compl e0)
      (Or.inr fun ω h (h' : M.θ ω = 1) => by rw [h] at h'; exact zero_ne_one h')
    have hℓeq : ℓ =ᵐ[M.P] fun ω => if ξ ω < ε then lastNP hfin φ ω else ℓbar ω := by
      filter_upwards [reg.1, reg.2.2, hmax τ1 hτ1 hτ1f, hmax τ0 hτ0 hτ0f] with ω ha hc h1' h0'
      by_cases hω : ξ ω < ε
      · simp only [if_pos hω]; exact ha hω
      · simp only [if_neg hω]
        have hge := hc (not_lt.1 hω)
        by_cases hp : ω ∈ P
        · rw [e1 ω ⟨not_lt.1 hω, hp⟩] at hge ⊢; exact le_antisymm h1' hge
        · rw [e0 ω ⟨not_lt.1 hω, hp⟩] at hge ⊢; exact le_antisymm h0' hge
    have hout : outcome S F M.v φ = ε * J M M.v (lastNP hfin φ) + (1 - ε) * J M M.v ℓbar := by
      rw [he, payVal_eq M hL.1.1 hvW, J_congr_ae hℓeq]
      exact J_paste S hξ hmap hind hvW (meas_MgS_lastNP hfin hφ.1) (meas_MgS_of_stop hℓbar.1.1)
        h0.le h1.le
    have hm : IsStopLevel F.F (omniPlan M ℓbar) := by
      refine isStopLevel_iff.2 fun i => ?_
      have e : {ω | omniPlan M ℓbar ω ≤ i} = (P ∩ {ω | ℓbar ω ≤ i}) ∪ Pᶜ := by
        ext ω
        simp only [omniPlan, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, hPdef]
        by_cases hθ : M.θ ω = 1
        · simp [hθ]
        · simp only [hθ, if_false, false_and, not_false_eq_true, or_true, iff_true]
          exact bot_le' i
      rw [e]
      exact ((mixF_P i).inter (mixF_G i (measurableSet_stop_le hℓbar.1.1 i))).union
        (mixF_P (S := S) (Z := {ω | ξ ω < ε}) (hP := hP) i).compl
    have h1' := sb_lb hℓbar.1.1 F hm (ae_of_all _ (omniPlan_le ℓbar))
    have h2 := hdom F M.v (v_prefs M)
    rw [hout] at h2
    nlinarith
  have hb := nonpos_of_eps hineq
  -- the gain of the omniscient plan vanishes, so `ℓ̄ = bot` in the bad state
  set g : Ω → ℝ := fun ω => rv M M.v (omniPlan M ℓbar) ω - rv M M.v ℓbar ω with hg
  have hgnn : ∀ ω, 0 ≤ g ω := fun ω => by
    rcases M.θ_binary ω with h | h
    · have h1 : M.θ ω ≠ 1 := by rw [h]; norm_num
      have e : omniPlan M ℓbar ω = L.bot := by simp only [omniPlan, if_neg h1]
      simp only [hg, rv_zero (M := M) M.v h, e]
      exact sub_nonneg.2 (bad_le M.hv (bot_le' _))
    · have e : omniPlan M ℓbar ω = ℓbar ω := by simp only [omniPlan, if_pos h]
      simp only [hg, rv, e, sub_self, le_refl]
  have hgi : Integrable g M.P :=
    (integrable_rv M hvW (hmo.mono (MgS_le S) le_rfl)).sub
      (integrable_rv M hvW (measurable_stop hℓbar.1.1))
  have hint : ∫ ω, g ω ∂M.P = 0 := by
    have e : ∫ ω, g ω ∂M.P = J M M.v (omniPlan M ℓbar) - J M M.v ℓbar := by
      unfold J
      exact integral_sub (integrable_rv M hvW (hmo.mono (MgS_le S) le_rfl))
        (integrable_rv M hvW (measurable_stop hℓbar.1.1))
    have := integral_nonneg (f := g) (μ := M.P) (fun ω => hgnn ω)
    linarith
  have hg0 : g =ᵐ[M.P] 0 := (integral_eq_zero_iff_of_nonneg hgnn hgi).1 hint
  have hA : MeasurableSet[Filtration.top' S.G] {ω | ℓbar ω ≠ L.bot} :=
    (Gtop_le_top' S) _ ((measurable_stop_G hℓbar.1.1) (measurableSet_singleton _)).compl
  rw [ae_iff]
  by_contra hne
  refine pos_bad hp0 hp1 hA (by simpa only [ne_eq] using hne) (measure_mono_null ?_ (ae_iff.1 hg0))
  intro ω ⟨hω, hθ⟩
  simp only [mem_setOf_eq] at hω hθ ⊢
  have h1 : M.θ ω ≠ 1 := by rw [hθ]; norm_num
  have e : omniPlan M ℓbar ω = L.bot := by simp only [omniPlan, if_neg h1]
  simp only [hg, rv_zero (M := M) M.v hθ, e, Pi.zero_apply]
  have hlt : L.bot < ℓbar ω := lt_of_le_of_ne (bot_le' _) (Ne.symm hω)
  linarith [bad_lt M.hv hlt]

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Step 3.** Under dominance with `ℓ̄ = bot`, every level above the bottom is prohibited:
an agent who learns that the state is bad and that a later level is open is pushed above the
bottom by the infinite subsidy elsewhere, which costs the principal. -/
theorem step3 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    (hsb : M.P {ω | φ (s ω) ω = ⊥} ≠ 0) (hQ0 : M.P {ω | ∀ l, φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    (hdom : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      outcome S F u (sandbox ℓbar) ≤ outcome S F u φ)
    (hmax : ∀ ρ, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ ℓbar ω)
    (hℓf : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤) (hbot : ∀ᵐ ω ∂M.P, ℓbar ω = L.bot) :
    ∀ᵐ ω ∂M.P, lastNP hfin φ ω = L.bot := by
  classical
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set lam := lastNP hfin φ with hlam
  have hlamMg := meas_MgS_lastNP (S := S) hfin hφ.1
  set D : Set Ω := {ω | L.bot < lam ω} with hD
  set C : Set Ω := D ∩ {ω | M.θ ω = 0} with hC
  have hDMg : MeasurableSet[MgS S] D := measurableSet_lt measurable_const hlamMg
  have hCMg : MeasurableSet[MgS S] C := hDMg.inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hCm : MeasurableSet C := MgS_le S _ hCMg
  set R : L.Lvl → Set Ω := fun l => {ω | L.bot < l ∧ φ l ω ≠ ⊤} with hR
  have hRm : ∀ l, MeasurableSet[S.G l] (R l) := fun l => by
    by_cases hl : L.bot < l
    · have : R l = {ω | φ l ω ≠ ⊤} := by ext ω; simp [hR, hl]
      rw [this]; exact (hφ.1.1 l (measurableSet_singleton ⊤)).compl
    · have : R l = ∅ := by ext ω; simp [hR, hl]
      rw [this]; exact @MeasurableSet.empty _ (S.G l)
  set ρ := firstHit hfin R with hρdef
  have hρ : IsStopLevel S.G ρ := firstHit_stop hfin hRm
  have hex := ae_exists_ne_top hQ0
  have hρD : ∀ᵐ ω ∂M.P, ω ∈ D → L.bot < ρ ω ∧ φ (ρ ω) ω ≠ ⊤ := by
    filter_upwards [hex] with ω hω hd
    exact firstHit_mem' hfin R ⟨lam ω, hd, lastNP_ne_top hfin φ hω⟩
  have hφbot : ∀ᵐ ω ∂M.P, φ L.bot ω ≠ ⊤ := by
    filter_upwards [hℓf, hbot] with ω h1 h2; rwa [h2] at h1
  -- the principal's loss on `C`
  obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
  set k : Ω → ℝ := C.indicator (fun ω => M.v.bad L.bot - M.v.bad (ρ ω)) with hk
  have hkMg : Measurable[MgS S] k :=
    Measurable.indicator (m := MgS S)
      (measurable_const.sub (measurable_comp_lvl (meas_MgS_of_stop hρ) hvW.2)) hCMg
  have hknn : ∀ ω, 0 ≤ k ω := fun ω => by
    simp only [hk, Set.indicator]; split_ifs
    · exact sub_nonneg.2 (bad_le M.hv (bot_le' _))
    · exact le_rfl
  have hki : Integrable k M.P := Integrable.of_bound (hkMg.mono (MgS_le S) le_rfl).aestronglyMeasurable
    (Cb + Cb) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      simp only [hk, Set.indicator]; split_ifs
      · exact le_trans (abs_sub _ _) (add_le_add (hCb _) (hCb _))
      · simp only [abs_zero]; linarith [(abs_nonneg _).trans (hCb L.bot)])
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * ∫ ω, k ω ∂M.P ≤
      ε * (J M M.v lam - J M M.v (fun _ => L.bot)) := by
    intro ε h0 h1
    set F : Learning S := mixL S hfin {ω | ξ ω < ε} C hCm with hF
    obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F M.v (v_prefs M))
    set ℓ := lstar S F M.v φ with hℓdef
    set ρ' : Ω → L.Lvl := fun ω => if ω ∈ C then ρ ω else L.bot with hρ'def
    have hρ' : IsStopLevel (mixF S {ω | ξ ω < ε} C hCm) ρ' := by
      refine isStopLevel_iff.2 fun i => ?_
      have e : {ω | ρ' ω ≤ i} = (C ∩ {ω | ρ ω ≤ i}) ∪ Cᶜ := by
        ext ω
        by_cases hω : ω ∈ C
        · simp [hρ'def, hω]
        · simp only [hρ'def, hω, if_false, mem_setOf_eq, mem_union, mem_inter_iff, false_and,
            mem_compl_iff, not_false_eq_true, or_true, iff_true]
          exact bot_le' i
      rw [e]
      exact ((mixF_P i).inter (mixF_G i (measurableSet_stop_le hρ i))).union
        (mixF_P (S := S) (Z := {ω | ξ ω < ε}) (hP := hCm) i).compl
    have hρ'f : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → φ (ρ' ω) ω ≠ ⊤ := by
      filter_upwards [hρD, hφbot] with ω h1 h2 _
      by_cases hω : ω ∈ C
      · simp only [hρ'def, if_pos hω]; exact (h1 hω.1).2
      · simp only [hρ'def, if_neg hω]; exact h2
    have reg := mix_regime hfin hφ hs hsb hQ0 hξ hmap hind h0 h1.le hCm hvW hL hρ' hρ'f
    obtain ⟨τ0, hτ0, e0⟩ := cell_rep hfin (Z := {ω | ξ ω < ε}) (P := C) (hP := hCm)
      (K := {ω | ε ≤ ξ ω} ∩ Cᶜ) (fun ω h h' => absurd (show ξ ω < ε from h') (not_lt.2 h.1))
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hL.1.1
    have hτ0f : ∀ᵐ ω ∂M.P, φ (τ0 ω) ω ≠ ⊤ := by
      have hA : MeasurableSet[Filtration.top' S.G] {ω | φ (τ0 ω) ω = ⊤} :=
        (Gtop_le_top' S) _ (phi_stop_meas_G hφ.2.1 hτ0 (measurableSet_singleton ⊤))
      have hBm : MeasurableSet[MgS S] ({ω | φ (τ0 ω) ω = ⊤} ∩ Cᶜ) :=
        ((le_sup_right : Filtration.top' S.G ≤ MgS S) _ hA).inter hCMg.compl
      have h00 : M.P ({ω | φ (τ0 ω) ω = ⊤} ∩ Cᶜ) = 0 := by
        refine null_of_xi_ge S hξ hmap hind hBm h0.le h1 (measure_mono_null (fun ω hω => ?_)
          (ae_iff.1 reg.2.1))
        simp only [mem_setOf_eq, not_not]
        rw [e0 ω ⟨hω.2, hω.1.2⟩]; exact hω.1.1
      rw [ae_iff]; simp only [not_not]
      by_contra hne
      refine pos_good hp0 hA hne (measure_mono_null (fun ω (hω : ω ∈ {ω | φ (τ0 ω) ω = ⊤} ∩
        {ω | M.θ ω = 1}) => ?_) h00)
      refine ⟨hω.1, fun hc => ?_⟩
      have h2 : M.θ ω = 0 := hc.2
      have h3 : M.θ ω = 1 := hω.2
      rw [h3] at h2; exact one_ne_zero h2
    have hτ0b : ∀ᵐ ω ∂M.P, τ0 ω = L.bot := by
      filter_upwards [hmax τ0 hτ0 hτ0f, hbot] with ω a b
      exact le_antisymm (b ▸ a) (bot_le' _)
    set hfun : Ω → ℝ := fun ω => rv M M.v (fun ω => if ξ ω < ε then lam ω else L.bot) ω -
      ({ω | ξ ω < ε}ᶜ).indicator k ω with hfundef
    have hle : ∀ᵐ ω ∂M.P, rv M M.v ℓ ω ≤ hfun ω := by
      filter_upwards [reg.1, reg.2.2, hτ0b] with ω ha hc hb0
      by_cases hω : ξ ω < ε
      · have hnz : ω ∉ {ω | ξ ω < ε}ᶜ := fun h => h hω
        simp only [hfundef, rv, if_pos hω, indicator_of_notMem hnz, sub_zero, ha hω]
        exact le_rfl
      · have hz : ω ∈ {ω | ξ ω < ε}ᶜ := hω
        by_cases hcω : ω ∈ C
        · have hθ : M.θ ω = 0 := hcω.2
          have hge : ρ ω ≤ ℓ ω := by
            have := hc (not_lt.1 hω); simp only [hρ'def, if_pos hcω] at this; exact this
          rw [rv_zero (M := M) M.v hθ]
          simp only [hfundef, rv_zero (M := M) M.v hθ, if_neg hω, indicator_of_mem hz, hk,
            indicator_of_mem hcω]
          linarith [bad_le M.hv hge]
        · have heq : ℓ ω = L.bot := (e0 ω ⟨not_lt.1 hω, hcω⟩).trans hb0
          simp only [hfundef, rv, if_neg hω, indicator_of_mem hz, hk, indicator_of_notMem hcω,
            sub_zero, heq, le_refl]
    have hpm : Measurable (fun ω => if ξ ω < ε then lam ω else L.bot) :=
      Measurable.ite (hξ measurableSet_Iio) (hlamMg.mono (MgS_le S) le_rfl) measurable_const
    have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
    have hcompl : ∫ ω, ({ω | ξ ω < ε}ᶜ).indicator k ω ∂M.P = (1 - ε) * ∫ ω, k ω ∂M.P := by
      have e : ({ω | ξ ω < ε}ᶜ).indicator k = fun ω => k ω - {ω | ξ ω < ε}.indicator k ω := by
        funext ω; by_cases hω : ξ ω < ε
        · have hnz : ω ∉ {ω | ξ ω < ε}ᶜ := fun h => h hω
          simp [indicator_of_notMem hnz, hω]
        · have hz : ω ∈ {ω | ξ ω < ε}ᶜ := hω
          simp [indicator_of_mem hz, hω]
      rw [e, integral_sub hki (hki.indicator hZ), integral_xi_ind S hξ hmap hind hkMg h0.le h1.le]
      ring
    have hJp := J_paste S hξ hmap hind hvW hlamMg (measurable_const (a := L.bot)) h0.le h1.le
    have hint : ∫ ω, hfun ω ∂M.P = ε * J M M.v lam + (1 - ε) * J M M.v (fun _ => L.bot) -
        (1 - ε) * ∫ ω, k ω ∂M.P := by
      rw [hfundef, integral_sub (integrable_rv M hvW hpm)
        ((hki.indicator hZ.compl)), hcompl]
      unfold J at hJp ⊢
      rw [hJp]
    have hJℓ : J M M.v ℓ ≤ ∫ ω, hfun ω ∂M.P :=
      integral_mono_ae (integrable_rv M hvW (measurable_stop hL.1.1))
        ((integrable_rv M hvW hpm).sub (hki.indicator hZ.compl)) hle
    have hout : outcome S F M.v φ = J M M.v ℓ := by rw [he, payVal_eq M hL.1.1 hvW]
    have hsbJ := sb_lb hℓbar.1.1 F (isStopLevel_const _ L.bot) (ae_of_all _ fun ω => bot_le' _)
    have h2 := hdom F M.v (v_prefs M)
    rw [hout] at h2
    nlinarith
  have hk0 : ∫ ω, k ω ∂M.P ≤ 0 := nonpos_of_eps hineq
  have hkae : k =ᵐ[M.P] 0 :=
    (integral_eq_zero_iff_of_nonneg hknn hki).1 (le_antisymm hk0 (integral_nonneg hknn))
  have hC0 : M.P C = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hkae.and hρD))
    simp only [mem_setOf_eq, not_and_or]
    by_cases h : L.bot < ρ ω ∧ φ (ρ ω) ω ≠ ⊤
    · left
      simp only [hk, indicator_of_mem hω, Pi.zero_apply]
      linarith [bad_lt M.hv h.1]
    · right; exact fun h' => h (h' hω.1)
  have hDtop : MeasurableSet[Filtration.top' S.G] D :=
    measurableSet_lt measurable_const (measurable_lastNP hfin (m := Filtration.top' S.G)
      fun l => (hφ.1.1 l).mono (by unfold Filtration.top'; exact le_iSup (fun l => S.G l) l) le_rfl)
  have hD0 : M.P D = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 hDtop hne hC0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD0] with ω hω
  exact le_antisymm (not_lt.1 hω) (bot_le' _)

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma eExp_negphi_ne_bot {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) {c : Ω → L.Lvl} (hnt : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) :
    eExp M.P (fun ω => -φ (c ω) ω) ≠ ⊥ := by
  classical
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  set B : Ω → ℝ := fun ω => ∑ l, |(φ l ω).toReal|
  have hB : Integrable B M.P := integrable_finset_sum _ fun l _ => (integrable_phi_const hφ l).abs
  have hneg : ∫⁻ ω, (-(-φ (c ω) ω)).toENNReal ∂M.P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hnt] with ω hω
    simp only [neg_neg]
    induction h : φ (c ω) ω using EReal.rec with
    | bot => simp
    | top => exact absurd h hω
    | coe x =>
      rw [EReal.real_coe_toENNReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |(φ (c ω) ω).toReal| ≤ B ω :=
        Finset.single_le_sum (f := fun l => |(φ l ω).toReal|) (fun l _ => abs_nonneg _)
          (Finset.mem_univ (c ω))
      rw [h, EReal.toReal_coe] at h1
      exact (le_abs_self x).trans h1
  unfold eExp
  rw [if_neg hneg, ← EReal.coe_ennreal_toReal hneg]
  exact sub_ne_bot' _ _

/-- **Step 4.** If `ℓ̄` and the last non-prohibited level both equal the bottom level, every
agent stops at the bottom under both mechanisms. -/
theorem step4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlam : ∀ᵐ ω ∂M.P, lastNP hfin φ ω = L.bot) (hbot : ∀ᵐ ω ∂M.P, ℓbar ω = L.bot)
    (hφbot : ∀ᵐ ω ∂M.P, φ L.bot ω ≠ ⊤) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) : outcome S F u φ = outcome S F u (sandbox ℓbar) := by
  classical
  have hvW := contW_of_principal L M.hv
  have hu' := contW_of_prefs L M.hv hu
  have hb : IsStopLevel F.F (fun _ => L.bot) := isStopLevel_const _ _
  -- under `φ`
  obtain ⟨hL, he⟩ := outcome_spec (hφ.2.2 F u hu)
  have hobj_b : agentObj S F u φ (fun _ => L.bot) ≠ ⊥ := by
    rw [agentObj_eq F hu' hb (phi_stop_measurable hφ.2.1 F hb), ne_eq, EReal.add_eq_bot_iff]
    push_neg
    exact ⟨EReal.coe_ne_bot _, eExp_negphi_ne_bot hfin hφ.1 hφbot⟩
  have hobj : agentObj S F u φ (lstar S F u φ) ≠ ⊥ := fun h =>
    hobj_b (le_bot_iff.1 (h ▸ hL.1.2 _ hb))
  have hfin' := ae_ne_top_of_obj hφ F u hL.1.1 hobj
  have heq1 : lstar S F u φ =ᵐ[M.P] fun _ => L.bot := by
    filter_upwards [hfin', hlam] with ω h1 h2
    exact le_antisymm ((le_lastNP hfin φ h1).trans h2.le) (bot_le' _)
  -- under the sandbox
  have hτm := measurable_stop hℓbar.1.1
  obtain ⟨hL', he'⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar.1.1).2.2 F u hu)
  have h1 := hL'.1.2 _ hb
  rw [agentObj_sandbox F hu' hτm hb, if_pos (ae_of_all _ fun ω => bot_le' _),
    agentObj_sandbox F hu' hτm hL'.1.1] at h1
  split_ifs at h1 with hc
  · have heq2 : lstar S F u (sandbox ℓbar) =ᵐ[M.P] fun _ => L.bot := by
      filter_upwards [hc, hbot] with ω h1 h2
      exact le_antisymm (h2 ▸ h1) (bot_le' _)
    rw [he, he', payVal_eq M hL.1.1 hvW, payVal_eq M hL'.1.1 hvW, J_congr_ae heq1,
      J_congr_ae heq2]
  · exact absurd (le_bot_iff.1 h1) (EReal.coe_ne_bot _)

/-- **Theorem 2, infinite subsidies (some level is open almost surely).** A mechanism that grants
an infinite subsidy with positive probability at some principal stopping level, and does not
prohibit every level, does not dominate the sandbox. -/
theorem undom_infsub_q0null {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ ¬ NoInfSubsidy S φ ∧ M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} = 0 ∧
      Dominates S φ (sandbox ℓbar) := by
  rintro ⟨φ, hφ, hninf, hQ0, hdom, F1, u1, hu1, hlt⟩
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  simp only [NoInfSubsidy, not_forall] at hninf
  obtain ⟨s, hs, hsb⟩ := hninf
  have hsb' : M.P {ω | φ (s ω) ω = ⊥} ≠ 0 := by
    rw [ae_iff] at hsb; simpa only [ne_eq, not_not] using hsb
  obtain ⟨hmax, hℓf⟩ := step1 hℓbar huniq hfin hφ hs hsb' hQ0 hξ hmap hind hdom
  have hbot := step2 hℓbar hfin hp0 hp1 hφ hs hsb' hQ0 hξ hmap hind hdom hmax hℓf
  have hlam := step3 hℓbar hfin hp0 hp1 hφ hs hsb' hQ0 hξ hmap hind hdom hmax hℓf hbot
  have hφbot : ∀ᵐ ω ∂M.P, φ L.bot ω ≠ ⊤ := by
    filter_upwards [hℓf, hbot] with ω h1 h2; rwa [h2] at h1
  rw [step4 hℓbar hfin hφ hlam hbot hφbot F1 hu1] at hlt
  exact lt_irrefl _ hlt

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- On a finite technology space, the transfer at a stopping level is measurable with respect to
the stopped σ-algebra. -/
lemma phi_mem_stopSigma (hfin : L.carrier.Finite) {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφm : ∀ l, Measurable[S.G l] (φ l)) (F : Learning S) {κ : Ω → L.Lvl}
    (hκ : IsStopLevel F.F κ) {T : Set EReal} (hT : MeasurableSet T) :
    MeasurableSet[stopSigma F.F κ] {ω | φ (κ ω) ω ∈ T} := by
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have e : {ω | φ (κ ω) ω ∈ T} = ⋃ j : L.Lvl, ({ω | κ ω = j} ∩ {ω | φ j ω ∈ T}) := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨κ ω, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [e]
  refine MeasurableSet.iUnion fun j => ?_
  have hj : MeasurableSet[stopSigma F.F κ] {ω | κ ω = j} :=
    measurable_stopSigma hκ (measurableSet_singleton j)
  have hjF : MeasurableSet[F.F j] {ω | κ ω = j} := by
    have := measurableSet_stopSigma_inter hκ hj j
    rwa [show {ω | κ ω = j} ∩ {ω | κ ω ≤ j} = {ω | κ ω = j} from
      inter_eq_left.2 fun ω (hω : κ ω = j) => le_of_eq hω] at this
  have hY : MeasurableSet[F.F j] {ω | φ j ω ∈ T} := F.finer j _ (hφm j hT)
  refine measurableSet_stopSigma_of (le_iSup_F F.F j (hjF.inter hY)) fun i => ?_
  by_cases hji : j ≤ i
  · rw [show {ω | κ ω = j} ∩ {ω | φ j ω ∈ T} ∩ {ω | κ ω ≤ i} =
        {ω | κ ω = j} ∩ {ω | φ j ω ∈ T} from inter_eq_left.2 fun ω hω => by
          have h1 : κ ω = j := hω.1
          show κ ω ≤ i
          rw [h1]; exact hji]
    exact F.F.mono hji _ (hjF.inter hY)
  · rw [show {ω | κ ω = j} ∩ {ω | φ j ω ∈ T} ∩ {ω | κ ω ≤ i} = ∅ from
      eq_empty_of_forall_notMem fun ω hω => by
        have h1 : κ ω = j := hω.1.1
        have h2 : κ ω ≤ i := hω.2
        rw [h1] at h2; exact hji h2]
    exact @MeasurableSet.empty _ (F.F i)

/-- With no infinite subsidy at a `G`-stopping level, the expected transfer `E[-φ_ℓ]` is not
`+∞`. -/
lemma eExp_negphi_ne_top_ae {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhi S φ)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) (hnb : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊥) :
    eExp M.P (fun ω => -φ (ℓ ω) ω) ≠ ⊤ := by
  haveI := M.isProb
  have hD : Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.2.2.memLp ⟨ℓ, hℓ⟩)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (-φ (ℓ ω) ω).toENNReal ≤ ENNReal.ofReal |(φ (ℓ ω) ω).toReal| := by
    filter_upwards [hnb] with ω hω
    induction h : φ (ℓ ω) ω using EReal.rec with
    | bot => exact absurd h hω
    | top => simp
    | coe x =>
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
      exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  exact (hD.abs.lintegral_lt_top).ne

lemma coe_add_ne_top (x : ℝ) {e : EReal} (he : e ≠ ⊤) : (x : EReal) + e ≠ ⊤ := by
  induction e using EReal.rec with
  | bot => simp
  | top => exact absurd rfl he
  | coe y => rw [← EReal.coe_add]; exact EReal.coe_ne_top _

/-- If a.s. some level `l ≥ h` is not prohibited, every continuation solution has an objective
above `-∞`. -/
lemma obj_ne_bot_Q {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) (F : Learning S) {u : StatePayoff}
    (huW : ContW L u) {ℓ : Ω → L.Lvl} (hℓ : IsContOpt S F u φ h ℓ) : agentObj S F u φ ℓ ≠ ⊥ := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set Rh : L.Lvl → Set Ω := fun l => {ω | h ω ≤ l ∧ φ l ω ≠ ⊤}
  have hRh : ∀ l, MeasurableSet[S.G l] (Rh l) := fun l =>
    (measurableSet_stop_le hh l).inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ρ : Ω → L.Lvl := firstHit hfin Rh
  have hρG : IsStopLevel S.G ρ := firstHit_stop hfin hRh
  have hρF : IsStopLevel F.F ρ :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρG i)
  have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rh k
    · exact (firstHit_mem hfin Rh hex).1
    · push_neg at hex; rw [show ρ ω = topL from firstHit_none hfin Rh hex]; exact le_top' _
  have hρfin : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    have hex : ∃ k, ω ∈ Rh k := by
      by_contra hno; push_neg at hno
      exact hω fun l hl => by
        by_contra hne; exact hno l ⟨hl, hne⟩
    exact (firstHit_mem hfin Rh hex).2
  have hge := hℓ.2.2 ρ hρF (ae_of_all _ hρh)
  rw [agentObj_eq F huW hρF (phi_stop_measurable hφ.2.1 F hρF)] at hge
  intro hbot
  rw [hbot, le_bot_iff, EReal.add_eq_bot_iff] at hge
  rcases hge with h1 | h1
  · exact EReal.coe_ne_bot _ h1
  · exact eExp_negphi_ne_bot hfin hφ.1 hρfin h1

/-- **Capturing an infinite subsidy.** If a finite-cost stopping level `κ ≥ h` hits an infinite
subsidy with positive probability, the largest continuation solution lies above `κ`. -/
lemma ge_of_botcap {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (F : Learning S) {u : StatePayoff} (huW : ContW L u)
    {h ℓ κ : Ω → L.Lvl} (hℓ : IsContLStar S F u φ h ℓ) (hκ : IsStopLevel F.F κ)
    (hκh : ∀ᵐ ω ∂M.P, h ω ≤ κ ω) (hκfin : ∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤)
    (hκbot : M.P {ω | φ (κ ω) ω = ⊥} ≠ 0) :
    ∀ᵐ ω ∂M.P, κ ω ≤ ℓ ω := by
  classical
  have hℓF := hℓ.1.1
  have hobjκ : agentObj S F u φ κ = ⊤ := agentObj_top hfin hφ F huW hκ hκfin hκbot
  have hobjℓ : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hobjκ ▸ hℓ.1.2.2 κ hκ hκh)
  have hℓfin : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓF (by rw [hobjℓ]; exact top_ne_bot)
  set A : Set Ω := {ω | κ ω ≤ ℓ ω} ∩ {ω | φ (κ ω) ω ∈ ({⊥}ᶜ : Set EReal)} with hAdef
  have hA : MeasurableSet[stopSigma F.F κ] A :=
    (le_mem_stopSigma hfin hκ hℓF).inter
      (phi_mem_stopSigma hfin hφ.1.1 F hκ (measurableSet_singleton ⊥).compl)
  set c : Ω → L.Lvl := fun ω => if ω ∈ A then ℓ ω else κ ω with hcdef
  have hc : IsStopLevel F.F c := by convert isStopLevel_piece hκ hℓF hA fun ω hω => hω.1
  have hch : ∀ᵐ ω ∂M.P, h ω ≤ c ω := by
    filter_upwards [hκh, hℓ.1.2.1] with ω h1 h2
    simp only [c]; split_ifs <;> assumption
  have hcfin : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤ := by
    filter_upwards [hκfin, hℓfin] with ω h1 h2
    simp only [c]; split_ifs <;> assumption
  have hcbot : M.P {ω | φ (c ω) ω = ⊥} ≠ 0 := by
    refine fun h0 => hκbot (measure_mono_null (fun ω hω => ?_) h0)
    have hω' : φ (κ ω) ω = ⊥ := hω
    have hnA : ω ∉ A := fun hA' => hA'.2 (mem_singleton_iff.2 hω')
    show φ (c ω) ω = ⊥
    simp only [c, if_neg hnA]; exact hω'
  have hcopt : IsContOpt S F u φ h c :=
    ⟨hc, hch, fun ℓ' h' hh' => by rw [agentObj_top hfin hφ F huW hc hcfin hcbot]; exact le_top⟩
  filter_upwards [hℓ.2 c hcopt] with ω hω
  by_cases hωA : ω ∈ A
  · exact hωA.1
  · simp only [c, if_neg hωA] at hω; exact hω

/-- **Reduction of the reachable-subsidy continuation case.** Given the structure of a deviation
that weakly conditionally dominates the sandbox (hard limit after `ℓ̄` and no level strictly
between `h` and `ℓ̄`, on `{h < ℓ̄}`) and, when the principal's information alone cannot capture an
infinite subsidy, the flatness `φ_{ℓ̄} ≤ φ_h`, the deviation does not conditionally dominate. -/
theorem cont_reach_final {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hK1 : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ᵐ ω ∂M.P, h ω < ℓbar ω → (∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
        (∀ l : L.Lvl, h ω < l → ℓbar ω ≤ l))
    (hK2 : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      (∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) →
      (∀ c, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) → (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) →
        M.P {ω | φ (c ω) ω = ⊥} = 0) →
      ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  classical
  refine cont_noDom_of_eq hℓbar hfin hh hwp fun hW F u hu => ?_
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have huW := contW_of_prefs L M.hv hu
  have hstr := hK1 hW
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩ with hG0
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hhF := hFG hh
  have hτF := hFG hτ
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) :=
    isContLStar_contLStar (hwp F u hu h hh)
  set ℓ := contLStar S F u φ h with hℓdef
  have hℓF : IsStopLevel F.F ℓ := hρs.1.1
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω := hρs.1.2.1
  have hℓfin : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓF (obj_ne_bot_Q hfin hφ hh hQ F huW hρs.1)
  have hℓle : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓ ω ≤ ℓbar ω := by
    filter_upwards [hstr, hℓfin] with ω h1 h2 hB
    by_contra hlt; push_neg at hlt
    exact h2 ((h1 hB).1 _ hlt)
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hsble := sb_le hτ F hu
  have hℓbE : ∀ᵐ ω ∂M.P, h ω < ℓb ω → ℓb ω = ℓbar ω ∧ h ω < ℓbar ω := by
    filter_upwards [hstr, hsble] with ω h1 h2 hE
    have hB : h ω < ℓbar ω := lt_of_lt_of_le hE h2
    exact ⟨le_antisymm h2 ((h1 hB).2 _ hE), hB⟩
  suffices hsuff : ∀ᵐ ω ∂M.P, h ω < ℓb ω → ℓbar ω ≤ ℓ ω by
    filter_upwards [hsuff, hℓbE, hℓle] with ω h1 h2 h3 hE
    obtain ⟨e, hB⟩ := h2 hE
    rw [e]; exact le_antisymm (h3 hB) (h1 hE)
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) :=
    isContLStar_contLStar (hwp G0 u hu h hh)
  have hκeq := cond_noInfo_cont hℓbar huniq hfin hh hwp hW hu
  by_cases hT : ∃ c, IsStopLevel S.G c ∧ (∀ᵐ ω ∂M.P, h ω ≤ c ω) ∧
      (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) ∧ M.P {ω | φ (c ω) ω = ⊥} ≠ 0
  · -- an infinite subsidy can be captured with the principal's information
    obtain ⟨c, hcG, hch, hcfin, hcbot⟩ := hT
    set κ := contLStar S G0 u φ h with hκdef
    have hκG : IsStopLevel S.G κ := hρc.1.1
    have hobjc : agentObj S G0 u φ c = ⊤ := agentObj_top hfin hφ G0 huW hcG hcfin hcbot
    have hobjκ : agentObj S G0 u φ κ = ⊤ := top_le_iff.1 (hobjc ▸ hρc.1.2.2 c hcG hch)
    have hκfin : ∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤ :=
      ae_ne_top_of_obj hφ G0 u hκG (by rw [hobjκ]; exact top_ne_bot)
    have hκbot : M.P {ω | φ (κ ω) ω = ⊥} ≠ 0 := by
      intro h0
      have hnb : ∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊥ := by
        rw [ae_iff]; simpa only [not_not] using h0
      have hne := eExp_negphi_ne_top_ae hφ.1 hκG hnb
      rw [agentObj_eq G0 huW hκG (phi_stop_measurable hφ.2.1 G0 hκG)] at hobjκ
      exact coe_add_ne_top _ hne hobjκ
    have hge := ge_of_botcap hfin hφ F huW hρs (hFG hκG) hρc.1.2.1 hκfin hκbot
    filter_upwards [hge, hκeq, hsble] with ω h1 h2 h3 hE
    have hB : h ω < ℓbar ω := lt_of_lt_of_le hE h3
    rw [← h2 hB]; exact h1
  · -- no infinite subsidy can be captured with the principal's information
    push_neg at hT
    have hN : ∀ c, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) → (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) →
        M.P {ω | φ (c ω) ω = ⊥} = 0 := fun c hc h1 h2 => hT c hc h1 h2
    have hF3 : ∀ᵐ ω ∂M.P, h ω < ℓbar ω →
        φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
      have hκfin : ∀ᵐ ω ∂M.P, φ (contLStar S G0 u φ h ω) ω ≠ ⊤ :=
        ae_ne_top_of_obj hφ G0 u hρc.1.1 (obj_ne_bot_Q hfin hφ hh hQ G0 huW hρc.1)
      filter_upwards [hκfin, hκeq, hstr] with ω h1 h2 h3 hB
      exact ⟨by rw [← h2 hB]; exact h1, (h3 hB).1⟩
    have hflat := hK2 hW hF3 hN
    set W : Set Ω := {ω | h ω < ℓb ω} ∩ {ω | h ω = ℓ ω} ∩ {ω | h ω < ℓbar ω} with hWdef
    have hWh : MeasurableSet[stopSigma F.F h] W :=
      ((lt_mem_stopSigma hfin hhF hℓbF).inter (eq_mem_stopSigma hfin hhF hℓF)).inter
        (stopSigma_le_of_le F.finer h _ (lt_mem_stopSigma hfin hh hτ))
    have hWℓ : MeasurableSet[stopSigma F.F ℓ] W :=
      stopSigma_of_eq_on hhF hWh fun ω hω => hω.1.2.symm
    have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
      have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
      rwa [show W ∩ {ω | h ω ≤ ℓb ω} = W from
        inter_eq_left.2 fun ω hω => show h ω ≤ ℓb ω from le_of_lt hω.1.1] at this
    set ℓ2 : Ω → L.Lvl := fun ω => if ω ∈ W then ℓbar ω else ℓ ω with hℓ2def
    have hℓ2F : IsStopLevel F.F ℓ2 :=
      isStopLevel_ite_mixed hhF hτF hℓF hWh hWℓ fun ω hω => le_of_lt hω.2
    set m : Ω → L.Lvl := fun ω => if ω ∈ W then h ω else ℓb ω with hmdef
    have hmF : IsStopLevel F.F m :=
      isStopLevel_ite_mixed hhF hhF hℓbF hWh hWb fun ω hω => le_rfl
    have hℓ2h : ∀ᵐ ω ∂M.P, h ω ≤ ℓ2 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [ℓ2]; split_ifs with hw
      · exact le_of_lt hw.2
      · exact h1
    have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hsble] with ω h1
      simp only [m]; split_ifs with hw
      · exact le_of_lt hw.2
      · exact h1
    have hJm : J M u m ≤ J M u ℓb := by
      have := hLb.1.2 m hmF
      rw [agentObj_sandbox F huW (measurable_stop hτ) hmF, if_pos hmle,
        agentObj_sandbox F huW (measurable_stop hτ) hℓbF, if_pos hsble] at this
      exact EReal.coe_le_coe_iff.1 this
    have hJ : J M u ℓ ≤ J M u ℓ2 := by
      have hdiff : (fun ω => rv M u ℓ2 ω - rv M u ℓ ω) =ᵐ[M.P]
          (fun ω => rv M u ℓb ω - rv M u m ω) := by
        filter_upwards [hℓbE] with ω hb
        by_cases hw : ω ∈ W
        · have e1 : ℓ ω = h ω := hw.1.2.symm
          have e2 : ℓb ω = ℓbar ω := (hb hw.1.1).1
          simp only [ℓ2, m, if_pos hw, rv, e1, e2]
        · simp only [ℓ2, m, rv, if_neg hw, sub_self]
      have i1 := integrable_rv M huW (measurable_stop hℓ2F)
      have i2 := integrable_rv M huW (measurable_stop hℓF)
      have i3 := integrable_rv M huW (measurable_stop hℓbF)
      have i4 := integrable_rv M huW (measurable_stop hmF)
      have h1 : J M u ℓ2 - J M u ℓ = J M u ℓb - J M u m := by
        unfold J
        rw [← integral_sub i1 i2, ← integral_sub i3 i4]
        exact integral_congr_ae hdiff
      linarith
    have he : eExp M.P (fun ω => -φ (ℓ ω) ω) ≤ eExp M.P (fun ω => -φ (ℓ2 ω) ω) := by
      refine eExp_mono_ae M.P ?_
      filter_upwards [hflat] with ω hf
      simp only [ℓ2]; split_ifs with hw
      · have e1 : ℓ ω = h ω := hw.1.2.symm
        rw [e1]; exact EReal.neg_le_neg_iff.2 (hf hw.2)
      · exact le_rfl
    have hobj : agentObj S F u φ ℓ ≤ agentObj S F u φ ℓ2 := by
      rw [agentObj_eq F huW hℓF (phi_stop_measurable hφ.2.1 F hℓF),
        agentObj_eq F huW hℓ2F (phi_stop_measurable hφ.2.1 F hℓ2F)]
      exact add_le_add (EReal.coe_le_coe_iff.2 hJ) he
    have hopt2 : IsContOpt S F u φ h ℓ2 :=
      ⟨hℓ2F, hℓ2h, fun ℓ' h' hh' => (hρs.1.2.2 ℓ' h' hh').trans hobj⟩
    have hle2 := hρs.2 ℓ2 hopt2
    have hWnull : ∀ᵐ ω ∂M.P, ω ∉ W := by
      filter_upwards [hle2] with ω h1 hw
      simp only [ℓ2, if_pos hw] at h1
      have e1 : ℓ ω = h ω := hw.1.2.symm
      rw [e1] at h1
      exact absurd h1 (not_le.2 hw.2)
    filter_upwards [hWnull, hℓh, hℓbE, hstr] with ω h1 h2 h3 h4 hE
    obtain ⟨_, hB⟩ := h3 hE
    have hne : h ω ≠ ℓ ω := fun e => h1 ⟨⟨hE, e⟩, hB⟩
    exact (h4 hB).2 _ (lt_of_le_of_ne h2 hne)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `InPhi_v2` without the well-posedness component (padded with `True` so projections agree). -/
def InPhiW (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ IsStronglyProgressive S.G φ ∧ True

lemma InPhiW.of_v2 {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ) : InPhiW S φ :=
  ⟨hφ.1, hφ.2.1, trivial⟩

lemma eExp_negphi_ne_top_W {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ)
    (hninf : NoInfSubsidy S φ) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel S.G ℓ) (B : Set Ω)
    (hB : MeasurableSet B) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  haveI := M.isProb
  have hD : Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓ, hℓ⟩)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ENNReal.ofReal |(φ (ℓ ω) ω).toReal| := by
    filter_upwards [hninf ℓ hℓ] with ω hω
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      induction h : φ (ℓ ω) ω using EReal.rec with
      | bot => exact absurd h hω
      | top => simp
      | coe x =>
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
    · rw [indicator_of_notMem hb]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  exact (hD.abs.lintegral_lt_top).ne


lemma eExp_negphi_ne_top_fin_W {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhiW S φ) (hninf : NoInfSubsidy S φ) (ℓ : Ω → L.Lvl) (B : Set Ω) :
    eExp M.P (B.indicator (fun ω => -φ (ℓ ω) ω)) ≠ ⊤ := by
  classical
  haveI := M.isProb
  haveI : Fintype L.Lvl := hfin.fintype
  have hD : ∀ l : L.Lvl, Integrable (fun ω => (φ l ω).toReal) M.P := fun l =>
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨fun _ => l, isStopLevel_const S.G l⟩)
  have hnb : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, φ l ω ≠ ⊥ :=
    ae_all_iff.2 fun l => hninf _ (isStopLevel_const S.G l)
  refine eExp_ne_top_of_lintegral M.P ?_
  have hle : ∀ᵐ ω ∂M.P, (B.indicator (fun ω => -φ (ℓ ω) ω) ω).toENNReal ≤
      ∑ l : L.Lvl, ENNReal.ofReal |(φ l ω).toReal| := by
    filter_upwards [hnb] with ω hω
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ENNReal.ofReal |(φ l ω).toReal|)
      (fun _ _ => bot_le) (Finset.mem_univ (ℓ ω)))
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      induction h : φ (ℓ ω) ω using EReal.rec with
      | bot => exact absurd h (hω _)
      | top => simp
      | coe x =>
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (by cases abs_cases x <;> linarith)
    · rw [indicator_of_notMem hb]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_finsetSum]
  swap
  · intro l _
    exact (measurable_ereal_toReal.comp ((hφ.1.1 l).mono (S.G.le l) le_rfl)).abs.ennreal_ofReal
  exact ENNReal.sum_ne_top.2 fun l _ => ((hD l).abs.lintegral_lt_top).ne

/-- Well-posed continuation problems from `h` for the learning processes of a class `𝒞`. -/
def ContWPOn (S : Setting M L) (𝒞 : Learning S → Prop) (φ : L.Lvl → Ω → EReal)
    (h : Ω → L.Lvl) : Prop :=
  ∀ F, 𝒞 F → ∀ u ∈ AgentPrefs M.v, ∃ ℓ, IsContLStar S F u φ h ℓ

/-- Weak conditional dominance tested only on the learning processes of a class `𝒞`. -/
def CondWDOn (S : Setting M L) (𝒞 : Learning S → Prop) (φ φ' : L.Lvl → Ω → EReal)
    (h : Ω → L.Lvl) (E : Learning S → StatePayoff → Set Ω) : Prop :=
  ∀ F, 𝒞 F → ∀ u ∈ AgentPrefs M.v, ∀ A : Set Ω, MeasurableSet[stopSigma S.G h] A →
    ∫ ω in A ∩ E F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ E F u, princRV M F.F (contLStar S F u φ' h) ω ∂M.P

/-- **Conditional no-information identification.** If, for the agent who learns exactly what the
principal learns, the continuation response `ℓ'` from `h` to a mechanism gives the principal at
least the direct-experimentation payoff on a `G_h`-event `B ⊆ {h ≤ ℓ̄}`, then `ℓ' = ℓ̄` a.s. on `B`
(uniqueness of the principal's optimum). -/
theorem cond_noInfo_eq_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩) (hwp : ContWPOn S 𝒞 φ h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {B : Set Ω} (hB : MeasurableSet[stopSigma S.G h] B) (hBle : ∀ ω ∈ B, h ω ≤ ℓbar ω)
    (hineq : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤
      ∫ ω in B, princRV M S.G (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ω ∂M.P) :
    ∀ᵐ ω ∂M.P, ω ∈ B → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  haveI := M.isProb
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set ℓ' := contLStar S G0 u φ h with hℓ'def
  have hρ : IsContLStar S G0 u φ h ℓ' := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  have hρF : IsStopLevel S.G ℓ' := hρ.1.1
  have hρh : ∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω := hρ.1.2.1
  set ℓ'' : Ω → L.Lvl := fun ω => max (ℓ' ω) (h ω) with hℓ''def
  have hℓ''F : IsStopLevel S.G ℓ'' := isStopLevel_max hρF hh
  have hℓ''eq : ∀ᵐ ω ∂M.P, ℓ'' ω = ℓ' ω := by
    filter_upwards [hρh] with ω h1; exact max_eq_left h1
  set m : Ω → L.Lvl := fun ω => min (h ω) (ℓbar ω) with hmdef
  have hmF : IsStopLevel S.G m := isStopLevel_min hh hτ
  have hBm : MeasurableSet[stopSigma S.G m] B :=
    stopSigma_of_eq_on hh hB fun ω hω => min_eq_left (hBle ω hω)
  set ρ1 : Ω → L.Lvl := fun ω => if ω ∈ Bᶜ then ℓbar ω else m ω with hρ1def
  have hρ1F : IsStopLevel S.G ρ1 :=
    isStopLevel_piece2 hmF hτ hBm.compl fun ω _ => min_le_right _ _
  have hρ1B : ∀ ω ∈ B, ρ1 ω = h ω := fun ω hω => by
    simp only [hρ1def, mem_compl_iff, not_not, if_neg (not_not.2 hω)]
    exact min_eq_left (hBle ω hω)
  have hBρ1 : MeasurableSet[stopSigma S.G ρ1] B := stopSigma_of_eq_on hh hB hρ1B
  set ρ : Ω → L.Lvl := fun ω => if ω ∈ B then ℓ'' ω else ρ1 ω with hρdef
  have hρF' : IsStopLevel S.G ρ :=
    isStopLevel_piece2 hρ1F hℓ''F hBρ1 fun ω hω => by rw [hρ1B ω hω]; exact le_max_right _ _
  have hBmeas : MeasurableSet B := stopSigma_le _ _ _ hB
  -- the principal's comparison
  have hdiff := J_diff_C M hvW (measurable_stop hρF') (measurable_stop hτ) (C := B)
    (ℓ1' := ℓ'') (ℓ2' := ℓbar)
    (ae_of_all _ fun ω hω => by
      simp only [hρdef, if_neg hω, hρ1def, mem_compl_iff, if_pos hω])
    (ae_of_all _ fun ω hω => by simp only [hρdef, if_pos hω])
    (ae_of_all _ fun _ _ => rfl)
  rw [integral_indicator hBmeas, integral_sub (integrable_rv M hvW (measurable_stop hℓ''F)).integrableOn
    (integrable_rv M hvW (measurable_stop hτ)).integrableOn] at hdiff
  -- realized payoff of `ℓ'` on `B`
  have hBρ' : MeasurableSet[stopSigma S.G ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hh hρF hB
  have hBae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρh] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M S.G ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hBae, setIntegral_ind_belief M hρF hvW hBρ',
      setIntegral_congr_set hBae]
  have e2 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ'' ω ∂M.P :=
    setIntegral_congr_ae hBmeas (hℓ''eq.mono fun ω h1 _ => by simp only [rv, h1])
  have hge : J M M.v ℓbar ≤ J M M.v ρ := by
    have : ∫ ω in B, rv M M.v ℓbar ω ∂M.P ≤ ∫ ω in B, rv M M.v ℓ'' ω ∂M.P := by
      rw [← e2, ← L2]; exact hineq
    linarith
  have hρeq := eq_bar_of_opt hℓbar huniq hρF' hge
  filter_upwards [hρeq, hℓ''eq] with ω h1 h2 hω
  simp only [hρdef, if_pos hω] at h1
  rw [← h2]; exact h1

/-- Under a conditional weak dominance of the sandbox on the continuation event at `h`, the
uninformed agent's continuation response is `ℓ̄` on `{h < ℓ̄}`. -/
theorem cond_noInfo_cont_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {h : Ω → L.Lvl}
    (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal} {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩)
    (hwp : ContWPOn S 𝒞 φ h)
    (hW : CondWDOn S 𝒞 (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω := by
  classical
  let G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hvW := contW_of_principal L M.hv
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω < ℓbar ω}
  have hB : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hB
  set ℓs := lstar S G0 u (sandbox ℓbar)
  have hLs : IsLStar S G0 u (sandbox ℓbar) ℓs :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 G0 u hu)
  have hℓsF : IsStopLevel S.G ℓs := hLs.1.1
  have hseq : ℓs =ᵐ[M.P] ℓbar := sandbox_noInfo hℓbar huniq hu
  have h1 := hW G0 h𝒞0 u hu B hB
  set E := contEvent S (sandbox ℓbar) h G0 u
  have hBE : (B ∩ E : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hseq] with ω h1
    show (ω ∈ B ∩ {ω | h ω < ℓs ω}) = (ω ∈ B)
    simp only [mem_inter_iff, mem_setOf_eq, B, h1, and_self]
  have hBEs : MeasurableSet[stopSigma S.G ℓs] (B ∩ E) := by
    have := measurableSet_stopSigma_inter_le' hh hℓsF (hB.inter (lt_mem_stopSigma hfin hh hℓsF))
    have e : B ∩ {ω | h ω < ℓs ω} ∩ {ω | h ω ≤ ℓs ω} = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E, contEvent]
      exact ⟨fun h => ⟨h.1.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2.le⟩⟩
    rwa [e] at this
  have L1 : ∫ ω in B ∩ E, princRV M G0.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓbar ω ∂M.P := by
    unfold princRV
    rw [setIntegral_ind_belief M hℓsF hvW hBEs, setIntegral_congr_set hBE]
    exact setIntegral_congr_ae hBm (hseq.mono fun ω h1 _ => by simp only [rv, h1])
  rw [L1, setIntegral_congr_set hBE] at h1
  have := cond_noInfo_eq_C hℓbar huniq hh h𝒞0 hwp hu hB (fun ω hω => hω.le) h1
  filter_upwards [this] with ω h2 h3 using h2 h3

/-- **Non-degeneracy.** If `ℓ̄` is not a.s. the top level on `R`, the uninformed agent's
continuation objective is not `-∞`. -/
lemma contObj_ne_bot_C {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩) (hwp : ContWPOn S 𝒞 φ h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) ≠ 0) :
    agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h)
      ≠ ⊥ := by
  intro hbot
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρ := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hopt : IsContOpt S G0 u φ h (fun _ => topL) :=
    ⟨isStopLevel_const S.G topL, ae_of_all _ fun ω => le_top' (h ω),
      fun ℓ' h1 h2 => (hρ.1.2.2 ℓ' h1 h2).trans (le_of_eq hbot) |>.trans bot_le⟩
  have hle := hρ.2 _ hopt
  apply hRtop
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hK0u] with ω h1 h2 hω
  rw [h2 hω.1] at h1
  exact absurd (le_antisymm (le_top' _) h1) (ne_of_lt hω.2)

/-- **Conditional Corollary 2.** If, on a `G_h`-event `R`, the uninformed agent's continuation
response is `ℓ̄` and `φ` imposes the pathwise hard limit `ℓ̄` along `G`-stopping levels, then
under every learning process the agent's continuation response from `h` stays below `ℓ̄` on `R`. -/
theorem cond_cor2_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩) (hwp : ContWPOn S 𝒞 φ h) {R : Set Ω}
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, ω ∈ R → ℓbar ω < s ω → φ (s ω) ω = ⊤)
    (F : Learning S) (h𝒞F : 𝒞 F) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  by_cases hRtop : M.P (R ∩ {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) = 0
  · rw [measure_eq_zero_iff_ae_notMem] at hRtop
    filter_upwards [hRtop] with ω h1 h2
    have h3 : ¬ ((ℓbar ω : L.Lvl) : ℝ) < L.top := fun h3 => h1 ⟨h2, h3⟩
    have he : ℓbar ω = topL := le_antisymm (le_top' _) (by
      show L.top ≤ ((ℓbar ω : L.Lvl) : ℝ); exact not_lt.1 h3)
    rw [he]; exact le_top' _
  haveI : Fintype L.Lvl := @Fintype.ofFinite _ hfin.to_subtype
  have hall : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤ :=
    ae_all_iff.2 fun l => hlim _ (isStopLevel_const S.G l)
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have huW := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp F h𝒞F u hu)
  have hρc := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  have hcbot := contObj_ne_bot_C hh h𝒞0 hwp hu (hK0 u hu) hRtop
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hρc.1.1 i)
  have hge := hρ.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) =
      agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (phi_stop_measurable hφ.2.1 F hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  rw [hobjc] at hge
  set ℓ' := contLStar S F u φ h
  by_contra hcon
  have hB : MeasurableSet {ω | φ (ℓ' ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 F hρ.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓ' ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hall) h0)
    simp only [mem_setOf_eq, _root_.not_imp, not_le] at hω
    by_cases ht : ∀ l : L.Lvl, ω ∈ R → ℓbar ω < l → φ l ω = ⊤
    · right; exact ht _ hω.1 hω.2
    · left; exact ht
  apply hcbot
  refine le_bot_iff.1 (hge.trans (le_of_eq ?_))
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

/-- **Finite transfer at `ℓ̄` on `R`.** If the uninformed agent's continuation response is `ℓ̄`
on `R` and `ℓ̄` is not a.s. the top level on `R`, the transfer at `ℓ̄` is a.s. not `+∞` on `R`. -/
lemma cond_fin_bar_nd_C {S : Setting M L} {ℓbar : Ω → L.Lvl} {φ : L.Lvl → Ω → EReal}
    (hφ : InPhiW S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩)
    (hwp : ContWPOn S 𝒞 φ h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω}
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥) :
    ∀ᵐ ω ∂M.P, ω ∈ R → φ (ℓbar ω) ω ≠ ⊤ := by
  classical
  by_contra hcon
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hρc := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  set ℓc := contLStar S G0 u φ h
  have hB : MeasurableSet {ω | φ (ℓc ω) ω = ⊤} :=
    phi_stop_measurable hφ.2.1 G0 hρc.1.1 (measurableSet_singleton ⊤)
  have hpos : M.P {ω | φ (ℓc ω) ω = ⊤} ≠ 0 := by
    intro h0; apply hcon; rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hK0u) h0)
    simp only [mem_setOf_eq, _root_.not_imp, ne_eq, not_not] at hω
    by_cases he : ℓc ω = ℓbar ω
    · right; show φ (ℓc ω) ω = ⊤; rw [he]; exact hω.2
    · left; simp only [mem_setOf_eq, _root_.not_imp]; exact ⟨hω.1, he⟩
  apply hcbot
  unfold agentObj
  refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω
  rw [hω]; exact EReal.sub_top _

/-- **The informed agent does not stop before the revelation level on `R`** (conditional version
of `ge_of_lstar2`). Let `F` reveal an event at a `G`-stopping level `τ0 ≤ ℓ̄` with `τ0 ≥ h` on `R`.
If on the `G_h`-event `R ⊆ {h ≤ ℓ̄}` the uninformed agent's continuation response is `ℓ̄`, then the
informed agent's continuation response is at least `τ0` on `R`. -/
theorem cond_ge0_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ)
    (hninf : NoInfSubsidy S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩)
    (hwp : ContWPOn S 𝒞 φ h)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (h𝒞r : ∀ (τ : Ω → L.Lvl) (hτ : IsStopLevel S.G τ) (C : Set Ω) (hC : MeasurableSet C),
      C ⊆ R → 𝒞 (revealL S hfin hτ hC))
    (hK0u : ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcbot : agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω) {C : Set Ω} (hCm : MeasurableSet C) (hCR : C ⊆ R) :
    ∀ᵐ ω ∂M.P, ω ∈ R →
      τ0 ω ≤ contLStar S (revealL S hfin hτ0 hCm) u φ h ω := by
  classical
  haveI := M.isProb
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  set τ := ℓbar
  have hτ : IsStopLevel S.G τ := hℓbar.1.1
  set F : Learning S := revealL S hfin hτ0 hCm
  have huW := contW_of_prefs L M.hv hu
  have hτ0F : IsStopLevel F.F τ0 :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ0 i)
  have hτF : IsStopLevel F.F τ := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hτ i)
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  -- the uninformed response
  set ℓc := contLStar S G0 u φ h
  have hρc : IsContLStar S G0 u φ h ℓc := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  have hℓcG : IsStopLevel S.G ℓc := hρc.1.1
  -- the informed response
  set ℓs := contLStar S F u φ h
  have hρs : IsContLStar S F u φ h ℓs := isContLStar_contLStar (hwp F (h𝒞r τ0 hτ0 C hCm hCR) u hu)
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  set ℓs' : Ω → L.Lvl := fun ω => max (ℓs ω) (h ω)
  have hℓs'F : IsStopLevel F.F ℓs' := isStopLevel_max hℓsF hhF
  have hℓs'eq : ℓs' =ᵐ[M.P] ℓs := by
    filter_upwards [hρs.1.2.1] with ω h1; exact max_eq_left h1
  set ℓc' : Ω → L.Lvl := fun ω => max (ℓc ω) (h ω)
  have hℓc'G : IsStopLevel S.G ℓc' := isStopLevel_max hℓcG hh
  have hℓc'eq : ℓc' =ᵐ[M.P] ℓc := by
    filter_upwards [hρc.1.2.1] with ω h1; exact max_eq_left h1
  obtain ⟨-, -, hminG⟩ := reveal_decomp S hfin hτ0 hCm hℓs'F
  set m : Ω → L.Lvl := fun ω => min (ℓs' ω) (τ0 ω)
  set Am : Set Ω := {ω | τ0 ω ≤ m ω} with hAmdef
  have hAm : MeasurableSet[stopSigma S.G m] Am := by
    have e : Am = {ω | m ω < τ0 ω}ᶜ := by ext ω; simp only [Am, mem_setOf_eq, mem_compl_iff, not_lt]
    rw [e]; exact (lt_mem_stopSigma hfin hminG hτ0).compl
  set aR : Ω → L.Lvl := fun ω => if ω ∈ Am then τ ω else m ω with haRdef
  have haRG : IsStopLevel S.G aR :=
    isStopLevel_piece hminG hτ hAm fun ω _ => (min_le_right _ _).trans (hτ0b ω)
  have hhaR : ∀ ω ∈ R, h ω ≤ aR ω := fun ω hω => by
    simp only [haRdef]
    split_ifs
    · exact hRle ω hω
    · exact le_min (le_max_right _ _) (hτ0h ω hω)
  set a : Ω → L.Lvl := fun ω => if ω ∈ R then aR ω else ℓc' ω with hadef
  set b : Ω → L.Lvl := fun ω => if ω ∈ R then τ ω else ℓc' ω with hbdef
  have haG : IsStopLevel S.G a := isStopLevel_ite_ge hh haRG hℓc'G hR hhaR
    fun ω _ => le_max_right _ _
  have hbG : IsStopLevel S.G b := isStopLevel_ite_ge hh hτ hℓc'G hR hRle fun ω _ => le_max_right _ _
  have hbeq : b =ᵐ[M.P] ℓc := by
    filter_upwards [hK0u, hℓc'eq] with ω h1 h2
    by_cases hω : ω ∈ R
    · simp only [hbdef, if_pos hω]; exact (h1 hω).symm
    · simp only [hbdef, if_neg hω]; exact h2
  have hah : ∀ ω, h ω ≤ a ω := fun ω => by
    by_cases hω : ω ∈ R
    · simp only [hadef, if_pos hω]; exact hhaR ω hω
    · simp only [hadef, if_neg hω]; exact le_max_right _ _
  have hGopt : agentObj S G0 u φ a ≤ agentObj S G0 u φ b := by
    rw [agentObj_congr G0 huW hφ.2.1 hbG hℓcG hbeq]
    exact hρc.1.2.2 a haG (ae_of_all _ hah)
  -- the comparison on `B = R ∩ {ℓs' < τ0}`
  set B : Set Ω := R ∩ {ω | ℓs' ω < τ0 ω} with hBdef
  have hBm : MeasurableSet B := hRm.inter (measurableSet_lt (measurable_stop hℓs'F) (measurable_stop hτ0))
  have hBF : MeasurableSet[stopSigma F.F ℓs'] B := by
    have h1 := measurableSet_stopSigma_inter_le' hhF hℓs'F hRF
    have e : R ∩ {ω | h ω ≤ ℓs' ω} = R :=
      inter_eq_left.2 fun ω _ => show h ω ≤ ℓs' ω from le_max_right _ _
    rw [e] at h1
    exact h1.inter (lt_mem_stopSigma hfin hℓs'F hτ0F)
  set ℓ1 : Ω → L.Lvl := fun ω => if ω ∈ B then τ ω else ℓs' ω with hℓ1def
  have hℓ1F : IsStopLevel F.F ℓ1 :=
    isStopLevel_piece2 hℓs'F hτF hBF fun ω hω => hω.2.le.trans (hτ0b ω)
  set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 F h
  have hmeasG : ∀ ℓ', IsStopLevel S.G ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h => phi_stop_measurable hφ.2.1 G0 h
  -- `φ_τ` is finite on `R`
  have hΨc : eExp M.P (Φ ℓc) ≠ ⊥ := by
    intro hb; apply hcbot
    rw [agentObj_eq G0 huW hℓcG (hmeasG _ hℓcG)]
    change ((J M u ℓc : ℝ) : EReal) + eExp M.P (Φ ℓc) = ⊥
    rw [hb, EReal.add_bot]
  have hcfin : ∀ᵐ ω ∂M.P, φ (ℓc ω) ω ≠ ⊤ := by
    have h1 := lintegral_neg_ne_top_of_eExp_ne_bot M.P hΨc
    have h2 := ae_lt_top' ((measurable_ereal_toENNReal.comp (hmeasG _ hℓcG)).aemeasurable)
      (by simp only [Φ, neg_neg] at h1; exact h1)
    filter_upwards [h2] with ω hω htop
    simp only [Function.comp, htop] at hω
    simp at hω
  have hτR : ∀ᵐ ω ∂M.P, ω ∈ R → φ (τ ω) ω ≠ ⊤ ∧ φ (τ ω) ω ≠ ⊥ := by
    filter_upwards [hcfin, hK0u, hninf τ hτ] with ω h1 h2 h3 hω
    rw [← h2 hω]; exact ⟨h1, h2 hω ▸ h3⟩
  have hτI : Integrable (fun ω => (φ (τ ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ, hτ⟩)
  set aa : ℝ := ∫ ω, B.indicator (fun ω => -(φ (τ ω) ω).toReal) ω ∂M.P
  have haa : eExp M.P (B.indicator (Φ τ)) = (aa : EReal) := by
    have : B.indicator (Φ τ) =ᵐ[M.P] B.indicator (fun ω => ((-(φ (τ ω) ω).toReal : ℝ) : EReal)) := by
      filter_upwards [hτR] with ω hω
      by_cases hb : ω ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem hb]
        simp only [Φ]; rw [EReal.coe_neg, EReal.coe_toReal (hω hb.1).1 (hω hb.1).2]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P this]
    exact eExp_indicator_coe M.P hτI.neg (ae_of_all _ fun _ => rfl) hBm
  -- `z = E[-φ_b ; Bᶜ]` is a real number
  have hzbot : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊥ := by
    have e : Bᶜ.indicator (Φ b) =ᵐ[M.P] Bᶜ.indicator (Φ ℓc) := by
      filter_upwards [hbeq] with ω hω
      by_cases hb : ω ∈ Bᶜ
      · rw [indicator_of_mem hb, indicator_of_mem hb]; simp only [Φ, hω]
      · rw [indicator_of_notMem hb, indicator_of_notMem hb]
    rw [eExp_congr_ae M.P e]
    exact eExp_indicator_ne_bot M.P hΨc _ hBm.compl
  have hztop : eExp M.P (Bᶜ.indicator (Φ b)) ≠ ⊤ := eExp_negphi_ne_top_W hφ hninf hbG _ hBm.compl
  obtain ⟨z, hz⟩ := eExp_real_of_ne M.P hzbot hztop
  -- the splittings
  have haB : ∀ ω ∈ B, a ω = ℓs' ω := fun ω hb => by
    have hm : m ω = ℓs' ω := min_eq_left hb.2.le
    have hn : ω ∉ Am := fun h' => absurd (h'.trans_eq hm) (not_le.2 hb.2)
    simp only [hadef, if_pos hb.1, haRdef, if_neg hn, hm]
  have haBc : ∀ ω, ω ∉ B → a ω = b ω := fun ω hb => by
    simp only [hadef, hbdef]
    by_cases hr : ω ∈ R
    · rw [if_pos hr, if_pos hr]
      have h1 : ¬ ℓs' ω < τ0 ω := fun h' => hb ⟨hr, h'⟩
      have hm : m ω = τ0 ω := min_eq_right (not_lt.1 h1)
      have hA : ω ∈ Am := show τ0 ω ≤ m ω from hm.symm.le
      simp only [haRdef, if_pos hA]
    · rw [if_neg hr, if_neg hr]
  have ea1 : B.indicator (Φ a) = B.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ]; rw [haB ω hb]
    · simp only [indicator_of_notMem hb]
  have ea2 : Bᶜ.indicator (Φ a) = Bᶜ.indicator (Φ b) := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ]; rw [haBc ω hb]
    · simp only [indicator_of_notMem hb]
  have eb1 : B.indicator (Φ b) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hbdef, if_pos hb.1]
    · simp only [indicator_of_notMem hb]
  have e11 : B.indicator (Φ ℓ1) = B.indicator (Φ τ) := by
    funext ω; by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_pos hb]
    · simp only [indicator_of_notMem hb]
  have e12 : Bᶜ.indicator (Φ ℓ1) = Bᶜ.indicator (Φ ℓs') := by
    funext ω; by_cases hb : ω ∈ Bᶜ
    · simp only [indicator_of_mem hb, Φ, hℓ1def, if_neg (show ω ∉ B from hb)]
    · simp only [indicator_of_notMem hb]
  set x := eExp M.P (B.indicator (Φ ℓs'))
  set y := eExp M.P (Bᶜ.indicator (Φ ℓs'))
  -- payoff identities
  have hJ1 := J_diff_C M huW (measurable_stop hℓ1F) (measurable_stop hℓs'F) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_neg hb])
    (ae_of_all _ fun ω hb => by simp only [hℓ1def, if_pos hb])
    (ae_of_all _ fun _ _ => rfl)
  have hJ2 := J_diff_C M huW (measurable_stop hbG) (measurable_stop haG) (C := B)
    (ℓ1' := τ) (ℓ2' := ℓs')
    (ae_of_all _ fun ω hb => (haBc ω hb).symm)
    (ae_of_all _ fun ω hb => by simp only [hbdef, if_pos hb.1])
    (ae_of_all _ fun ω hb => haB ω hb)
  have hJeq : J M u ℓ1 - J M u ℓs' = J M u b - J M u a := by rw [hJ1, hJ2]
  -- the uninformed comparison, rewritten
  rw [agentObj_eq G0 huW haG (hmeasG _ haG), agentObj_eq G0 huW hbG (hmeasG _ hbG)] at hGopt
  change ((J M u a : ℝ) : EReal) + eExp M.P (Φ a) ≤ ((J M u b : ℝ) : EReal) + eExp M.P (Φ b) at hGopt
  rw [eExp_split M.P (Φ a) hBm, ea1, ea2, hz, eExp_split M.P (Φ b) hBm, eb1, haa, hz] at hGopt
  have hx : ((J M u a : ℝ) : EReal) + x ≤ ((J M u b + aa : ℝ) : EReal) := by
    rw [← add_assoc, ← add_assoc, ereal_add_coe_le_iff, ← EReal.coe_add] at hGopt
    exact hGopt
  have hbetter : agentObj S F u φ ℓs' ≤ agentObj S F u φ ℓ1 := by
    rw [agentObj_eq F huW hℓs'F (hmeasF _ hℓs'F), agentObj_eq F huW hℓ1F (hmeasF _ hℓ1F)]
    change ((J M u ℓs' : ℝ) : EReal) + eExp M.P (Φ ℓs') ≤ ((J M u ℓ1 : ℝ) : EReal) + eExp M.P (Φ ℓ1)
    rw [eExp_split M.P (Φ ℓs') hBm, eExp_split M.P (Φ ℓ1) hBm, e11, e12, haa, ← add_assoc,
      ← add_assoc]
    have key : ((J M u ℓs' : ℝ) : EReal) + x ≤ ((J M u ℓ1 : ℝ) : EReal) + (aa : EReal) := by
      rcases ereal_cases x with hxb | hxt | ⟨xr, hxr⟩
      · rw [hxb, EReal.add_bot]; exact bot_le
      · rw [hxt, EReal.coe_add_top] at hx; exact absurd hx (not_le.2 (EReal.coe_lt_top _))
      · rw [hxr, ← EReal.coe_add] at hx ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at *
        linarith
    exact add_le_add key le_rfl
  have hobj_eq : agentObj S F u φ ℓs' = agentObj S F u φ ℓs :=
    agentObj_congr F huW hφ.2.1 hℓs'F hℓsF hℓs'eq
  have hopt1 : IsContOpt S F u φ h ℓ1 := by
    refine ⟨hℓ1F, ae_of_all _ fun ω => ?_, fun ℓ' h1 h2 => ?_⟩
    · simp only [hℓ1def]
      split_ifs with hb
      · exact hRle ω hb.1
      · exact le_max_right _ _
    · exact (hρs.1.2.2 ℓ' h1 h2).trans (hobj_eq ▸ hbetter)
  filter_upwards [hρs.2 ℓ1 hopt1, hℓs'eq] with ω h1 h2 hω
  by_contra hlt
  push Not at hlt
  have hb : ω ∈ B := ⟨hω, show ℓs' ω < τ0 ω from h2 ▸ hlt⟩
  simp only [hℓ1def, if_pos hb] at h1
  exact absurd ((h1.trans_lt hlt).trans_le (hτ0b ω)) (lt_irrefl _)


open Classical in
/-- **Conditional option property, core.** Suppose `φ` weakly conditionally dominates the
sandbox on the continuation event at `h`, that on the `G_h`-event `R ⊆ {h ≤ ℓ̄}` the uninformed
response is `ℓ̄`, that no agent goes beyond `ℓ̄` on `R`, and that the uninformed continuation
objectives are not `-∞`. Then the transfer at a `G`-stopping level `τ0 ∈ [h, ℓ̄]` cannot undercut the
transfer at `ℓ̄` by a margin `d > 0` on a `G`-event `A' ⊆ R ∩ {τ0 < ℓ̄}` of positive probability. -/
theorem cond_option_core_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hp0 : 0 < M.prior) (hfin : L.carrier.Finite)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ)
    (hninf : NoInfSubsidy S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩) (hwp : ContWPOn S 𝒞 φ h)
    {R : Set Ω} (hR : MeasurableSet[stopSigma S.G h] R)
    (hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω)
    (h𝒞r : ∀ (τ : Ω → L.Lvl) (hτ : IsStopLevel S.G τ) (C : Set Ω) (hC : MeasurableSet C),
      C ⊆ R → 𝒞 (revealL S hfin hτ hC))
    (hW : CondWDOn S 𝒞 (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
    (hcor : ∀ F : Learning S, 𝒞 F → ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω)
    (hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    {τ0 : Ω → L.Lvl} (hτ0 : IsStopLevel S.G τ0) (hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω)
    (hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω)
    {A' : Set Ω} (hA'G : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A') (hA'R : A' ⊆ R)
    (hA'pos : M.P A' ≠ 0) {d : ℝ} (hd : 0 < d)
    (hA' : ∀ ω ∈ A', τ0 ω < ℓbar ω ∧ φ (τ0 ω) ω = (((φ (τ0 ω) ω).toReal : ℝ) : EReal) ∧
      φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      (φ (τ0 ω) ω).toReal + d ≤ (φ (ℓbar ω) ω).toReal) : False := by
  classical
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set G0 : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hτ
  have hτ0m := measurable_stop hτ0
  have hRm : MeasurableSet R := stopSigma_le _ _ _ hR
  have hA'm : MeasurableSet A' := S.G.le topL _ hA'G
  -- the good-state part of `A'`
  set C : Set Ω := A' ∩ {ω | M.θ ω = 1} with hCdef
  have hCm : MeasurableSet C := hA'm.inter (M.θ_meas (measurableSet_singleton 1))
  have hCpos : M.P C ≠ 0 := pos_good (S := S) hp0 (Gtop_le_top' S _ hA'G) hA'pos
  have hCA : ∀ ω ∈ C, ω ∈ A' := fun ω h => h.1
  have hCθ : ∀ ω ∈ C, M.θ ω = 1 := fun ω h => h.2
  have hCR : ∀ ω ∈ C, ω ∈ R := fun ω h => hA'R h.1
  -- constants and the agent's preference `u = ε v`
  obtain ⟨C1', hC1'⟩ := exists_bound _ hvW.1
  set C1 : ℝ := 2 * C1' + 1
  have hC1 : ∀ a b : L.Lvl, M.v.good a - M.v.good b ≤ C1 := fun a b => by
    have := hC1' a; have := hC1' b; rw [abs_le] at *; simp only [C1]; linarith
  have hC1pos : 0 < C1 := by have := (abs_nonneg _).trans (hC1' topL); simp only [C1]; linarith
  set ε : ℝ := d / (2 * C1)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C1 = d / 2 := by simp only [ε]; field_simp
  set u : StatePayoff := M.v.comp (fun y => ε * y) with hudef
  have hu : u ∈ AgentPrefs M.v := by
    refine ⟨fun y => ε * y, strictMono_mul_left_of_pos hεpos, ⟨convex_univ, ?_⟩, rfl⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hug : ∀ x, u.good x = ε * M.v.good x := fun x => rfl
  have huW : ContW L u := contW_comp L hvW (continuous_const.mul continuous_id)
  have hrvu : ∀ (ℓ : Ω → L.Lvl) ω, rv M u ℓ ω = ε * rv M M.v ℓ ω := fun ℓ ω => by
    simp only [rv, StatePayoff.ind, hudef, StatePayoff.comp, Function.comp]; ring
  have hJu : ∀ ℓ : Ω → L.Lvl, J M u ℓ = ε * J M M.v ℓ := fun ℓ => by
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => hrvu ℓ ω)
  -- the learning process
  set F : Learning S := revealL S hfin hτ0 hCm
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le ht i)
  have hτF := hFG hτ
  have hτ0F := hFG hτ0
  have hhF := hFG hh
  have hRF : MeasurableSet[stopSigma F.F h] R := stopSigma_le_of_le F.finer h _ hR
  have hmeasF : ∀ ℓ', IsStopLevel F.F ℓ' → Measurable (fun ω => φ (ℓ' ω) ω) :=
    fun ℓ' h' => phi_stop_measurable hφ.2.1 F h'
  -- the agent's continuation response
  have h𝒞F : 𝒞 F := h𝒞r τ0 hτ0 C hCm fun ω hω => hCR ω hω
  have hρs : IsContLStar S F u φ h (contLStar S F u φ h) := isContLStar_contLStar (hwp F h𝒞F u hu)
  set ℓs := contLStar S F u φ h with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hρs.1.1
  have hℓsm := measurable_stop hℓsF
  have hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓs ω := hρs.1.2.1
  have hle : ∀ᵐ ω ∂M.P, ω ∈ R → ℓs ω ≤ ℓbar ω := hcor F h𝒞F u hu
  have hge0 : ∀ᵐ ω ∂M.P, ω ∈ R → τ0 ω ≤ ℓs ω :=
    cond_ge0_C hℓbar hfin hφ hninf hh h𝒞0 hwp hu hR hRle h𝒞r (hK0 u hu) (hnd u hu) hτ0 hτ0h hτ0b hCm
      fun ω hω => hCR ω hω
  -- the agent's objective is not `-∞`
  have hρc : IsContLStar S G0 u φ h (contLStar S G0 u φ h) := isContLStar_contLStar (hwp G0 h𝒞0 u hu)
  have hℓcF : IsStopLevel F.F (contLStar S G0 u φ h) := hFG hρc.1.1
  have hobjge := hρs.1.2.2 _ hℓcF hρc.1.2.1
  have hobjc : agentObj S F u φ (contLStar S G0 u φ h) = agentObj S G0 u φ (contLStar S G0 u φ h) := by
    rw [agentObj_eq F huW hℓcF (hmeasF _ hℓcF),
      agentObj_eq G0 huW hρc.1.1 (phi_stop_measurable hφ.2.1 G0 hρc.1.1)]
  have hΨℓ : eExp M.P (fun ω => -φ (ℓs ω) ω) ≠ ⊥ := by
    intro hbot
    rw [hobjc, agentObj_eq F huW hℓsF (hmeasF _ hℓsF), hbot, EReal.add_bot] at hobjge
    exact hnd u hu (le_bot_iff.1 hobjge)
  -- Step 1: on `C` the agent stops short of `ℓ̄` with positive probability
  have hstep1 : M.P (C ∩ {ω | ℓs ω < ℓbar ω}) ≠ 0 := by
    intro h0
    have hX0 : ∀ᵐ ω ∂M.P, ω ∈ C → ℓs ω = ℓbar ω := by
      rw [measure_eq_zero_iff_ae_notMem] at h0
      filter_upwards [h0, hle] with ω h1 h2 hc
      exact le_antisymm (h2 (hCR ω hc)) (not_lt.1 fun h3 => h1 ⟨hc, h3⟩)
    set P1 : Ω → L.Lvl := fun ω => if ω ∈ C then min (τ0 ω) (ℓs ω) else ℓs ω with hP1def
    have hP1F : IsStopLevel F.F P1 := by
      refine isStopLevel_iff.2 fun l => ?_
      have e : {ω | P1 ω ≤ l} = {ω | ℓs ω ≤ l} ∪ (C ∩ {ω | τ0 ω ≤ l}) := by
        ext ω; simp only [mem_setOf_eq, mem_union, mem_inter_iff, hP1def]
        by_cases h' : ω ∈ C
        · rw [if_pos h', min_le_iff]; tauto
        · rw [if_neg h']; tauto
      rw [e]; exact (measurableSet_stop_le hℓsF l).union (reveal_C S (τ := τ0) C l)
    have hP1h : ∀ᵐ ω ∂M.P, h ω ≤ P1 ω := by
      filter_upwards [hℓh] with ω h1
      simp only [hP1def]
      split_ifs with hc
      · exact le_min (hτ0h ω (hCR ω hc)) h1
      · exact h1
    have hP1C : ∀ᵐ ω ∂M.P, ω ∈ C → P1 ω = τ0 ω := by
      filter_upwards [hX0] with ω h1 hc
      simp only [hP1def, if_pos hc]
      rw [h1 hc]; exact min_eq_left (hA' ω (hCA ω hc)).1.le
    have hopt := hρs.1.2.2 P1 hP1F hP1h
    rw [agentObj_eq F huW hP1F (hmeasF _ hP1F), agentObj_eq F huW hℓsF (hmeasF _ hℓsF)] at hopt
    set Φ : (Ω → L.Lvl) → Ω → EReal := fun ℓ' ω => -φ (ℓ' ω) ω
    change ((J M u P1 : ℝ) : EReal) + eExp M.P (Φ P1) ≤
      ((J M u ℓs : ℝ) : EReal) + eExp M.P (Φ ℓs) at hopt
    set p0 : Ω → ℝ := fun ω => (φ (τ0 ω) ω).toReal
    set pb : Ω → ℝ := fun ω => (φ (ℓbar ω) ω).toReal
    have hp0I : Integrable p0 M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨τ0, hτ0⟩)
    have hpbI : Integrable pb M.P := memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hτ⟩)
    have eoff : Cᶜ.indicator (Φ P1) = Cᶜ.indicator (Φ ℓs) := by
      funext ω; by_cases h' : ω ∈ Cᶜ
      · simp only [indicator_of_mem h', Φ, hP1def, if_neg (show ω ∉ C from h')]
      · simp only [indicator_of_notMem h']
    obtain ⟨y, hy⟩ := eExp_real_of_ne M.P (eExp_indicator_ne_bot M.P hΨℓ Cᶜ hCm.compl)
      (eExp_negphi_ne_top_fin_W hfin hφ hninf ℓs Cᶜ)
    have hx1 : eExp M.P (C.indicator (Φ P1)) = ((∫ ω, C.indicator (fun ω => -p0 ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hp0I.neg.indicator hCm) ?_
      filter_upwards [hP1C] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    have hx2 : eExp M.P (C.indicator (Φ ℓs)) = ((∫ ω, C.indicator (fun ω => -pb ω) ω ∂M.P : ℝ) : EReal) := by
      refine eExp_eq_coe_of_ae M.P (hpbI.neg.indicator hCm) ?_
      filter_upwards [hX0] with ω hω
      by_cases h' : ω ∈ C
      · rw [indicator_of_mem h', indicator_of_mem h']
        simp only [Φ]; rw [hω h', (hA' ω (hCA ω h')).2.2.1, EReal.coe_neg]
      · rw [indicator_of_notMem h', indicator_of_notMem h', EReal.coe_zero]
    rw [eExp_split M.P (Φ P1) hCm, eExp_split M.P (Φ ℓs) hCm, eoff, hx1, hx2, hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hopt
    have hJd := J_diff_C M huW (measurable_stop hP1F) hℓsm (C := C) (ℓ1' := τ0) (ℓ2' := ℓbar)
      (ae_of_all _ fun ω hc => by simp only [hP1def, if_neg hc]) hP1C hX0
    have hI1 : Integrable (C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω)) M.P :=
      ((integrable_rv M huW hτ0m).sub (integrable_rv M huW hτm)).indicator hCm
    have hI2 : Integrable (C.indicator (fun ω => -p0 ω)) M.P := hp0I.neg.indicator hCm
    have hI3 : Integrable (C.indicator (fun ω => -pb ω)) M.P := hpbI.neg.indicator hCm
    have hc1 : Integrable (C.indicator (fun _ => (1:ℝ))) M.P := (integrable_const _).indicator hCm
    have hlo : ∀ ω, d / 2 * C.indicator (fun _ => (1:ℝ)) ω ≤
        C.indicator (fun ω => rv M u τ0 ω - rv M u ℓbar ω) ω + C.indicator (fun ω => -p0 ω) ω -
          C.indicator (fun ω => -pb ω) ω := by
      intro ω
      by_cases h' : ω ∈ C
      · have hθ := hCθ ω h'
        simp only [indicator_of_mem h', rv, StatePayoff.ind, hθ, one_mul, sub_self, zero_mul,
          add_zero, mul_one, hug]
        have k := mul_le_mul_of_nonneg_left (hC1 (ℓbar ω) (τ0 ω)) hεpos.le
        have k2 := (hA' ω (hCA ω h')).2.2.2
        simp only [p0, pb] at k2 ⊢
        nlinarith
      · simp only [indicator_of_notMem h']; norm_num
    have hint := integral_mono (hc1.const_mul (d / 2)) ((hI1.add hI2).sub hI3) hlo
    have e2 := integral_sub (hI1.add hI2) hI3
    have e3 := integral_add hI1 hI2
    simp only [Pi.sub_apply, Pi.add_apply] at hint e2 e3
    rw [e2, e3, integral_const_mul, integral_indicator_const _ hCm, ← hJd] at hint
    simp only [smul_eq_mul, mul_one] at hint
    have hPC : 0 < M.P.real C := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hCpos (measure_ne_top _ _)
    nlinarith
  -- Step 2: the sandbox agent
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓb := lstar S F u (sandbox ℓbar) with hℓbdef
  have hℓbF : IsStopLevel F.F ℓb := hLb.1.1
  have hble := sb_le hτ F hu
  have hbge := sb_ge0 hℓbar huniq hfin hu hτ0 hτ0b hCm
  have hbne := sb_C_ne hτ hfin hu hτ0 hτ0b hCm hCθ fun ω hω => (hA' ω (hCA ω hω)).1
  set W : Set Ω := R ∩ {ω | h ω < ℓb ω} with hWdef
  have hWh : MeasurableSet[stopSigma F.F h] W := hRF.inter (lt_mem_stopSigma hfin hhF hℓbF)
  have hWb : MeasurableSet[stopSigma F.F ℓb] W := by
    have := measurableSet_stopSigma_inter_le' hhF hℓbF hWh
    have e : W ∩ {ω | h ω ≤ ℓb ω} = W := inter_eq_left.2 fun ω (hω : ω ∈ W) =>
      show h ω ≤ ℓb ω from (show h ω < ℓb ω from hω.2).le
    rwa [e] at this
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWh
  -- the principal's comparison from conditional dominance
  have hP : ∫ ω in W, rv M M.v ℓb ω ∂M.P ≤ ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
    have h1 := hW F h𝒞F u hu R hR
    have eW : R ∩ contEvent S (sandbox ℓbar) h F u = W := rfl
    rw [eW] at h1
    have L1 : ∫ ω in W, princRV M F.F ℓb ω ∂M.P = ∫ ω in W, rv M M.v ℓb ω ∂M.P := by
      unfold princRV; exact setIntegral_ind_belief M hℓbF hvW hWb
    have hB2 : MeasurableSet[stopSigma F.F ℓs] (W ∩ {ω | h ω ≤ ℓs ω}) :=
      measurableSet_stopSigma_inter_le' hhF hℓsF hWh
    have hB2ae : (W ∩ {ω | h ω ≤ ℓs ω} : Set Ω) =ᵐ[M.P] W := by
      filter_upwards [hℓh] with ω h1
      exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
    have L2 : ∫ ω in W, princRV M F.F ℓs ω ∂M.P = ∫ ω in W, rv M M.v ℓs ω ∂M.P := by
      unfold princRV
      rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓsF hvW hB2,
        setIntegral_congr_set hB2ae]
    rw [L1, L2] at h1
    exact h1
  -- Step 3: the sandbox improvement on `W`
  set ℓs3 : Ω → L.Lvl := fun ω => min (max (ℓs ω) (h ω)) (ℓbar ω) with hℓs3def
  have hℓs3F : IsStopLevel F.F ℓs3 := isStopLevel_min (isStopLevel_max hℓsF hhF) hτF
  set Y : Set Ω := C ∩ {ω | τ0 ω ≤ ℓs3 ω} with hYdef
  have hYτ0 : MeasurableSet[stopSigma F.F τ0] Y :=
    (C_mem_stopSigma S hfin hτ0 hCm).inter (le_mem_stopSigma hfin hτ0F hℓs3F)
  have hY : MeasurableSet[stopSigma F.F ℓs3] Y := by
    have := measurableSet_stopSigma_inter_le' hτ0F hℓs3F hYτ0
    rwa [inter_eq_left.2 fun ω hω => hω.2] at this
  have hYm : MeasurableSet Y := stopSigma_le _ _ _ hY
  set ℓ3 : Ω → L.Lvl := fun ω => if ω ∈ Y then ℓbar ω else ℓs3 ω with hℓ3def
  have hℓ3F : IsStopLevel F.F ℓ3 := isStopLevel_piece2 hℓs3F hτF hY fun ω _ => min_le_right _ _
  have hℓ3le : ∀ ω, ℓ3 ω ≤ ℓbar ω := fun ω => by
    simp only [hℓ3def]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓ3 ω else ℓb ω with hmdef
  have hmF : IsStopLevel F.F m := isStopLevel_ite_mixed hhF hℓ3F hℓbF hWh hWb fun ω hω => by
    simp only [hℓ3def]
    split_ifs
    · exact hRle ω hω.1
    · exact le_min (le_max_right _ _) (hRle ω hω.1)
  have hmle : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h1
    simp only [hmdef]; split_ifs
    · exact hℓ3le ω
    · exact h1
  have hsbopt := hLb.1.2 m hmF
  rw [agentObj_sandbox F huW hτm hmF, if_pos hmle, agentObj_sandbox F huW hτm hℓbF, if_pos hble,
    EReal.coe_le_coe_iff, hJu, hJu] at hsbopt
  have hJv : J M M.v m ≤ J M M.v ℓb := le_of_mul_le_mul_left hsbopt hεpos
  have hJm := J_diff_C M hvW (measurable_stop hmF) (measurable_stop hℓbF) (C := W) (ℓ1' := ℓ3)
    (ℓ2' := ℓb) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hI3 := integrable_rv M hvW (measurable_stop hℓ3F)
  have hIb := integrable_rv M hvW (measurable_stop hℓbF)
  have hIs := integrable_rv M hvW hℓsm
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIb.integrableOn] at hJm
  -- the improvement is strictly positive
  have hD : 0 < ∫ ω, W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ∂M.P := by
    have hnn : 0 ≤ᵐ[M.P] W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) := by
      filter_upwards [hℓh, hle] with ω h1 h2
      by_cases hω : ω ∈ W
      · simp only [Pi.zero_apply, indicator_of_mem hω, sub_nonneg]
        have hs3 : ℓs3 ω = ℓs ω := by
          simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hω.1)]
        by_cases hy : ω ∈ Y
        · have hθ := hCθ ω hy.1
          have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
          rw [rv_one M.v hθ, rv_one M.v hθ, e3]
          exact good_le M.hv (h2 hω.1)
        · have e3 : ℓ3 ω = ℓs ω := by simp only [hℓ3def, if_neg hy]; exact hs3
          show M.v.ind (M.θ ω) (ℓs ω) ≤ M.v.ind (M.θ ω) (ℓ3 ω)
          rw [e3]
      · simp only [Pi.zero_apply, indicator_of_notMem hω]; rfl
    have hI : Integrable (W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω)) M.P :=
      (hI3.sub hIs).indicator hWm
    rw [integral_pos_iff_support_of_nonneg_ae hnn hI]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hstep1) (measure_mono_ae ?_)
    filter_upwards [hℓh, hle, hge0, hbge, hbne] with ω h1 h2 h3 h4 h5 hω
    obtain ⟨hc, hlt⟩ := hω
    have hR' := hCR ω hc
    have hb : h ω < ℓb ω :=
      lt_of_le_of_lt (hτ0h ω hR') (lt_of_le_of_ne h4 (fun e => h5 hc e.symm))
    have hw : ω ∈ W := ⟨hR', hb⟩
    have hs3 : ℓs3 ω = ℓs ω := by
      simp only [hℓs3def]; rw [max_eq_left h1, min_eq_left (h2 hR')]
    have hy : ω ∈ Y := ⟨hc, show τ0 ω ≤ ℓs3 ω by rw [hs3]; exact h3 hR'⟩
    show W.indicator (fun ω => rv M M.v ℓ3 ω - rv M M.v ℓs ω) ω ≠ 0
    rw [indicator_of_mem hw]
    have e3 : ℓ3 ω = ℓbar ω := by simp only [hℓ3def, if_pos hy]
    have hθ := hCθ ω hc
    rw [rv_one M.v hθ, rv_one M.v hθ, e3]
    exact (sub_pos.2 (good_lt M.hv hlt)).ne'
  rw [integral_indicator hWm, integral_sub hI3.integrableOn hIs.integrableOn] at hD
  linarith

/-- **Conditional option property (Lemma 5 at a continuation node), finite technology space.**
If `φ` weakly conditionally dominates the sandbox on the continuation event at a `G`-stopping
level `h`, and `ℓ̄` is below the top level with positive probability on `{h < ℓ̄}`, then a.s. on
`{h < ℓ̄}` the transfer at `ℓ̄` is at most the transfer at every level `l ∈ [h, ℓ̄]`. -/
theorem cond_option_nd_C {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhiW S φ) {𝒞 : Learning S → Prop} (h𝒞0 : 𝒞 ⟨S.G, S.G_rc, fun _ => le_rfl⟩)
    (h𝒞r : ∀ (τ : Ω → L.Lvl) (hτ : IsStopLevel S.G τ) (C : Set Ω) (hC : MeasurableSet C),
      C ⊆ {ω | h ω < ℓbar ω} → 𝒞 (revealL S hfin hτ hC))
    (hwp : ContWPOn S 𝒞 φ h)
    (hninf : NoInfSubsidy S φ)
    (hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥)
    (hW : CondWDOn S 𝒞 (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set R : Set Ω := {ω | h ω < ℓbar ω} with hRdef
  have hR : MeasurableSet[stopSigma S.G h] R := lt_mem_stopSigma hfin hh hτ
  have hRle : ∀ ω ∈ R, h ω ≤ ℓbar ω := fun ω hω => le_of_lt hω
  have hK0 : ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, ω ∈ R →
      contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω :=
    fun u hu => cond_noInfo_cont_C hℓbar huniq hfin hh h𝒞0 hwp hW hu
  have hcor : ∀ F : Learning S, 𝒞 F → ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, ω ∈ R → contLStar S F u φ h ω ≤ ℓbar ω :=
    fun F hF u hu => cond_cor2_C hfin hφ hh h𝒞0 hwp hK0 hlim F hF hu
  have hnd : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h) ≠ ⊥ :=
    fun u hu => hndA u hu
  have hu1 : M.v.comp (kink 1) ∈ AgentPrefs M.v := kink_mem le_rfl
  have hτf := cond_fin_bar_nd_C hφ hh h𝒞0 hwp hu1 (hK0 _ hu1) (hndA _ hu1)
  have hnb := hninf ℓbar hτ
  have hRG : MeasurableSet[S.G topL] R := stopSigma_Gtop hh hR
  have hhG := measurable_stop_G hh
  have hτG := measurable_stop_G hτ
  have hφτ := phi_stop_meas_G hφ.2.1 hτ
  have hlev : ∀ a : L.Lvl, ∀ᵐ ω ∂M.P, ω ∈ R → h ω ≤ a → a < ℓbar ω → φ (ℓbar ω) ω ≤ φ a ω := by
    intro a
    set τ0 : Ω → L.Lvl := fun ω => min (max (h ω) a) (ℓbar ω) with hτ0def
    have hτ0 : IsStopLevel S.G τ0 :=
      isStopLevel_min (isStopLevel_max hh (isStopLevel_const S.G a)) hτ
    have hτ0h : ∀ ω ∈ R, h ω ≤ τ0 ω := fun ω hω => le_min (le_max_left _ _) (hRle ω hω)
    have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
    have hφa : Measurable[S.G topL] (φ a) := phi_stop_meas_G hφ.2.1 (isStopLevel_const S.G a)
    set D : ℕ → Set Ω := fun k => R ∩ {ω | h ω ≤ a} ∩ {ω | a < ℓbar ω} ∩
      ({ω | φ a ω ≠ ⊤ ∧ φ a ω ≠ ⊥} ∩ {ω | φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥}) ∩
      {ω | ((((φ a ω).toReal + 1 / ((k : ℝ) + 1) : ℝ)) : EReal) ≤ φ (ℓbar ω) ω} with hDdef
    have hDm : ∀ k, MeasurableSet[S.G topL] (D k) := by
      intro k
      refine (((hRG.inter (hhG measurableSet_Iic)).inter (hτG measurableSet_Ioi)).inter
        (((hφa (measurableSet_singleton ⊤).compl).inter (hφa (measurableSet_singleton ⊥).compl)).inter
        ((hφτ (measurableSet_singleton ⊤).compl).inter
          (hφτ (measurableSet_singleton ⊥).compl)))).inter ?_
      exact measurableSet_le (Measurable.coe_real_ereal (hφa.ereal_toReal.add measurable_const)) hφτ
    have hD0 : ∀ k, M.P (D k) = 0 := by
      intro k
      by_contra hpos
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine cond_option_core_C hℓbar huniq hp0 hfin hφ hninf hh h𝒞0 hwp hR hRle h𝒞r hW hK0 hcor hnd hτ0
        hτ0h hτ0b (hDm k) (fun ω hω => hω.1.1.1.1) hpos hk (fun ω hω => ?_)
      have hta : τ0 ω = a := by
        simp only [hτ0def]; rw [max_eq_right hω.1.1.1.2, min_eq_left hω.1.1.2.le]
      rw [hta]
      exact ⟨hω.1.1.2, (EReal.coe_toReal hω.1.2.1.1 hω.1.2.1.2).symm,
        (EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2).symm, by
          have h1 := hω.2
          simp only [mem_setOf_eq] at h1
          rw [← EReal.coe_toReal hω.1.2.2.1 hω.1.2.2.2] at h1
          exact EReal.coe_le_coe_iff.1 h1⟩
    have hU : ∀ᵐ ω ∂M.P, ω ∉ ⋃ k, D k :=
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hD0)
    filter_upwards [hU, hτf, hnb, hninf _ (isStopLevel_const S.G a)] with ω hω hf hb hab hR' hha ha
    by_contra hne
    have hgt : φ a ω < φ (ℓbar ω) ω := lt_of_not_ge hne
    have hft : φ (ℓbar ω) ω ≠ ⊤ := hf hR'
    have hat : φ a ω ≠ ⊤ := ne_top_of_lt hgt
    set x := (φ a ω).toReal
    set y := (φ (ℓbar ω) ω).toReal
    have hx : φ a ω = (x : EReal) := (EReal.coe_toReal hat hab).symm
    have hy : φ (ℓbar ω) ω = (y : EReal) := (EReal.coe_toReal hft hb).symm
    rw [hx, hy] at hgt
    have hxy : x < y := EReal.coe_lt_coe_iff.1 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
    apply hω
    refine mem_iUnion.2 ⟨k, ⟨⟨⟨hR', hha⟩, ha⟩, ⟨hat, hab⟩, ⟨hft, hb⟩⟩, ?_⟩
    show ((x + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ φ (ℓbar ω) ω
    rw [hy]
    refine EReal.coe_le_coe_iff.2 ?_
    have hyx : 0 < y - x := sub_pos.2 hxy
    have : 1 / ((k : ℝ) + 1) ≤ y - x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hyx] at hk
      nlinarith
    linarith
  filter_upwards [ae_all_iff.2 hlev] with ω hω hR' l hl1 hl2
  rcases eq_or_lt_of_le hl2 with e | e
  · rw [e]
  · exact hω l hR' hl1 e


end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `φ` with every infinite subsidy replaced by a prohibition. -/
noncomputable def botTop (φ : L.Lvl → Ω → EReal) : L.Lvl → Ω → EReal :=
  fun l ω => if φ l ω = ⊥ then ⊤ else φ l ω

lemma botTop_toReal (φ : L.Lvl → Ω → EReal) (l : L.Lvl) (ω : Ω) :
    (botTop φ l ω).toReal = (φ l ω).toReal := by
  unfold botTop; split_ifs with h <;> simp [h]

lemma botTop_ne_bot (φ : L.Lvl → Ω → EReal) (l : L.Lvl) (ω : Ω) : botTop φ l ω ≠ ⊥ := by
  unfold botTop; split_ifs with h
  · exact top_ne_bot
  · exact h

lemma botTop_eq {φ : L.Lvl → Ω → EReal} {l : L.Lvl} {ω : Ω} (h : φ l ω ≠ ⊥) :
    botTop φ l ω = φ l ω := if_neg h

lemma botTop_of_top {φ : L.Lvl → Ω → EReal} {l : L.Lvl} {ω : Ω} (h : φ l ω = ⊤) :
    botTop φ l ω = ⊤ := by
  unfold botTop; rw [h]; simp

lemma botTop_eq_top_iff {φ : L.Lvl → Ω → EReal} {l : L.Lvl} {ω : Ω} :
    botTop φ l ω = ⊤ ↔ φ l ω = ⊤ ∨ φ l ω = ⊥ := by
  unfold botTop; split_ifs with h
  · simp [h]
  · simp [h]

lemma meas_botTop {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφm : ∀ l, Measurable[S.G l] (φ l))
    (l : L.Lvl) : Measurable[S.G l] (botTop φ l) := by
  refine Measurable.ite (m := S.G l) ?_ measurable_const (hφm l)
  exact hφm l (measurableSet_singleton ⊥)

lemma inPhi_botTop {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : InPhi S (botTop φ) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  refine ⟨meas_botTop hφ.1, fun ω => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  have e : (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (botTop φ (ℓ.1 ω) ω).toReal) =
      (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (φ (ℓ.1 ω) ω).toReal) := by
    funext ℓ ω; exact botTop_toReal φ _ ω
  rw [e]; exact hφ.2.2

lemma prog_botTop {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : IsStronglyProgressive S.G (botTop φ) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  intro i
  have hm : Measurable[Subtype.instMeasurableSpace.prod (S.G i)]
      (fun p : Set.Iic i × Ω => botTop φ p.1 p.2) := by
    refine measurable_from_prod_countable_right (mβ := S.G i) (fun x => ?_)
    exact (meas_botTop hφ.1 x.1).mono (S.G.mono x.2) le_rfl
  exact hm.stronglyMeasurable

lemma inPhiW_botTop {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi S φ) : InPhiW S (botTop φ) :=
  ⟨inPhi_botTop hfin hφ, prog_botTop hfin hφ, trivial⟩

lemma noInf_botTop (S : Setting M L) (φ : L.Lvl → Ω → EReal) : NoInfSubsidy S (botTop φ) :=
  fun s _ => ae_of_all _ fun ω => botTop_ne_bot φ _ ω

/-! ### Two ways of gluing stopping levels -/

/-- Stop at the constant level `l` on an `F_l`-event, and at a later stopping level elsewhere. -/
lemma isStopLevel_ite_const {F : Filtration L.Lvl m0} {σ : Ω → L.Lvl} (hσ : IsStopLevel F σ)
    (l : L.Lvl) {W : Set Ω} [DecidablePred (· ∈ W)] (hW : MeasurableSet[F l] W)
    (hle : ∀ ω ∈ W, l ≤ σ ω) :
    IsStopLevel F (fun ω => if ω ∈ W then l else σ ω) := by
  rw [isStopLevel_iff]
  intro i
  by_cases hli : l ≤ i
  · have e : {ω | (if ω ∈ W then l else σ ω) ≤ i} = W ∪ (Wᶜ ∩ {ω | σ ω ≤ i}) := by
      ext ω
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hω : ω ∈ W <;> simp [hω, hli]
    rw [e]
    exact (F.mono hli _ hW).union ((F.mono hli _ hW).compl.inter (measurableSet_stop_le hσ i))
  · have e : {ω | (if ω ∈ W then l else σ ω) ≤ i} = {ω | σ ω ≤ i} := by
      ext ω
      simp only [mem_setOf_eq]
      by_cases hω : ω ∈ W
      · simp only [hω, if_true]
        exact ⟨fun h => absurd h hli, fun h => absurd ((hle ω hω).trans h) hli⟩
      · simp [hω]
    rw [e]; exact measurableSet_stop_le hσ i

lemma measurableSet_le_stop {F : Filtration L.Lvl m0} (hfin : L.carrier.Finite) {σ : Ω → L.Lvl}
    (hσ : IsStopLevel F σ) (l : L.Lvl) : MeasurableSet[F l] {ω | l ≤ σ ω} := by
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  have e : {ω | l ≤ σ ω} = (⋃ k : {k : L.Lvl // k < l}, {ω | σ ω ≤ k.1})ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists, not_le]
    constructor
    · intro h k; exact lt_of_lt_of_le k.2 h
    · intro h; by_contra hlt; push_neg at hlt
      exact lt_irrefl _ (h ⟨σ ω, hlt⟩)
  rw [e]
  exact (MeasurableSet.iUnion fun (k : {k : L.Lvl // k < l}) => F.mono (le_of_lt k.2) _ (measurableSet_stop_le hσ k.1)).compl

/-- The first level above `h` that is not prohibited. -/
lemma exists_rho {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφm : ∀ l, Measurable[S.G l] (φ l)) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ∃ ρ : Ω → L.Lvl, IsStopLevel S.G ρ ∧ (∀ ω, h ω ≤ ρ ω) ∧ ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
  classical
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  set Rh : L.Lvl → Set Ω := fun l => {ω | h ω ≤ l ∧ φ l ω ≠ ⊤}
  have hRh : ∀ l, MeasurableSet[S.G l] (Rh l) := fun l =>
    (measurableSet_stop_le hh l).inter (hφm l (measurableSet_singleton ⊤).compl)
  refine ⟨firstHit hfin Rh, firstHit_stop hfin hRh, fun ω => ?_, ?_⟩
  · by_cases hex : ∃ k, ω ∈ Rh k
    · exact (firstHit_mem hfin Rh hex).1
    · push_neg at hex; rw [show firstHit hfin Rh ω = topL from firstHit_none hfin Rh hex]
      exact le_top' _
  · rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    have hex : ∃ k, ω ∈ Rh k := by
      by_contra hno; push_neg at hno
      exact hω fun l hl => by
        by_contra hne; exact hno l ⟨hl, hne⟩
    exact (firstHit_mem hfin Rh hex).2

/-- **No infinite subsidy above `h` on `{h < ℓ̄}`.** -/
lemma noBot_on_B {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφm : ∀ l, Measurable[S.G l] (φ l)) {h ℓbar : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hτ : IsStopLevel S.G ℓbar)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hstr : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hN : ∀ c : Ω → L.Lvl, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) →
      (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) → M.P {ω | φ (c ω) ω = ⊥} = 0) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → φ l ω ≠ ⊥ := by
  classical
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  obtain ⟨ρ, hρ, hρh, hρfin⟩ := exists_rho hfin hφm hh hQ
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hB : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  set c1 : Ω → L.Lvl := fun ω => if ω ∈ B then ℓbar ω else ρ ω with hc1def
  have hc1 : IsStopLevel S.G c1 :=
    isStopLevel_ite_ge hh hτ hρ hB (fun ω hω => le_of_lt hω) (fun ω _ => hρh ω)
  have hc1h : ∀ ω, h ω ≤ c1 ω := fun ω => by
    simp only [hc1def]; split_ifs with hω
    · exact le_of_lt hω
    · exact hρh ω
  suffices key : ∀ l : L.Lvl, ∀ᵐ ω ∂M.P, h ω < ℓbar ω → h ω ≤ l → φ l ω ≠ ⊥ by
    filter_upwards [ae_all_iff.2 key] with ω hω hB l hl using hω l hB hl
  intro l
  set W : Set Ω := ((B ∩ {ω | h ω ≤ l}) ∩ {ω | l ≤ ℓbar ω}) ∩ {ω | φ l ω ≠ ⊤} with hWdef
  have hW : MeasurableSet[S.G l] W :=
    ((measurableSet_stopSigma_inter hh hB l).inter (measurableSet_le_stop hfin hτ l)).inter
      (hφm l (measurableSet_singleton ⊤).compl)
  set c : Ω → L.Lvl := fun ω => if ω ∈ W then l else c1 ω with hcdef
  have hc : IsStopLevel S.G c := isStopLevel_ite_const hc1 l hW (fun ω hω => by
    simp only [hc1def, if_pos hω.1.1.1]; exact hω.1.2)
  have hch : ∀ ω, h ω ≤ c ω := fun ω => by
    simp only [hcdef]; split_ifs with hω
    · exact hω.1.1.2
    · exact hc1h ω
  have hcfin : ∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤ := by
    filter_upwards [hρfin, hstr] with ω h1 h2
    simp only [hcdef]; split_ifs with hω
    · exact hω.2
    · simp only [hc1def]; split_ifs with hB'
      · exact (h2 hB').1
      · exact h1
  have hcb := hN c hc (ae_of_all _ hch) hcfin
  rw [measure_eq_zero_iff_ae_notMem] at hcb
  filter_upwards [hcb, hstr] with ω h1 h2 hBω hl
  by_cases hlℓ : l ≤ ℓbar ω
  · by_cases htop : φ l ω = ⊤
    · rw [htop]; exact top_ne_bot
    · have hωW : ω ∈ W := ⟨⟨⟨hBω, hl⟩, hlℓ⟩, htop⟩
      have : c ω = l := by simp only [hcdef, if_pos hωW]
      intro hb; apply h1; simp only [mem_setOf_eq, this]; exact hb
  · rw [(h2 hBω).2 l (lt_of_not_ge hlℓ)]; exact top_ne_bot

/-- Learning processes that coincide with the principal's information off `B`. -/
def GLikeOff (S : Setting M L) (B : Set Ω) (F : Learning S) : Prop :=
  ∀ l X, MeasurableSet[F.F l] X → ∃ Y, MeasurableSet[S.G l] Y ∧ X ∩ Bᶜ = Y ∩ Bᶜ

lemma gLikeOff_G (S : Setting M L) (B : Set Ω) :
    GLikeOff S B ⟨S.G, S.G_rc, fun _ => le_rfl⟩ := fun _ X hX => ⟨X, hX, rfl⟩

lemma gLikeOff_reveal (S : Setting M L) (hfin : L.carrier.Finite) {τ : Ω → L.Lvl}
    (hτ : IsStopLevel S.G τ) {C : Set Ω} (hC : MeasurableSet C) {B : Set Ω} (hCB : C ⊆ B) :
    GLikeOff S B (revealL S hfin hτ hC) := by
  rintro l X ⟨B1, B2, h1, h2, e⟩
  refine ⟨B2, h2, ?_⟩
  ext ω
  simp only [mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hX, hB⟩
    rcases (e ω).1 hX with h | h
    · exact absurd (hCB h.1.1) hB
    · exact ⟨h.2, hB⟩
  · rintro ⟨hY, hB⟩
    exact ⟨(e ω).2 (Or.inr ⟨fun h => hB (hCB h.1), hY⟩), hB⟩

/-- A stopping level of a process that is `G`-like off `B` agrees off `B` with a `G`-stopping
level. -/
lemma cellRep {S : Setting M L} (hfin : L.carrier.Finite) {B : Set Ω} {F : Learning S}
    (hF : GLikeOff S B F) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    ∃ c : Ω → L.Lvl, IsStopLevel S.G c ∧ ∀ ω, ω ∉ B → c ω = ℓ ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  haveI : Countable L.Lvl := Finite.to_countable
  choose Y hY hYe using fun l => hF l _ (measurableSet_stop_le hℓ l)
  set Y' : L.Lvl → Set Ω := fun l => ⋃ k, ⋃ (_ : k ≤ l), Y k
  have hY' : ∀ l, MeasurableSet[S.G l] (Y' l) := fun l =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => S.G.mono hk _ (hY k)
  refine ⟨firstHit hfin Y', firstHit_stop hfin hY', fun ω hωB => firstHit_eq hfin fun l => ?_⟩
  constructor
  · intro hl
    have : ω ∈ Y l ∩ Bᶜ := (hYe l) ▸ ⟨hl, hωB⟩
    exact mem_iUnion₂.2 ⟨l, le_rfl, this.1⟩
  · intro hm
    obtain ⟨k, hk, hYk⟩ := mem_iUnion₂.1 hm
    have : ω ∈ {ω | ℓ ω ≤ k} ∩ Bᶜ := (hYe k).symm ▸ ⟨hYk, hωB⟩
    exact le_trans this.1 hk

/-- **No infinite subsidy at finite-cost continuation levels** of a process `G`-like off
`{h < ℓ̄}`. -/
lemma noBot_all {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφm : ∀ l, Measurable[S.G l] (φ l)) {h ℓbar : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hτ : IsStopLevel S.G ℓbar)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hstr : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hN : ∀ c : Ω → L.Lvl, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) →
      (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) → M.P {ω | φ (c ω) ω = ⊥} = 0)
    {F : Learning S} (hF : GLikeOff S {ω | h ω < ℓbar ω} F) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F.F ℓ) (hℓh : ∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) (hℓfin : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) :
    ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊥ := by
  classical
  obtain ⟨c, hc, hcℓ⟩ := cellRep hfin hF hℓ
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hB : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  set c' : Ω → L.Lvl := fun ω => if ω ∈ B then ℓbar ω else max (c ω) (h ω) with hc'def
  have hc' : IsStopLevel S.G c' :=
    isStopLevel_ite_ge hh hτ (isStopLevel_max hc hh) hB (fun ω hω => le_of_lt hω)
      (fun ω _ => le_max_right _ _)
  have hc'h : ∀ ω, h ω ≤ c' ω := fun ω => by
    simp only [hc'def]; split_ifs with hω
    · exact le_of_lt hω
    · exact le_max_right _ _
  have hoff : ∀ᵐ ω ∂M.P, ω ∉ B → c' ω = ℓ ω := by
    filter_upwards [hℓh] with ω h1 hωB
    simp only [hc'def, if_neg hωB, hcℓ ω hωB]; exact max_eq_left h1
  have hc'fin : ∀ᵐ ω ∂M.P, φ (c' ω) ω ≠ ⊤ := by
    filter_upwards [hstr, hoff, hℓfin] with ω h1 h2 h3
    by_cases hωB : ω ∈ B
    · simp only [hc'def, if_pos hωB]; exact (h1 hωB).1
    · rw [h2 hωB]; exact h3
  have hb := hN c' hc' (ae_of_all _ hc'h) hc'fin
  rw [measure_eq_zero_iff_ae_notMem] at hb
  filter_upwards [hb, hoff, noBot_on_B hfin hφm hh hτ hQ hstr hN, hℓh] with ω h1 h2 h3 h4
  by_cases hωB : ω ∈ B
  · exact h3 hωB _ h4
  · intro hbot; apply h1; simp only [mem_setOf_eq, h2 hωB]; exact hbot

/-- The objective does not see the replacement of `−∞` by `+∞` at levels where `φ` has no
infinite subsidy unless it also prohibits with positive probability. -/
lemma obj_botTop {S : Setting M L} {φ : L.Lvl → Ω → EReal} (hφp : IsStronglyProgressive S.G φ)
    (F : Learning S) (u : StatePayoff) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ)
    (hK : (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊥) :
    agentObj S F u φ ℓ = agentObj S F u (botTop φ) ℓ := by
  by_cases hT : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤
  · unfold agentObj
    apply eExp_congr_ae
    filter_upwards [hK hT] with ω hω
    rw [botTop_eq hω]
  · have hTm : MeasurableSet {ω | φ (ℓ ω) ω = ⊤} :=
      phi_stop_measurable hφp F hℓ (measurableSet_singleton _)
    have hpos : M.P {ω | φ (ℓ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hT; simpa only [not_not] using hT
    unfold agentObj
    rw [eExp_eq_bot M.P hTm hpos (fun ω hω => by
        simp only [mem_setOf_eq] at hω; rw [hω]; exact EReal.sub_top _),
      eExp_eq_bot M.P hTm hpos (fun ω hω => by
        simp only [mem_setOf_eq] at hω; rw [botTop_of_top hω]; exact EReal.sub_top _)]

lemma contOpt_iff_of_obj {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ ψ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl}
    (hobj : ∀ ℓ, IsStopLevel F.F ℓ → (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = agentObj S F u ψ ℓ)
    (ℓ : Ω → L.Lvl) : IsContOpt S F u φ h ℓ ↔ IsContOpt S F u ψ h ℓ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h1' h2' => ?_⟩
    rw [← hobj ℓ' h1' h2', ← hobj ℓ h1 h2]; exact h3 ℓ' h1' h2'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ℓ' h1' h2' => ?_⟩
    rw [hobj ℓ' h1' h2', hobj ℓ h1 h2]; exact h3 ℓ' h1' h2'

lemma contLStar_iff_of_obj {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ ψ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl}
    (hobj : ∀ ℓ, IsStopLevel F.F ℓ → (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = agentObj S F u ψ ℓ)
    (ℓ : Ω → L.Lvl) : IsContLStar S F u φ h ℓ ↔ IsContLStar S F u ψ h ℓ := by
  unfold IsContLStar
  simp only [contOpt_iff_of_obj hobj]

lemma contLStar_eq_of_obj {S : Setting M L} {F : Learning S} {u : StatePayoff}
    {φ ψ : L.Lvl → Ω → EReal} {h : Ω → L.Lvl}
    (hobj : ∀ ℓ, IsStopLevel F.F ℓ → (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = agentObj S F u ψ ℓ) :
    contLStar S F u φ h = contLStar S F u ψ h := by
  have e : IsContLStar S F u φ h = IsContLStar S F u ψ h :=
    funext fun ℓ => propext (contLStar_iff_of_obj hobj ℓ)
  unfold contLStar
  rw [e]

/-- **The flat case of the continuation reach (K2).** -/
theorem cont_reach_flat {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hstr : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hN : ∀ c : Ω → L.Lvl, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) →
      (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) → M.P {ω | φ (c ω) ω = ⊥} = 0) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω := by
  classical
  have hτ : IsStopLevel S.G ℓbar := hℓbar.1.1
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  set ψ := botTop φ with hψdef
  have hobj : ∀ F : Learning S, GLikeOff S B F → ∀ u : StatePayoff, ∀ ℓ, IsStopLevel F.F ℓ →
      (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) → agentObj S F u φ ℓ = agentObj S F u ψ ℓ :=
    fun F hF u ℓ hℓ hℓh => obj_botTop hφ.2.1 F u hℓ
      (fun hfin' => noBot_all hfin hφ.1.1 hh hτ hQ hstr hN hF hℓ hℓh hfin')
  have hcl : ∀ F : Learning S, GLikeOff S B F → ∀ u : StatePayoff,
      contLStar S F u φ h = contLStar S F u ψ h :=
    fun F hF u => contLStar_eq_of_obj (hobj F hF u)
  have hwpψ : ContWPOn S (GLikeOff S B) ψ h := fun F hF u hu => by
    obtain ⟨ℓ, hℓ⟩ := hwp F u hu h hh
    exact ⟨ℓ, (contLStar_iff_of_obj (hobj F hF u) ℓ).1 hℓ⟩
  have hWψ : CondWDOn S (GLikeOff S B) (sandbox ℓbar) ψ h (contEvent S (sandbox ℓbar) h) :=
    fun F hF u hu A hA => by rw [← hcl F hF u]; exact hW F u hu A hA
  have hndA : ∀ u ∈ AgentPrefs M.v, agentObj S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u ψ
      (contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u ψ h) ≠ ⊥ := by
    intro u hu
    have hL := isContLStar_contLStar (hwp ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u hu h hh)
    rw [← hcl _ (gLikeOff_G S B) u, ← hobj _ (gLikeOff_G S B) u _ hL.1.1 hL.1.2.1]
    exact obj_ne_bot_Q hfin hφ hh hQ _ (contW_of_prefs L M.hv hu) hL.1
  have hlim : ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
      ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → ψ (s ω) ω = ⊤ := fun s _ => by
    filter_upwards [hstr] with ω hω hB hs
    exact botTop_of_top ((hω hB).2 _ hs)
  have key := cond_option_nd_C hℓbar huniq hfin hp0 hp1 hh (inPhiW_botTop hfin hφ.1)
    (𝒞 := GLikeOff S B) (gLikeOff_G S B)
    (fun τ hτ' C hC hCB => gLikeOff_reveal S hfin hτ' hC hCB) hwpψ (noInf_botTop S φ) hndA hWψ hlim
  filter_upwards [key, noBot_on_B hfin hφ.1.1 hh hτ hQ hstr hN] with ω h1 h2 hB
  have := h1 hB (h ω) le_rfl (le_of_lt hB)
  rwa [botTop_eq (h2 hB _ (le_of_lt hB)), botTop_eq (h2 hB _ le_rfl)] at this

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-! ### A mixture learning process: omniscient on `Z`, revealing `P₀` at `σ` off `Z` -/

/-- The σ-algebra of measurable subsets of `Z` (and their complements). -/
def zSig (Z : Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {B | MeasurableSet B ∧ B ⊆ Z}

lemma zSig_le (Z : Set Ω) : zSig Z ≤ m0 :=
  MeasurableSpace.generateFrom_le fun _ hB => hB.1

/-- `F_l = G_l ∨ σ(P₀ ∩ {σ ≤ l}) ∨ σ({B ⊆ Z})`. -/
def mixRF (S : Setting M L) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) {P0 : Set Ω}
    (hP0 : MeasurableSet P0) (Z : Set Ω) : Filtration L.Lvl m0 :=
  ⟨fun l => revealSigma S σ P0 l ⊔ zSig Z,
    fun _ _ hij => sup_le_sup_right ((revealF S hσ hP0).mono hij) _,
    fun l => sup_le ((revealF S hσ hP0).le l) (zSig_le Z)⟩

def mixRL (S : Setting M L) (hfin : L.carrier.Finite) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) (Z : Set Ω) : Learning S :=
  ⟨mixRF S hσ hP0 Z, rc_of_finite hfin _, fun l => (G_le_reveal S σ P0 l).trans le_sup_left⟩

section mixR
variable {S : Setting M L} {σ : Ω → L.Lvl} {hσ : IsStopLevel S.G σ} {P0 : Set Ω}
  {hP0 : MeasurableSet P0} {Z : Set Ω}

lemma mixR_G (l : L.Lvl) {B : Set Ω} (hB : MeasurableSet[S.G l] B) :
    MeasurableSet[mixRF S hσ hP0 Z l] B :=
  (le_sup_left : revealSigma S σ P0 l ≤ _) _ (G_le_reveal S σ P0 l _ hB)

lemma mixR_sub (l : L.Lvl) {B : Set Ω} (hB : MeasurableSet B) (hBZ : B ⊆ Z) :
    MeasurableSet[mixRF S hσ hP0 Z l] B :=
  (le_sup_right : zSig Z ≤ _) _ (MeasurableSpace.measurableSet_generateFrom ⟨hB, hBZ⟩)

lemma mixR_P0 (l : L.Lvl) : MeasurableSet[mixRF S hσ hP0 Z l] (P0 ∩ {ω | σ ω ≤ l}) :=
  (le_sup_left : revealSigma S σ P0 l ≤ _) _ (reveal_C S P0 l)

lemma isStopLevel_mixR_of_G {τ : Ω → L.Lvl} (hτ : IsStopLevel S.G τ) :
    IsStopLevel (mixRF S hσ hP0 Z) τ :=
  isStopLevel_iff.2 fun i => mixR_G i (measurableSet_stop_le hτ i)

/-- On a cell `K ⊆ Zᶜ` inside `P₀` or `P₀ᶜ`, the mixture information is the principal's. -/
lemma mixR_le_cell (l : L.Lvl) {K : Set Ω} (hKZ : K ⊆ Zᶜ) (hKP : K ⊆ P0 ∨ Disjoint K P0) :
    mixRF S hσ hP0 Z l ≤ cellSig (S.G l) K := by
  refine sup_le ?_ (MeasurableSpace.generateFrom_le fun B hB => ?_)
  · rintro X ⟨B1, B2, h1, h2, e⟩
    rcases hKP with hK | hK
    · refine ⟨({ω | σ ω ≤ l} ∩ B1) ∪ ({ω | σ ω ≤ l}ᶜ ∩ B2),
        ((measurableSet_stop_le hσ l).inter h1).union ((measurableSet_stop_le hσ l).compl.inter h2), ?_⟩
      ext ω
      simp only [mem_inter_iff, mem_union, mem_setOf_eq, mem_compl_iff]
      constructor
      · rintro ⟨hX, hωK⟩
        refine ⟨?_, hωK⟩
        rcases (e ω).1 hX with h | h
        · exact Or.inl ⟨h.1.2, h.2⟩
        · exact Or.inr ⟨fun hs => h.1 ⟨hK hωK, hs⟩, h.2⟩
      · rintro ⟨h | h, hωK⟩
        · exact ⟨(e ω).2 (Or.inl ⟨⟨hK hωK, h.1⟩, h.2⟩), hωK⟩
        · exact ⟨(e ω).2 (Or.inr ⟨fun hc => h.1 hc.2, h.2⟩), hωK⟩
    · refine ⟨B2, h2, ?_⟩
      ext ω
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨hX, hωK⟩
        rcases (e ω).1 hX with h | h
        · exact absurd h.1.1 (Set.disjoint_left.1 hK hωK)
        · exact ⟨h.2, hωK⟩
      · rintro ⟨hY, hωK⟩
        exact ⟨(e ω).2 (Or.inr ⟨fun hc => Set.disjoint_left.1 hK hωK hc.1, hY⟩), hωK⟩
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hKZ hω.2 (hB.2 hω.1)

/-- Before `σ`, off `Z`, the mixture information is the principal's. -/
lemma mixR_le_cell_early (l : L.Lvl) :
    mixRF S hσ hP0 Z l ≤ cellSig (S.G l) (Zᶜ ∩ {ω | l < σ ω}) := by
  refine sup_le ?_ (MeasurableSpace.generateFrom_le fun B hB => ?_)
  · rintro X ⟨B1, B2, h1, h2, e⟩
    refine ⟨B2, h2, ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro ⟨hX, hωZ, hl⟩
      rcases (e ω).1 hX with h | h
      · exact absurd h.1.2 (not_le.2 hl)
      · exact ⟨h.2, hωZ, hl⟩
    · rintro ⟨hY, hωZ, hl⟩
      exact ⟨(e ω).2 (Or.inr ⟨fun hc => not_le.2 hl hc.2, hY⟩), hωZ, hl⟩
  · refine ⟨∅, @MeasurableSet.empty _ (S.G l), ?_⟩
    rw [empty_inter]
    exact eq_empty_of_forall_notMem fun ω hω => hω.2.1 (hB.2 hω.1)

lemma cell_repR (hfin : L.carrier.Finite) {K : Set Ω} (hKZ : K ⊆ Zᶜ)
    (hKP : K ⊆ P0 ∨ Disjoint K P0) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel (mixRF S hσ hP0 Z) ℓ) :
    ∃ τ, IsStopLevel S.G τ ∧ ∀ ω ∈ K, ℓ ω = τ ω := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hc : ∀ l, ∃ G, MeasurableSet[S.G l] G ∧ {ω | ℓ ω ≤ l} ∩ K = G ∩ K := fun l =>
    mixR_le_cell l hKZ hKP _ (measurableSet_stop_le hℓ l)
  choose G hG e using hc
  set R : L.Lvl → Set Ω := fun l => ⋃ k, ⋃ (_ : k ≤ l), G k
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => S.G.mono hk _ (hG k)
  refine ⟨firstHit hfin R, firstHit_stop hfin hR, fun ω hω => (firstHit_eq hfin fun l => ?_).symm⟩
  have hk : ∀ k, ℓ ω ≤ k ↔ ω ∈ G k := fun k => by
    have := congrArg (fun X => ω ∈ X) (e k)
    simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff, hω, and_true] at this
    exact this
  simp only [R, mem_iUnion, exists_prop]
  constructor
  · intro h; exact ⟨l, le_rfl, (hk l).1 h⟩
  · rintro ⟨k, hkl, hkG⟩; exact ((hk k).2 hkG).trans hkl

/-- Off `Z`, `min(ℓ, σ)` agrees with a principal stopping level. -/
lemma min_repR (hfin : L.carrier.Finite) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel (mixRF S hσ hP0 Z) ℓ) :
    ∃ g, IsStopLevel S.G g ∧ ∀ ω ∈ Zᶜ, g ω = min (ℓ ω) (σ ω) := by
  haveI : Finite L.Lvl := hfin.to_subtype
  have hc : ∀ l, ∃ G, MeasurableSet[S.G l] G ∧
      {ω | ℓ ω ≤ l} ∩ (Zᶜ ∩ {ω | l < σ ω}) = G ∩ (Zᶜ ∩ {ω | l < σ ω}) := fun l =>
    mixR_le_cell_early l _ (measurableSet_stop_le hℓ l)
  choose G hG e using hc
  set R0 : L.Lvl → Set Ω := fun l => {ω | σ ω ≤ l} ∪ G l
  set R : L.Lvl → Set Ω := fun l => ⋃ k, ⋃ (_ : k ≤ l), R0 k
  have hR : ∀ l, MeasurableSet[S.G l] (R l) := fun l =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      S.G.mono hk _ ((measurableSet_stop_le hσ k).union (hG k))
  refine ⟨firstHit hfin R, firstHit_stop hfin hR, fun ω hω => firstHit_eq (ℓ := fun ω => min (ℓ ω) (σ ω)) hfin fun l => ?_⟩
  have hk : ∀ k, min (ℓ ω) (σ ω) ≤ k ↔ ω ∈ R0 k := fun k => by
    simp only [R0, mem_union, mem_setOf_eq, min_le_iff]
    by_cases hs : σ ω ≤ k
    · simp [hs]
    · have hl : k < σ ω := lt_of_not_ge hs
      have := congrArg (fun X => ω ∈ X) (e k)
      simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff] at this
      have h2 : ℓ ω ≤ k ↔ ω ∈ G k := ⟨fun h => (this.1 ⟨h, hω, hl⟩).1,
        fun h => (this.2 ⟨h, hω, hl⟩).1⟩
      simp [hs, h2]
  simp only [R, mem_iUnion, exists_prop]
  constructor
  · intro h; exact ⟨l, le_rfl, (hk l).1 h⟩
  · rintro ⟨k, hkl, hkG⟩; exact ((hk k).2 hkG).trans hkl

end mixR

/-- A set measurable at every level is measurable at every stopping level. -/
lemma mem_stopSigma_of_all {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {A : Set Ω} (hA : ∀ l, MeasurableSet[F l] A) : MeasurableSet[stopSigma F ℓ] A :=
  measurableSet_stopSigma_of (le_iSup_F F ⟨L.top, top_mem L⟩ (hA _))
    fun i => (hA i).inter (measurableSet_stop_le hℓ i)

open Classical in
/-- Pasting an arbitrary measurable level on `Z` with a stopping level off `Z`, for a process that
knows every measurable subset of `Z` from the start. -/
lemma isStopLevel_pasteZ {F : Filtration L.Lvl m0} {Z : Set Ω}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ Z → MeasurableSet[F l] B)
    (hZ : MeasurableSet Z) {c₁ c₂ : Ω → L.Lvl} (h₁ : Measurable c₁) (h₂ : IsStopLevel F c₂) :
    IsStopLevel F (fun ω => if ω ∈ Z then c₁ ω else c₂ ω) := by
  refine isStopLevel_iff.2 fun i => ?_
  have e : {ω | (if ω ∈ Z then c₁ ω else c₂ ω) ≤ i} =
      (Z ∩ {ω | c₁ ω ≤ i}) ∪ (Zᶜ ∩ {ω | c₂ ω ≤ i}) := by
    ext ω; by_cases hω : ω ∈ Z <;> simp [hω]
  rw [e]
  exact (hZF i _ (hZ.inter (measurableSet_le h₁ measurable_const)) inter_subset_left).union
    ((hZF i Z hZ subset_rfl).compl.inter (measurableSet_stop_le h₂ i))

/-- Switching at an `F_s`-event between two stopping levels that lie above `s` on it. -/
lemma isStopLevel_ite_W {F : Filtration L.Lvl m0} {s σ1 σ2 : Ω → L.Lvl} (hs : IsStopLevel F s)
    (h1 : IsStopLevel F σ1) (h2 : IsStopLevel F σ2) {W : Set Ω} [DecidablePred (· ∈ W)]
    (hW : MeasurableSet[stopSigma F s] W) (hle1 : ∀ ω ∈ W, s ω ≤ σ1 ω)
    (hle2 : ∀ ω ∈ W, s ω ≤ σ2 ω) :
    IsStopLevel F (fun ω => if ω ∈ W then σ1 ω else σ2 ω) := by
  rw [isStopLevel_iff]
  intro i
  have hWi := measurableSet_stopSigma_inter hs hW i
  have e : {ω | (if ω ∈ W then σ1 ω else σ2 ω) ≤ i} =
      ((W ∩ {ω | s ω ≤ i}) ∩ {ω | σ1 ω ≤ i}) ∪
        ({ω | σ2 ω ≤ i} \ ((W ∩ {ω | s ω ≤ i}) ∩ {ω | σ2 ω ≤ i})) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_diff]
    by_cases hω : ω ∈ W
    · simp only [hω, if_true, true_and]
      constructor
      · intro h; exact Or.inl ⟨(hle1 ω hω).trans h, h⟩
      · rintro (h | ⟨h, hn⟩)
        · exact h.2
        · exact absurd ⟨(hle2 ω hω).trans h, h⟩ hn
    · simp [hω]
  rw [e]
  exact (hWi.inter (measurableSet_stop_le h1 i)).union
    ((measurableSet_stop_le h2 i).diff (hWi.inter (measurableSet_stop_le h2 i)))

/-! ### Integrals off `Z = {ξ < ε}` -/

lemma integral_compl_xi (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {f : Ω → ℝ} (hf : Measurable[MgS S] f) (hfi : Integrable f M.P) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) :
    ∫ ω, {ω | ξ ω < ε}ᶜ.indicator f ω ∂M.P = (1 - ε) * ∫ ω, f ω ∂M.P := by
  have hZ : MeasurableSet {ω | ξ ω < ε} := hξ measurableSet_Iio
  rw [indicator_compl]
  simp only [Pi.sub_apply]
  rw [integral_sub hfi (hfi.indicator hZ), integral_xi_ind S hξ hmap hind hf h0 h1]
  ring

/-! ### The sandbox agent off `Z` -/

/-- **Off `Z`, the principal-type sandbox agent does not stop before the reveal level `σ ≤ ℓ̄`.** -/
theorem sb_mix_ge {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ᵐ ω ∂M.P, ε ≤ ξ ω →
      σ ω ≤ lstar S (mixRL S hfin hσ hP0 {ω | ξ ω < ε}) M.v (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set F : Learning S := mixRL S hfin hσ hP0 Z with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  obtain ⟨g, hg, hgeq⟩ := min_repR (hP0 := hP0) (hσ := hσ) (Z := Z) hfin hℓsF
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  set W : Set Ω := Zᶜ ∩ {ω | ℓs ω < σ ω} with hWdef
  have hWs : MeasurableSet[stopSigma F.F ℓs] W :=
    (mem_stopSigma_of_all hℓsF hZc).inter (lt_mem_stopSigma hfin hℓsF (hFG hσ))
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓbar ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m :=
    isStopLevel_piece2 hℓsF (hFG hτ) hWs (fun ω hω => (le_of_lt hω.2).trans (hσb ω))
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact le_rfl
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  set g' : Ω → L.Lvl := fun ω => if ω ∈ {ω | g ω < σ ω} then g ω else ℓbar ω with hg'def
  have hg' : IsStopLevel S.G g' :=
    isStopLevel_ite_W hg hg hτ (lt_mem_stopSigma hfin hg hσ) (fun ω _ => le_rfl)
      (fun ω hω => (le_of_lt hω).trans (hσb ω))
  have hJg' : J M M.v g' ≤ J M M.v ℓbar := by
    have := hℓbar.1.2 g' hg'
    rwa [payVal_eq M hg' hvW, payVal_eq M hτ hvW] at this
  have e1 : (fun ω => rv M M.v m ω - rv M M.v ℓs ω) =
      Zᶜ.indicator (fun ω => rv M M.v ℓbar ω - rv M M.v g' ω) := by
    funext ω
    by_cases hz : ω ∈ Zᶜ
    · rw [indicator_of_mem hz]
      by_cases hlt : ℓs ω < σ ω
      · have hW : ω ∈ W := ⟨hz, hlt⟩
        have hgω : g ω = ℓs ω := by rw [hgeq ω hz]; exact min_eq_left hlt.le
        have hg'ω : g' ω = ℓs ω := by
          simp only [hg'def, mem_setOf_eq, hgω, if_pos hlt]
        simp only [rv, hmdef, if_pos hW, hg'ω]
      · have hW : ω ∉ W := fun h => hlt h.2
        have hgω : g ω = σ ω := by rw [hgeq ω hz]; exact min_eq_right (not_lt.1 hlt)
        have hg'ω : g' ω = ℓbar ω := by
          simp only [hg'def, mem_setOf_eq, hgω, lt_irrefl, if_false]
        simp only [rv, hmdef, if_neg hW, hg'ω, sub_self]
    · rw [indicator_of_notMem hz]
      have hW : ω ∉ W := fun h => hz h.1
      simp only [rv, hmdef, if_neg hW, sub_self]
  have hIm := integrable_rv M hvW (measurable_stop hm)
  have hIs := integrable_rv M hvW (measurable_stop hℓsF)
  have hIb := integrable_rv M hvW (measurable_stop hτ)
  have hIg := integrable_rv M hvW (measurable_stop hg')
  have hc := integral_compl_xi S hξ hmap hind
    (f := fun ω => rv M M.v ℓbar ω - rv M M.v g' ω)
    ((measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hg'))) (hIb.sub hIg) h0 h1
  rw [← hZdef] at hc
  have key : J M M.v m - J M M.v ℓs = (1 - ε) * (J M M.v ℓbar - J M M.v g') := by
    unfold J
    rw [← integral_sub hIm hIs, e1, hc, integral_sub hIb hIg]
  have hge : J M M.v ℓs ≤ J M M.v m := by nlinarith
  have hmopt : IsOpt S F M.v (sandbox ℓbar) m := ⟨hm, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans (by
    rw [hobj ℓs hℓsF hble, hobj m hm hmb]; exact EReal.coe_le_coe_iff.2 hge)⟩
  filter_upwards [hL.2 m hmopt] with ω h hξω
  by_contra hlt
  have hW : ω ∈ W := ⟨fun hz => (not_lt.2 hξω) hz, lt_of_not_ge hlt⟩
  simp only [hmdef, if_pos hW] at h
  exact absurd (lt_of_le_of_lt h (lt_of_not_ge hlt)) (not_lt.2 (hσb ω))

open Classical in
/-- **The infinite-subsidy regime of the continuation problem.** If a principal stopping level
`t ≥ h` meets an infinite subsidy with positive probability and almost surely some level above
`h` is open, then for a learning process that knows every subset of `Z = {ξ < ε}` from the
start, the agent's largest continuation solution is the last open level on `Z`, has finite
transfers, and lies above every continuation level with finite transfers off `Z`. -/
theorem cont_mix_regime {S : Setting M L} (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Learning S}
    (hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ {ω | ξ ω < ε} → MeasurableSet[F.F l] B)
    {u : StatePayoff} (hu : ContW L u) {ℓ : Ω → L.Lvl} (hℓ : IsContLStar S F u φ h ℓ)
    {ρ : Ω → L.Lvl} (hρ : IsStopLevel F.F ρ) (hρh : ∀ᵐ ω ∂M.P, h ω ≤ ρ ω)
    (hρf : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → φ (ρ ω) ω ≠ ⊤) :
    (∀ᵐ ω ∂M.P, ξ ω < ε → ℓ ω = lastNP hfin φ ω) ∧ (∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤) ∧
      (∀ᵐ ω ∂M.P, ε ≤ ξ ω → ρ ω ≤ ℓ ω) := by
  haveI := M.isProb
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set A : Set Ω := {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} with hAdef
  set lam : Ω → L.Lvl := lastNP hfin φ with hlam
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  have hAG : MeasurableSet[S.G ⟨L.top, top_mem L⟩] A :=
    (measurableSet_le (measurable_stop_G hh) (measurable_stop_G ht)).inter
      (phi_stop_meas_G hφ.2.1 ht (measurableSet_singleton ⊥))
  have hAMg := set_Mg S hAG
  have hAm : MeasurableSet A := (S.G.le _) _ hAG
  have hlamm : Measurable lam := measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.le l) le_rfl
  have htm := measurable_stop ht
  set Z1 : Set Ω := {ω | ξ ω < ε / 2} with hZ1
  set Z2 : Set Ω := {ω | ε / 2 ≤ ξ ω ∧ ξ ω < ε} with hZ2
  have hZ1m : MeasurableSet Z1 := hξ measurableSet_Iio
  have hZ2m : MeasurableSet Z2 :=
    (measurableSet_le measurable_const hξ).inter (measurableSet_lt hξ measurable_const)
  have hPA : 0 < M.P.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos htb (measure_ne_top _ _)
  have hA1 : M.P.real (A ∩ Z1) = M.P.real A * (ε / 2) :=
    realMeas_inter_xi S hξ hmap hind hAMg (by linarith) (by linarith)
  have hAZ : M.P.real (A ∩ Z) = M.P.real A * ε := realMeas_inter_xi S hξ hmap hind hAMg hε0.le hε1
  have hA2 : M.P.real (A ∩ Z2) = M.P.real A * (ε / 2) := by
    have e : A ∩ Z = (A ∩ Z1) ∪ (A ∩ Z2) := by
      ext ω; simp only [hZdef, hZ1, hZ2, mem_inter_iff, mem_union, mem_setOf_eq]
      constructor
      · rintro ⟨ha, hz⟩
        by_cases h' : ξ ω < ε / 2
        · exact Or.inl ⟨ha, h'⟩
        · exact Or.inr ⟨ha, not_lt.1 h', hz⟩
      · rintro (⟨ha, h'⟩ | ⟨ha, -, h'⟩)
        · exact ⟨ha, by linarith⟩
        · exact ⟨ha, h'⟩
    have hd : Disjoint (A ∩ Z1) (A ∩ Z2) := by
      rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨-, h2, -⟩
      simp only [hZ1, mem_setOf_eq] at h1; linarith
    have := measureReal_union (μ := M.P) hd (hAm.inter hZ2m)
    rw [← e, hAZ, hA1] at this
    linarith
  have hpos : ∀ T : Set Ω, MeasurableSet T → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      M.P (A ∩ T) ≠ 0 := by
    intro T _ hT h0
    have : M.P.real (A ∩ T) = 0 := by rw [measureReal_def, h0]; rfl
    rw [hT] at this
    have : 0 < M.P.real A * (ε / 2) := mul_pos hPA (by linarith)
    linarith
  -- a.s. some level above `h` is open, hence `λ ≥ h` with finite transfers
  have hex : ∀ᵐ ω ∂M.P, ∃ k, h ω ≤ k ∧ φ k ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    by_contra hno; push_neg at hno
    exact hω hno
  have hlamh : ∀ᵐ ω ∂M.P, h ω ≤ lam ω ∧ φ (lam ω) ω ≠ ⊤ := by
    filter_upwards [hex] with ω ⟨k, hk, hk'⟩
    exact ⟨hk.trans (le_lastNP hfin φ hk'), lastNP_ne_top hfin φ ⟨k, hk'⟩⟩
  let c : Set Ω → Ω → L.Lvl := fun T ω =>
    if ω ∈ Z then (if ω ∈ A ∩ T then t ω else lam ω) else ρ ω
  have hcF : ∀ T, MeasurableSet T → IsStopLevel F.F (c T) := fun T hT =>
    isStopLevel_pasteZ hZF hZm (Measurable.ite (hAm.inter hT) htm hlamm) hρ
  have hch : ∀ T, ∀ᵐ ω ∂M.P, h ω ≤ c T ω := fun T => by
    filter_upwards [hlamh, hρh] with ω h1 h2
    simp only [c]; split_ifs with hz ha
    · exact ha.1.1
    · exact h1.1
    · exact h2
  have hcopt : ∀ T, MeasurableSet T → T ⊆ Z → M.P.real (A ∩ T) = M.P.real A * (ε / 2) →
      agentObj S F u φ (c T) = ⊤ := by
    intro T hT hTZ hTr
    refine agentObj_top hfin hφ F hu (hcF T hT) ?_ ?_
    · filter_upwards [hlamh, hρf] with ω hω hωρ
      by_cases hz : ω ∈ Z
      · by_cases ha : ω ∈ A ∩ T
        · simp only [c, if_pos hz, if_pos ha]
          have : φ (t ω) ω = ⊥ := ha.1.2
          rw [this]; exact bot_ne_top
        · simp only [c, if_pos hz, if_neg ha]; exact hω.2
      · simp only [c, if_neg hz]
        exact hωρ (not_lt.1 hz)
    · refine fun h0 => hpos T hT hTr (measure_mono_null (fun ω hω => ?_) h0)
      have hz : ω ∈ Z := hTZ hω.2
      simp only [c, mem_setOf_eq, if_pos hz, if_pos hω]
      exact hω.1.2
  have hZ1Z : Z1 ⊆ Z := fun ω (h' : ξ ω < ε / 2) => show ξ ω < ε by linarith
  have hZ2Z : Z2 ⊆ Z := fun ω h' => h'.2
  have hc1 := hcopt Z1 hZ1m hZ1Z hA1
  have hc2 := hcopt Z2 hZ2m hZ2Z hA2
  have hle : ∀ T, MeasurableSet T → agentObj S F u φ (c T) = ⊤ → ∀ᵐ ω ∂M.P, c T ω ≤ ℓ ω :=
    fun T hT htop => hℓ.2 _ ⟨hcF T hT, hch T, fun ℓ' _ _ => by rw [htop]; exact le_top⟩
  have hl1 := hle Z1 hZ1m hc1
  have hl2 := hle Z2 hZ2m hc2
  have hobj : agentObj S F u φ ℓ = ⊤ := top_le_iff.1 (hc1 ▸ hℓ.1.2.2 _ (hcF Z1 hZ1m) (hch Z1))
  have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≠ ⊤ :=
    ae_ne_top_of_obj hφ F u hℓ.1.1 (by rw [hobj]; exact top_ne_bot)
  refine ⟨?_, hfin', ?_⟩
  · filter_upwards [hl1, hl2, hfin'] with ω h1 h2 hf hz
    have hzZ : ω ∈ Z := hz
    refine le_antisymm (le_lastNP hfin φ hf) ?_
    by_cases hz1 : ω ∈ Z1
    · have hn : ω ∉ A ∩ Z2 := fun h' => by
        have := h'.2.1; simp only [hZ1, mem_setOf_eq] at hz1; linarith
      simp only [c, if_pos hzZ, if_neg hn] at h2
      exact h2
    · have hn : ω ∉ A ∩ Z1 := fun h' => hz1 h'.2
      simp only [c, if_pos hzZ, if_neg hn] at h1
      exact h1
  · filter_upwards [hl1] with ω h1 hz
    have hz' : ω ∉ Z := fun h' => absurd h' (not_lt.2 hz)
    simp only [c, if_neg hz'] at h1
    exact h1

/-! ### Using conditional weak dominance -/

/-- Conditional weak dominance, read on true-state payoffs for the principal-type agent. -/
lemma dom_rv {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω) :
    ∫ ω in A ∩ {ω | h ω < lstar S F M.v (sandbox ℓbar) ω},
        rv M M.v (lstar S F M.v (sandbox ℓbar)) ω ∂M.P ≤
      ∫ ω in A ∩ {ω | h ω < lstar S F M.v (sandbox ℓbar) ω},
        rv M M.v (contLStar S F M.v φ h) ω ∂M.P := by
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hE : MeasurableSet[stopSigma F.F h] {ω | h ω < ℓs ω} := lt_mem_stopSigma hfin hhF hℓsF
  have hAE := hAF.inter hE
  have hAEs : MeasurableSet[stopSigma F.F ℓs] (A ∩ {ω | h ω < ℓs ω}) := by
    have := measurableSet_stopSigma_inter_le' hhF hℓsF hAE
    rwa [show (A ∩ {ω | h ω < ℓs ω}) ∩ {ω | h ω ≤ ℓs ω} = A ∩ {ω | h ω < ℓs ω} from
      inter_eq_left.2 fun ω hω => show h ω ≤ ℓs ω from le_of_lt hω.2] at this
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] ((A ∩ {ω | h ω < ℓs ω}) ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hAE
  have hB2ae : ((A ∩ {ω | h ω < ℓs ω}) ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P]
      (A ∩ {ω | h ω < ℓs ω} : Set Ω) := by
    filter_upwards [hℓ'h] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have hd := hW F M.v (v_prefs M) A hA
  simp only [contEvent] at hd
  rw [← hℓsdef, ← hℓ'def] at hd
  have L1 : ∫ ω in A ∩ {ω | h ω < ℓs ω}, princRV M F.F ℓs ω ∂M.P =
      ∫ ω in A ∩ {ω | h ω < ℓs ω}, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    exact setIntegral_ind_belief M hℓsF hvW hAEs
  have L2 : ∫ ω in A ∩ {ω | h ω < ℓs ω}, princRV M F.F ℓ' ω ∂M.P =
      ∫ ω in A ∩ {ω | h ω < ℓs ω}, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  rw [L1, L2] at hd
  exact hd

/-- **The dominance inequality off `Z`.** If off `Z = {ξ < ε}` the sandbox agent continues past
`h` on `A`, the principal's gain from the sandbox over `φ` on `A ∖ Z` is at most `2Cε`. -/
lemma dom_eps {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    (hAZ : ∀ᵐ ω ∂M.P, ω ∈ A → ε ≤ ξ ω → h ω < lstar S F M.v (sandbox ℓbar) ω) :
    ∫ ω, (A ∩ {ω | ξ ω < ε}ᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
      rv M M.v (contLStar S F M.v φ h) ω) ω ∂M.P ≤ 2 * C * ε := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAm : MeasurableSet A := stopSigma_le _ _ _ hA
  set E : Set Ω := {ω | h ω < ℓs ω} with hEdef
  have hEm : MeasurableSet E := stopSigma_le _ _ _ (lt_mem_stopSigma hfin hhF hℓsF)
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set D : Ω → ℝ := fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω with hDdef
  have hDi : Integrable D M.P :=
    (integrable_rv M hvW (measurable_stop hℓsF)).sub (integrable_rv M hvW (measurable_stop hℓ'F))
  have hd := dom_rv hτ hfin hh hW F hA hℓ'F hℓ'h
  rw [← hℓsdef, ← hℓ'def] at hd
  have hd0 : ∫ ω, (A ∩ E).indicator D ω ∂M.P ≤ 0 := by
    rw [integral_indicator (hAm.inter hEm)]
    simp only [hDdef]
    rw [integral_sub ((integrable_rv M hvW (measurable_stop hℓsF)).integrableOn)
      ((integrable_rv M hvW (measurable_stop hℓ'F)).integrableOn)]
    linarith
  have hsplit : (A ∩ E).indicator D = fun ω =>
      ((A ∩ E) ∩ Zᶜ).indicator D ω + ((A ∩ E) ∩ Z).indicator D ω := by
    funext ω
    by_cases hz : ω ∈ Z
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
  have hI1 : Integrable (((A ∩ E) ∩ Zᶜ).indicator D) M.P :=
    hDi.indicator ((hAm.inter hEm).inter hZm.compl)
  have hI2 : Integrable (((A ∩ E) ∩ Z).indicator D) M.P := hDi.indicator ((hAm.inter hEm).inter hZm)
  rw [hsplit, integral_add hI1 hI2] at hd0
  have hZpart : -(2 * C * ε) ≤ ∫ ω, ((A ∩ E) ∩ Z).indicator D ω ∂M.P := by
    have hb : ∀ ω, -(Z.indicator (fun _ => 2 * C) ω) ≤ ((A ∩ E) ∩ Z).indicator D ω := by
      intro ω
      by_cases hz : ω ∈ Z
      · rw [indicator_of_mem hz]
        by_cases ha : ω ∈ (A ∩ E) ∩ Z
        · rw [indicator_of_mem ha]
          have := hC ℓs ω; have := hC ℓ' ω
          simp only [hDdef]
          rw [abs_le] at *; linarith
        · rw [indicator_of_notMem ha]
          have := hC ℓs ω; have := abs_nonneg (rv M M.v ℓs ω); linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]; simp
    have hint := integral_mono ((integrable_const (2 * C)).indicator hZm).neg hI2 hb
    simp only [Pi.neg_apply] at hint
    rw [integral_neg, integral_indicator_const _ hZm, realMeas_xi M hξ hmap h0 h1] at hint
    simp only [smul_eq_mul] at hint
    linarith
  have hae : (A ∩ Zᶜ).indicator D =ᵐ[M.P] ((A ∩ E) ∩ Zᶜ).indicator D := by
    filter_upwards [hAZ] with ω hω
    by_cases ha : ω ∈ A ∩ Zᶜ
    · have hE : ω ∈ E := hω ha.1 (not_lt.1 ha.2)
      rw [indicator_of_mem ha, indicator_of_mem (show ω ∈ (A ∩ E) ∩ Zᶜ from ⟨⟨ha.1, hE⟩, ha.2⟩)]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun h' => ha ⟨h'.1.1, h'.2⟩)]
  rw [integral_congr_ae hae]
  linarith

/-! ### Step C1: the largest finite-cost continuation level -/

lemma le_topLvV (l : L.Lvl) : l ≤ (⟨L.top, top_mem L⟩ : L.Lvl) := (lvl_le_iff _ _).2 (le_top' l)


/-- An event determined by `θ` and the principal's final information that is null off `Z` is
null. -/
lemma null_of_off_Z (S : Setting M L) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {B : Set Ω} (hB : MeasurableSet[MgS S] B) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (h : ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∉ B) : M.P B = 0 := by
  refine null_of_xi_ge S hξ hmap hind hB h0 h1 ?_
  rw [ae_iff] at h
  refine measure_mono_null (fun ω (hω : ω ∈ B ∩ {ω | ε ≤ ξ ω}) => ?_) h
  intro hc; exact hc hω.2 hω.1

/-- **The mixture without revelation identifies the largest finite-cost continuation level.** -/
theorem cont_kappa {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {t : Ω → L.Lvl}
    (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ κ : Ω → L.Lvl, IsStopLevel S.G κ ∧ (∀ ω, h ω ≤ κ ω) ∧ (∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤) ∧
      (∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
        (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ κ ω) ∧
      (∀ᵐ ω ∂M.P, ε ≤ ξ ω → contLStar S (mixRL S hfin hℓbar.1.1 MeasurableSet.empty
        {ω | ξ ω < ε}) M.v φ h ω = κ ω) := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  set F : Learning S := mixRL S hfin hτ MeasurableSet.empty Z with hFdef
  have hZF : ∀ l (B : Set Ω), MeasurableSet B → B ⊆ Z → MeasurableSet[F.F l] B :=
    fun l B hB hBZ => mixR_sub (hσ := hτ) (hP0 := MeasurableSet.empty) l hB hBZ
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hτ) (hP0 := MeasurableSet.empty) (Z := Z) ht
  have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  obtain ⟨ρ, hρ, hρh, hρf⟩ := exists_rho hfin hφ.1.1 hh hQ
  have reg := cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind hε0 hε1.le hZF hvW hℓ (hFG hρ)
    (ae_of_all _ hρh) (hρf.mono fun ω h' _ => h')
  obtain ⟨τ, hτG, hτe⟩ := cell_repR (hσ := hτ) (hP0 := MeasurableSet.empty) (Z := Z) hfin
    (K := Zᶜ) subset_rfl (Or.inr (disjoint_empty _)) hℓ.1.1
  have hMg : ∀ {B : Set Ω}, MeasurableSet[S.G ⟨L.top, top_mem L⟩] B → MeasurableSet[MgS S] B :=
    fun hB => set_Mg S hB
  -- `τ` has finite cost and lies above `h`
  have hτf : ∀ᵐ ω ∂M.P, φ (τ ω) ω ≠ ⊤ := by
    have hB := hMg (phi_stop_meas_G hφ.2.1 hτG (measurableSet_singleton ⊤))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [reg.2.1] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; apply h1; rw [hτe ω hz']; exact hc)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  have hτh : ∀ᵐ ω ∂M.P, h ω ≤ τ ω := by
    have hB := hMg (measurableSet_lt (measurable_stop_G hτG) (measurable_stop_G hh))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [hℓ.1.2.1] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; rw [hτe ω hz'] at h1; exact absurd hc (not_lt.2 h1))
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω
    simpa only [mem_setOf_eq, not_lt] using hω
  refine ⟨fun ω => max (τ ω) (h ω), isStopLevel_max hτG hh, fun ω => le_max_right _ _, ?_, ?_, ?_⟩
  · filter_upwards [hτf, hτh] with ω h1 h2
    rw [max_eq_left h2]; exact h1
  · intro ρ' hρ' hρ'h hρ'f
    have hle := (cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind hε0 hε1.le hZF hvW hℓ (hFG hρ')
      hρ'h (hρ'f.mono fun ω h' _ => h')).2.2
    have hB := hMg (measurableSet_lt (measurable_stop_G hτG) (measurable_stop_G hρ'))
    have h0 := null_of_off_Z S hξ hmap hind hB hε0.le hε1 (by
      filter_upwards [hle] with ω h1 hz
      have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
      intro hc; have h2 := h1 hz; rw [hτe ω hz'] at h2; exact absurd hc (not_lt.2 h2))
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω
    simp only [mem_setOf_eq, not_lt] at hω
    exact hω.trans (le_max_left _ _)
  · filter_upwards [hτh] with ω h1 hz
    have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
    rw [hτe ω hz', max_eq_left h1]

lemma lt_mem_stopSigma_right (hfin : L.carrier.Finite) {G : Filtration L.Lvl m0}
    {τ s : Ω → L.Lvl} (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G s] {ω | τ ω < s ω} := by
  have e : {ω | τ ω < s ω} = {ω | s ω ≤ τ ω}ᶜ := by ext ω; simp [not_le]
  rw [e]; exact (le_mem_stopSigma hfin hs hτ).compl

/-- **Step C1.** Under conditional weak dominance and a reachable infinite subsidy, `ℓ̄` is, on
`{h < ℓ̄}`, the largest continuation level with finite transfers. -/
theorem cont_C1 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∃ κ : Ω → L.Lvl, IsStopLevel S.G κ ∧ (∀ ω, h ω ≤ κ ω) ∧ (∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤) ∧
      (∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
        (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ κ ω) ∧
      (∀ᵐ ω ∂M.P, h ω < ℓbar ω → κ ω = ℓbar ω) := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨κ, hκ, hκh, hκf, hκmax, -⟩ := cont_kappa hℓbar hfin hφ hwp hh ht htb hQ hξ hmap hind
    (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBl : MeasurableSet[stopSigma S.G ℓbar] B := lt_mem_stopSigma_right hfin hh hτ
  have hBMg : MeasurableSet[MgS S] B :=
    set_Mg S (measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ))
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  set f : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v κ ω with hfdef
  have hfMg : Measurable[MgS S] (B.indicator f) :=
    Measurable.indicator (m := MgS S) ((measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hκ))) hBMg
  have hfi : Integrable (B.indicator f) M.P :=
    ((integrable_rv M hvW (measurable_stop hτ)).sub
      (integrable_rv M hvW (measurable_stop hκ))).indicator hBm
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, B.indicator f ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    obtain ⟨κe, hκe, hκeh, hκef, hκemax, hℓ'e⟩ :=
      cont_kappa hℓbar hfin hφ hwp hh ht htb hQ hξ hmap hind h0 h1
    have hκeq : ∀ᵐ ω ∂M.P, κe ω = κ ω := by
      filter_upwards [hκmax κe hκe (ae_of_all _ hκeh) hκef,
        hκemax κ hκ (ae_of_all _ hκh) hκf] with ω a b
      exact le_antisymm a b
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    set F : Learning S := mixRL S hfin hτ MeasurableSet.empty Z with hFdef
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    have hsb := sb_mix_ge hℓbar hfin hτ (fun _ => le_rfl) MeasurableSet.empty hξ hmap hind
      h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → h ω < lstar S F M.v (sandbox ℓbar) ω := by
      filter_upwards [hsb] with ω h1 hB hz
      exact lt_of_lt_of_le hB (h1 hz)
    have hde := dom_eps hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    have hae : (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
        rv M M.v (contLStar S F M.v φ h) ω) =ᵐ[M.P] Zᶜ.indicator (B.indicator f) := by
      filter_upwards [hsb, hble, hℓ'e, hκeq] with ω e1 e2 e3 e4
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        rw [indicator_of_mem hz]
        by_cases hb : ω ∈ B
        · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩), indicator_of_mem hb]
          have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
          have hc : contLStar S F M.v φ h ω = κ ω := (e3 hz').trans e4
          simp only [hfdef, rv, hs, hc]
        · rw [indicator_of_notMem (fun h' => hb h'.1), indicator_of_notMem hb]
      · rw [indicator_of_notMem (fun h' => hz h'.2), indicator_of_notMem hz]
    rw [integral_congr_ae hae, integral_compl_xi S hξ hmap hind hfMg hfi h0.le h1.le] at hde
    linarith
  have hX : ∫ ω, B.indicator f ω ∂M.P ≤ 0 := nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by
    have := hineq ε h0 h1; linarith
  set κ' : Ω → L.Lvl := fun ω => if ω ∈ B then κ ω else ℓbar ω with hκ'def
  have hκ' : IsStopLevel S.G κ' := isStopLevel_ite_mixed hh hκ hτ hBh hBl fun ω _ => hκh ω
  have hJ : J M M.v κ' - J M M.v ℓbar = -∫ ω, B.indicator f ω ∂M.P := by
    unfold J
    rw [← integral_sub (integrable_rv M hvW (measurable_stop hκ'))
      (integrable_rv M hvW (measurable_stop hτ)), ← integral_neg]
    congr 1; funext ω
    by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, hfdef, rv, hκ'def, if_pos hb]; ring
    · simp only [indicator_of_notMem hb, rv, hκ'def, if_neg hb, sub_self, neg_zero]
  have hopt : IsPrincipalOpt S κ' := ⟨hκ', fun ℓ'' h'' => (hℓbar.1.2 ℓ'' h'').trans (by
    rw [payVal_eq M hτ hvW, payVal_eq M hκ' hvW]; linarith)⟩
  have heq := huniq κ' ℓbar hopt hℓbar.1
  refine ⟨κ, hκ, hκh, hκf, hκmax, ?_⟩
  filter_upwards [heq] with ω h1 hB
  simp only [hκ'def, if_pos (show ω ∈ B from hB)] at h1
  exact h1

/-! ### Step C2: every level above `ℓ̄` is prohibited on `{h < ℓ̄}` -/

theorem cont_C2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨κ, hκ, hκh, hκf, hκmax, hκB⟩ := cont_C1 hℓbar huniq hfin hφ hwp hh ht htb hQ hW
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBG : MeasurableSet[S.G topL] B :=
    measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)
  set κ2 : Ω → L.Lvl := fun ω => if ω ∈ B then ℓbar ω else κ ω with hκ2def
  have hκ2 : IsStopLevel S.G κ2 :=
    isStopLevel_ite_ge hh hτ hκ hBh (fun ω hω => le_of_lt hω) (fun ω _ => hκh ω)
  have hκ2h : ∀ ω, h ω ≤ κ2 ω := fun ω => by
    simp only [hκ2def]; split_ifs with hb
    · exact le_of_lt hb
    · exact hκh ω
  have hκ2f : ∀ᵐ ω ∂M.P, φ (κ2 ω) ω ≠ ⊤ := by
    filter_upwards [hκf, hκB] with ω h1 h2
    simp only [hκ2def]; split_ifs with hb
    · rw [← h2 hb]; exact h1
    · exact h1
  set lam := lastNP hfin φ with hlamdef
  have hlamG : Measurable[S.G topL] lam :=
    measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.mono (le_topLvV l)) le_rfl
  set D : Set Ω := B ∩ {ω | ℓbar ω < lam ω} with hDdef
  have hDG : MeasurableSet[S.G topL] D := hBG.inter (measurableSet_lt (measurable_stop_G hτ) hlamG)
  set P0 : Set Ω := D ∩ {ω | M.θ ω = 0} with hP0def
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hP0m : MeasurableSet P0 := ((S.G.le _) _ hDG).inter hθ0m
  have hP0Mg : MeasurableSet[MgS S] P0 :=
    (set_Mg S hDG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  set Rν : L.Lvl → Set Ω := fun l => {ω | ℓbar ω < l ∧ φ l ω ≠ ⊤} with hRνdef
  have hRν : ∀ l, MeasurableSet[S.G l] (Rν l) := fun l => by
    have e : Rν l = {ω | l ≤ ℓbar ω}ᶜ ∩ {ω | φ l ω ≠ ⊤} := by
      ext ω; simp [hRνdef, not_le]
    rw [e]
    exact (measurableSet_le_stop hfin hτ l).compl.inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ν : Ω → L.Lvl := firstHit hfin Rν with hνdef
  have hνG : IsStopLevel S.G ν := firstHit_stop hfin hRν
  have hνge : ∀ ω, ℓbar ω ≤ ν ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rν k
    · exact le_of_lt (firstHit_mem hfin Rν hex).1
    · push_neg at hex
      rw [show ν ω = topL from firstHit_none hfin Rν hex]; exact le_topLvV _
  have hex : ∀ᵐ ω ∂M.P, ∃ k, φ k ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    by_contra hno; push_neg at hno
    exact hω fun l _ => hno l
  have hνD : ∀ᵐ ω ∂M.P, ω ∈ D → ℓbar ω < ν ω ∧ φ (ν ω) ω ≠ ⊤ := by
    filter_upwards [hex] with ω hω hD
    have : ω ∈ Rν (lam ω) := ⟨hD.2, lastNP_ne_top hfin φ hω⟩
    exact firstHit_mem hfin Rν ⟨_, this⟩
  -- the bad part of `D` is null
  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (ℓbar ω) - M.v.bad (ν ω) with hgdef
  have hgI : Integrable g M.P := (hbadI (measurable_stop hτ)).sub (hbadI (measurable_stop hνG))
  have hgi : Integrable (P0.indicator g) M.P := hgI.indicator hP0m
  have hgMg : Measurable[MgS S] (P0.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hτ) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hνG) hvW.2)) hP0Mg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, P0.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRL S hfin hτ hP0m Z with hFdef
    have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F.F l] B' :=
      fun l B' hB' hBZ => mixR_sub (hσ := hτ) (hP0 := hP0m) l hB' hBZ
    have hFG : ∀ {s : Ω → L.Lvl}, IsStopLevel S.G s → IsStopLevel F.F s := fun hs =>
      isStopLevel_mixR_of_G (hσ := hτ) (hP0 := hP0m) (Z := Z) hs
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have hP0s : MeasurableSet[stopSigma F.F ℓbar] P0 := by
      refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
        (fun i => mixR_P0 (S := S) (hσ := hτ) (hP0 := hP0m) (Z := Z) i)
      have := mixR_P0 (S := S) (hσ := hτ) (hP0 := hP0m) (Z := Z) topL
      rwa [show P0 ∩ {ω | ℓbar ω ≤ topL} = P0 from
        inter_eq_left.2 fun ω _ => le_topLvV _] at this
    set ρ : Ω → L.Lvl := fun ω => if ω ∈ P0 then ν ω else κ2 ω with hρdef
    have hρ : IsStopLevel F.F ρ :=
      isStopLevel_ite_W (hFG hτ) (hFG hνG) (hFG hκ2) hP0s (fun ω _ => hνge ω)
        (fun ω hω => by simp only [hκ2def, if_pos hω.1.1, le_refl])
    have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
      simp only [hρdef]; split_ifs with hp
      · exact (le_of_lt hp.1.1).trans (hνge ω)
      · exact hκ2h ω
    have hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
      filter_upwards [hνD, hκ2f] with ω h1 h2
      simp only [hρdef]; split_ifs with hp
      · exact (h1 hp.1).2
      · exact h2
    have reg := cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind h0 h1.le hZF hvW hℓ hρ
      (ae_of_all _ hρh) (hρf.mono fun ω h' _ => h')
    obtain ⟨τ1, hτ1, hτ1e⟩ := cell_repR (hσ := hτ) (hP0 := hP0m) (Z := Z) hfin
      (K := Zᶜ ∩ P0ᶜ) inter_subset_left
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓ.1.1
    have hgood : ∀ {A : Set Ω}, MeasurableSet[S.G topL] A →
        (∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 1 → ω ∉ A) → M.P A = 0 := by
      intro A hA hn
      by_contra hne
      apply pos_good hp0 (Gtop_le_top' S _ hA) hne
      refine null_of_off_Z S hξ hmap hind
        ((set_Mg S hA).inter (θ_meas_Mg S (measurableSet_singleton 1))) h0.le h1 ?_
      filter_upwards [hn] with ω hω hz hc
      exact hω hz hc.2 hc.1
    have hKof : ∀ ω, ε ≤ ξ ω → M.θ ω = 1 → ω ∈ Zᶜ ∩ P0ᶜ := fun ω hz hθ =>
      ⟨fun h'' => (not_lt.2 hz) h'', fun h'' => by
        have := h''.2; simp only [mem_setOf_eq] at this; rw [hθ] at this; exact one_ne_zero this⟩
    have hτ1f : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ := by
      have h0' := hgood (phi_stop_meas_G hφ.2.1 hτ1 (measurableSet_singleton ⊤)) (by
        filter_upwards [reg.2.1] with ω h1' hz hθ
        intro hc; apply h1'; rw [hτ1e ω (hKof ω hz hθ)]; exact hc)
      rw [measure_eq_zero_iff_ae_notMem] at h0'; exact h0'
    have hτ1h : ∀ᵐ ω ∂M.P, h ω ≤ τ1 ω := by
      have h0' := hgood (measurableSet_lt (measurable_stop_G hτ1) (measurable_stop_G hh)) (by
        filter_upwards [hℓ.1.2.1] with ω h1' hz hθ
        intro hc; rw [hτ1e ω (hKof ω hz hθ)] at h1'; exact absurd hc (not_lt.2 h1'))
      rw [measure_eq_zero_iff_ae_notMem] at h0'
      filter_upwards [h0'] with ω hω
      simpa only [mem_setOf_eq, not_lt] using hω
    have hτ1κ := hκmax τ1 hτ1 hτ1h hτ1f
    have hsb := sb_mix_ge hℓbar hfin hτ (fun _ => le_rfl) hP0m hξ hmap hind h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → h ω < lstar S F M.v (sandbox ℓbar) ω := by
      filter_upwards [hsb] with ω h1 hB hz
      exact lt_of_lt_of_le hB (h1 hz)
    have hde := dom_eps hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    rw [← hℓ'def] at hde
    have hlow : Zᶜ.indicator (P0.indicator g) ≤ᵐ[M.P]
        (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω) := by
      filter_upwards [hsb, hble, reg.2.2, hτ1κ, hκB] with ω e1 e2 e3 e4 e5
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
        by_cases hp : ω ∈ P0
        · have hb : ω ∈ B := hp.1.1
          rw [indicator_of_mem hz, indicator_of_mem hp,
            indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
          have hθ : M.θ ω = 0 := hp.2
          have hle := e3 hz'
          simp only [hρdef, if_pos hp] at hle
          simp only [hgdef, rv_zero M.v hθ, hs]
          linarith [bad_le M.hv hle]
        · rw [indicator_of_mem hz, indicator_of_notMem hp]
          by_cases hb : ω ∈ B
          · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
            have h1' : ℓ' ω = τ1 ω := hτ1e ω ⟨hz, hp⟩
            have hup : ℓ' ω ≤ ℓbar ω := by rw [h1', ← e5 hb]; exact e4
            have hlo := e3 hz'
            simp only [hρdef, if_neg hp, hκ2def, if_pos hb] at hlo
            have : ℓ' ω = ℓbar ω := le_antisymm hup hlo
            simp only [rv, hs, this, sub_self, le_refl]
          · rw [indicator_of_notMem (fun h' => hb h'.1)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable ((B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω)) M.P :=
      ((integrable_rv M hvW (measurable_stop (isLStar_lstar
        ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))).1.1)).sub
        (integrable_rv M hvW (measurable_stop hℓ.1.1))).indicator
        ((stopSigma_le _ _ _ hBh).inter hZm.compl)
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    linarith
  have hX : ∫ ω, P0.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hP00 : M.P P0 = 0 := by
    refine null_of_pos_setIntegral_nonpos hP0m hgI.integrableOn ?_ ?_
    · filter_upwards [hνD] with ω h1 hp
      exact sub_pos.2 (bad_lt M.hv (h1 hp.1).1)
    · rw [← integral_indicator hP0m]; exact hX
  have hD0 : M.P D = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 (Gtop_le_top' S _ hDG) hne hP00
  rw [measure_eq_zero_iff_ae_notMem] at hD0
  filter_upwards [hD0] with ω hω hB l hl
  by_contra hne
  exact hω ⟨hB, lt_of_lt_of_le hl (le_lastNP hfin φ hne)⟩

/-! ### Step C3: no level strictly between `h` and `ℓ̄` on `{h < ℓ̄}` -/

theorem cont_C3 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω < l → ℓbar ω ≤ l := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨κ, hκ, hκh, hκf, hκmax, hκB⟩ := cont_C1 hℓbar huniq hfin hφ hwp hh ht htb hQ hW
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBG : MeasurableSet[S.G topL] B :=
    measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  set κ2 : Ω → L.Lvl := fun ω => if ω ∈ B then ℓbar ω else κ ω with hκ2def
  have hκ2 : IsStopLevel S.G κ2 :=
    isStopLevel_ite_ge hh hτ hκ hBh (fun ω hω => le_of_lt hω) (fun ω _ => hκh ω)
  have hκ2h : ∀ ω, h ω ≤ κ2 ω := fun ω => by
    simp only [hκ2def]; split_ifs with hb
    · exact le_of_lt hb
    · exact hκh ω
  have hκ2f : ∀ᵐ ω ∂M.P, φ (κ2 ω) ω ≠ ⊤ := by
    filter_upwards [hκf, hκB] with ω h1 h2
    simp only [hκ2def]; split_ifs with hb
    · rw [← h2 hb]; exact h1
    · exact h1
  -- the first level after `h`, and the reveal level `τ₀`
  set Hl : L.Lvl → Set Ω := fun l => {ω' | h ω' < l} with hHldef
  have hHl : ∀ l, MeasurableSet[S.G l] (Hl l) := by
    intro l
    have e : Hl l = ⋃ k : L.Lvl, ⋃ (_ : k < l), {ω | h ω ≤ k} := by
      ext ω; simp only [hHldef, mem_setOf_eq, mem_iUnion, exists_prop]
      exact ⟨fun hl => ⟨h ω, hl, le_rfl⟩, fun ⟨k, hk, hk'⟩ => lt_of_le_of_lt hk' hk⟩
    rw [e]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
      S.G.mono hk.le _ (measurableSet_stop_le hh k)
  set ρ1 : Ω → L.Lvl := firstHit hfin Hl with hρ1def
  have hρ1 : IsStopLevel S.G ρ1 := firstHit_stop hfin hHl
  set τ0 : Ω → L.Lvl := fun ω => min (ρ1 ω) (ℓbar ω) with hτ0def
  have hτ0 : IsStopLevel S.G τ0 := isStopLevel_min hρ1 hτ
  have hτ0b : ∀ ω, τ0 ω ≤ ℓbar ω := fun ω => min_le_right _ _
  have hτ0B : ∀ ω ∈ B, h ω < τ0 ω := fun ω hB =>
    lt_min (firstHit_mem hfin Hl ⟨ℓbar ω, hB⟩) hB
  set N : Set Ω := B ∩ {ω | τ0 ω < ℓbar ω} with hNdef
  have hNG : MeasurableSet[S.G topL] N :=
    hBG.inter (measurableSet_lt (measurable_stop_G hτ0) (measurable_stop_G hτ))
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  set Y : Set Ω := N ∩ {ω | M.θ ω = 0} with hYdef
  have hYm : MeasurableSet Y := ((S.G.le _) _ hNG).inter hθ0m
  have hYMg : MeasurableSet[MgS S] Y :=
    (set_Mg S hNG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (τ0 ω) - M.v.bad (ℓbar ω) with hgdef
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => sub_nonneg.2 (bad_le M.hv (hτ0b ω))
  have hgI : Integrable g M.P := (hbadI (measurable_stop hτ0)).sub (hbadI (measurable_stop hτ))
  have hgi : Integrable (Y.indicator g) M.P := hgI.indicator hYm
  have hgMg : Measurable[MgS S] (Y.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hτ0) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hτ) hvW.2)) hYMg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, Y.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRL S hfin hτ0 hθ0m Z with hFdef
    have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F.F l] B' :=
      fun l B' hB' hBZ => mixR_sub (hσ := hτ0) (hP0 := hθ0m) l hB' hBZ
    have hFG : ∀ {s : Ω → L.Lvl}, IsStopLevel S.G s → IsStopLevel F.F s := fun hs =>
      isStopLevel_mixR_of_G (hσ := hτ0) (hP0 := hθ0m) (Z := Z) hs
    have hhF := hFG hh
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have reg := cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind h0 h1.le hZF hvW hℓ (hFG hκ2)
      (ae_of_all _ hκ2h) (hκ2f.mono fun ω h' _ => h')
    obtain ⟨τ1, hτ1, hτ1e⟩ := cell_repR (hσ := hτ0) (hP0 := hθ0m) (Z := Z) hfin
      (K := Zᶜ ∩ {ω | M.θ ω = 0}ᶜ) inter_subset_left
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓ.1.1
    have hgood : ∀ {A : Set Ω}, MeasurableSet[S.G topL] A →
        (∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 1 → ω ∉ A) → M.P A = 0 := by
      intro A hA hn
      by_contra hne
      apply pos_good hp0 (Gtop_le_top' S _ hA) hne
      refine null_of_off_Z S hξ hmap hind
        ((set_Mg S hA).inter (θ_meas_Mg S (measurableSet_singleton 1))) h0.le h1 ?_
      filter_upwards [hn] with ω hω hz hc
      exact hω hz hc.2 hc.1
    have hKof : ∀ ω, ε ≤ ξ ω → M.θ ω = 1 → ω ∈ Zᶜ ∩ {ω | M.θ ω = 0}ᶜ := fun ω hz hθ =>
      ⟨fun h'' => (not_lt.2 hz) h'', fun h'' => by
        simp only [mem_setOf_eq] at h''; rw [hθ] at h''; exact one_ne_zero h''⟩
    have hτ1f : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ := by
      have h0' := hgood (phi_stop_meas_G hφ.2.1 hτ1 (measurableSet_singleton ⊤)) (by
        filter_upwards [reg.2.1] with ω h1' hz hθ
        intro hc; apply h1'; rw [hτ1e ω (hKof ω hz hθ)]; exact hc)
      rw [measure_eq_zero_iff_ae_notMem] at h0'; exact h0'
    have hτ1h : ∀ᵐ ω ∂M.P, h ω ≤ τ1 ω := by
      have h0' := hgood (measurableSet_lt (measurable_stop_G hτ1) (measurable_stop_G hh)) (by
        filter_upwards [hℓ.1.2.1] with ω h1' hz hθ
        intro hc; rw [hτ1e ω (hKof ω hz hθ)] at h1'; exact absurd hc (not_lt.2 h1'))
      rw [measure_eq_zero_iff_ae_notMem] at h0'
      filter_upwards [h0'] with ω hω
      simpa only [mem_setOf_eq, not_lt] using hω
    have hτ1κ := hκmax τ1 hτ1 hτ1h hτ1f
    -- the sandbox agent
    have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
      isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
    set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
    have hℓsF : IsStopLevel F.F ℓs := hL.1.1
    have hsb := sb_mix_ge hℓbar hfin hτ0 hτ0b hθ0m hξ hmap hind h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → h ω < ℓs ω := by
      filter_upwards [hsb] with ω h1 hB hz
      exact lt_of_lt_of_le (hτ0B ω hB) (h1 hz)
    have hde := dom_eps hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    rw [← hℓsdef, ← hℓ'def] at hde
    -- the comparison plan: stop at `τ₀` in the bad state, at `ℓ̄` otherwise
    have hP0s : MeasurableSet[stopSigma F.F τ0] {ω | M.θ ω = 0} := by
      refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
        (fun i => mixR_P0 (S := S) (hσ := hτ0) (hP0 := hθ0m) (Z := Z) i)
      have := mixR_P0 (S := S) (hσ := hτ0) (hP0 := hθ0m) (Z := Z) topL
      rwa [show {ω | M.θ ω = 0} ∩ {ω | τ0 ω ≤ topL} = {ω | M.θ ω = 0} from
        inter_eq_left.2 fun ω _ => le_topLvV _] at this
    set m0 : Ω → L.Lvl := fun ω => if ω ∈ {ω | M.θ ω = 0} then τ0 ω else ℓbar ω with hm0def
    have hm0 : IsStopLevel F.F m0 :=
      isStopLevel_ite_W (hFG hτ0) (hFG hτ0) (hFG hτ) hP0s (fun ω _ => le_rfl)
        (fun ω _ => hτ0b ω)
    have hm0B : ∀ ω ∈ B, h ω ≤ m0 ω := fun ω hB => by
      simp only [hm0def]; split_ifs
      · exact le_of_lt (hτ0B ω hB)
      · exact le_of_lt hB
    have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
      (mixR_sub (hσ := hτ0) (hP0 := hθ0m) l hZm subset_rfl).compl
    set W : Set Ω := (B ∩ Zᶜ) ∩ {ω | h ω < ℓs ω} with hWdef
    have hWh : MeasurableSet[stopSigma F.F h] W :=
      ((stopSigma_le_of_le F.finer h _ hBh).inter (mem_stopSigma_of_all hhF hZc)).inter
        (lt_mem_stopSigma hfin hhF hℓsF)
    have hWs : MeasurableSet[stopSigma F.F ℓs] W := by
      have := measurableSet_stopSigma_inter_le' hhF hℓsF hWh
      rwa [show W ∩ {ω | h ω ≤ ℓs ω} = W from
        inter_eq_left.2 fun ω hω => show h ω ≤ ℓs ω from le_of_lt hω.2] at this
    set m : Ω → L.Lvl := fun ω => if ω ∈ W then m0 ω else ℓs ω with hmdef
    have hm : IsStopLevel F.F m :=
      isStopLevel_ite_mixed hhF hm0 hℓsF hWh hWs fun ω hω => hm0B ω hω.1.1
    have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
      filter_upwards [hble] with ω h1
      simp only [hmdef, hm0def]; split_ifs
      · exact hτ0b ω
      · exact le_rfl
      · exact h1
    have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
        agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
      rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
    have hJm : J M M.v m ≤ J M M.v ℓs := by
      have := hL.1.2 m hm
      rw [hobj m hm hmb, hobj ℓs hℓsF hble] at this
      exact EReal.coe_le_coe_iff.1 this
    have hIm0 := integrable_rv M hvW (measurable_stop hm0)
    have hIs := integrable_rv M hvW (measurable_stop hℓsF)
    have hI' := integrable_rv M hvW (measurable_stop hℓ.1.1)
    have hBZm : MeasurableSet (B ∩ Zᶜ) := hBm.inter hZm.compl
    have hsbI : ∫ ω, (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓs ω) ω ∂M.P ≤ 0 := by
      have e : J M M.v m - J M M.v ℓs =
          ∫ ω, (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓs ω) ω ∂M.P := by
        unfold J
        rw [← integral_sub (integrable_rv M hvW (measurable_stop hm)) hIs]
        refine integral_congr_ae ?_
        filter_upwards [hAZ] with ω hω
        by_cases hb : ω ∈ B ∩ Zᶜ
        · have hW : ω ∈ W := ⟨hb, hω hb.1 (not_lt.1 hb.2)⟩
          rw [indicator_of_mem hb]
          simp only [rv, hmdef, if_pos hW]
        · have hW : ω ∉ W := fun h' => hb h'.1
          rw [indicator_of_notMem hb]
          simp only [rv, hmdef, if_neg hW, sub_self]
      linarith
    have hlow : Zᶜ.indicator (Y.indicator g) ≤ᵐ[M.P]
        (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓ' ω) := by
      filter_upwards [reg.2.2, hτ1κ, hκB] with ω e3 e4 e5
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        rw [indicator_of_mem hz]
        by_cases hb : ω ∈ B
        · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
          have hlo := e3 hz'
          simp only [hκ2def, if_pos hb] at hlo
          rcases M.θ_binary ω with hθ | hθ
          · have hm0ω : m0 ω = τ0 ω := by simp only [hm0def, mem_setOf_eq, hθ, if_true]
            simp only [rv_zero M.v hθ, hm0ω]
            have h2 : M.v.bad (ℓ' ω) ≤ M.v.bad (ℓbar ω) := bad_le M.hv hlo
            by_cases hy : ω ∈ Y
            · rw [indicator_of_mem hy]; simp only [hgdef]; linarith
            · rw [indicator_of_notMem hy]; linarith [hg0 ω]
          · have hy : ω ∉ Y := fun h' => by
              have := h'.2; simp only [mem_setOf_eq] at this; rw [hθ] at this
              exact one_ne_zero this
            have hm0ω : m0 ω = ℓbar ω := by
              simp only [hm0def, mem_setOf_eq, hθ, one_ne_zero, if_false]
            have hK : ω ∈ Zᶜ ∩ {ω | M.θ ω = 0}ᶜ := hKof ω hz' hθ
            have hup : ℓ' ω ≤ ℓbar ω := by rw [hτ1e ω hK, ← e5 hb]; exact e4
            have : ℓ' ω = ℓbar ω := le_antisymm hup hlo
            rw [indicator_of_notMem hy]
            simp only [rv, hm0ω, this, sub_self, le_refl]
        · rw [indicator_of_notMem (show ω ∉ Y from fun h' => hb h'.1.1),
            indicator_of_notMem (show ω ∉ B ∩ Zᶜ from fun h' => hb h'.1)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable ((B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓ' ω)) M.P :=
      (hIm0.sub hI').indicator hBZm
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    have hsum : ∫ ω, (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓ' ω) ω ∂M.P =
        ∫ ω, (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓs ω) ω ∂M.P +
        ∫ ω, (B ∩ Zᶜ).indicator (fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω) ω ∂M.P := by
      have e : (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓ' ω) = fun ω =>
          (B ∩ Zᶜ).indicator (fun ω => rv M M.v m0 ω - rv M M.v ℓs ω) ω +
          (B ∩ Zᶜ).indicator (fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω) ω := by
        funext ω
        by_cases hb : ω ∈ B ∩ Zᶜ
        · simp only [indicator_of_mem hb]; ring
        · simp only [indicator_of_notMem hb, add_zero]
      rw [e]
      exact integral_add ((hIm0.sub hIs).indicator hBZm) ((hIs.sub hI').indicator hBZm)
    linarith
  have hX : ∫ ω, Y.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hY0 : M.P Y = 0 := by
    refine null_of_pos_setIntegral_nonpos hYm hgI.integrableOn
      (ae_of_all _ fun ω hy => sub_pos.2 (bad_lt M.hv hy.1.2)) ?_
    rw [← integral_indicator hYm]; exact hX
  have hN0 : M.P N = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 (Gtop_le_top' S _ hNG) hne hY0
  rw [measure_eq_zero_iff_ae_notMem] at hN0
  filter_upwards [hN0] with ω hω hB l hl
  have hρl : ρ1 ω ≤ l := (firstHit_le_iff hfin Hl ω l).2 (Or.inl ⟨l, le_rfl, hl⟩)
  have heq : τ0 ω = ℓbar ω := by
    by_contra hne
    exact hω ⟨hB, lt_of_le_of_ne (hτ0b ω) hne⟩
  calc ℓbar ω = τ0 ω := heq.symm
    _ ≤ ρ1 ω := min_le_left _ _
    _ ≤ l := hρl

/-- **The structure lemma (K1).** -/
theorem cont_reach_structure {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → (∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
      (∀ l : L.Lvl, h ω < l → ℓbar ω ≤ l) := by
  obtain ⟨t, ht, htb⟩ := hreach
  filter_upwards [cont_C2 hℓbar huniq hfin hp0 hp1 hφ hwp hh ht htb hQ hW,
    cont_C3 hℓbar huniq hfin hp0 hp1 hφ hwp hh ht htb hQ hW] with ω h1 h2 hB
  exact ⟨h1 hB, h2 hB⟩

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Continuation case, all-prohibited branch (no assumption on subsidies).** If with positive
probability every level `≥ h` is prohibited by `φ`, then `φ` does not conditionally dominate the
sandbox on the continuation event. -/
theorem cont_Qpos_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by
  classical
  have hall : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩ :=
    fun F u hu => cont_top_of_Q_pos hφ hwp hh hQ F hu
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine cont_noDom_of_eq hℓbar hfin hh hwp fun hW F u hu => ?_
  have htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0 := by
    have h1 := cond_noInfo_cont hℓbar huniq hfin hh hwp hW hvprefs
    have h2 := hall ⟨S.G, S.G_rc, fun _ => le_rfl⟩ M.v hvprefs
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1, h2] with ω a b
    rintro ⟨hlt, htp⟩
    have e := a hlt
    rw [b] at e
    have : ((ℓbar ω : L.Lvl) : ℝ) = L.top := by rw [← e]
    exact (ne_of_lt htp) this
  by_cases hN : M.P {ω | h ω < ℓbar ω ∧
      firstHit hfin (fun l => {ω' | h ω' < l}) ω < ⟨L.top, top_mem L⟩} = 0
  · have hNae := measure_eq_zero_iff_ae_notMem.1 hN
    filter_upwards [hall F u hu, sb_le hℓbar.1.1 F hu, hNae] with ω h1 h2 h4 hlt
    have hR : h ω < ℓbar ω := lt_of_lt_of_le hlt h2
    have hρ1 : firstHit hfin (fun l => {ω' | h ω' < l}) ω ≤ lstar S F u (sandbox ℓbar) ω :=
      (firstHit_le_iff hfin _ ω _).2 (Or.inl ⟨_, le_rfl, hlt⟩)
    have hρtop : ¬ (firstHit hfin (fun l => {ω' | h ω' < l}) ω < ⟨L.top, top_mem L⟩) :=
      fun hc => h4 ⟨hR, hc⟩
    have hls : lstar S F u (sandbox ℓbar) ω = ⟨L.top, top_mem L⟩ :=
      le_antisymm (le_top' _) ((not_lt.1 hρtop).trans hρ1)
    rw [h1, hls]
  · exact (cont_top_reveal hℓbar huniq hfin hp0 hp1 hh hwp hall htop hW hN).elim

/-- **No total prohibition after `h` (stopping case, no assumption on subsidies).** Under
conditional weak dominance of the sandbox on the stopping event at `h`, if `{h < ℓ̄}` is not
null then a.s. some level `≥ h` is not prohibited by `φ`. -/
theorem stop_Q_null {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    (hR : M.P {ω | h ω < ℓbar ω} ≠ 0) :
    M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0 := by
  haveI := M.isProb
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hτ := hℓbar.1.1
  have hGm : S.G topL ≤ m0 := S.G.le topL
  obtain ⟨γ0, hγ0, hγ01, hγs⟩ := exists_gamma hfin M.hv
  set γk : ℕ → ℝ := fun k => γ0 / ((k : ℝ) + 1) with hγkdef
  have hγk0 : ∀ k, 0 < γk k := fun k => by positivity
  have hγk1 : ∀ k, γk k ≤ γ0 := fun k => by
    rw [hγkdef]; exact div_le_self hγ0.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hμm : Measurable[S.G topL] (postL S) := stronglyMeasurable_condExp.measurable
  set A : ℕ → Set Ω := fun k => {ω | h ω < ℓbar ω} ∩ {ω | postL S ω ≤ 1 - γk k}
  have hAG : ∀ k, MeasurableSet[S.G topL] (A k) := fun k =>
    (measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)).inter
      (measurableSet_le hμm measurable_const)
  have hex : ∃ k, M.P (A k) ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hR
    have hU : M.P (⋃ k, A k) = 0 := measure_iUnion_null hall
    have hq := postL_lt_one (S := S) hp0 hp1
    rw [ae_iff] at hq
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hq hU)
    by_cases hlt : postL S ω < 1
    · right
      obtain ⟨k, hk⟩ := exists_nat_ge (γ0 / (1 - postL S ω))
      have h1q : 0 < 1 - postL S ω := by linarith
      refine mem_iUnion.2 ⟨k, hω, ?_⟩
      show postL S ω ≤ 1 - γk k
      rw [div_le_iff₀ h1q] at hk
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have : γk k ≤ 1 - postL S ω := by rw [hγkdef, div_le_iff₀ hk0]; nlinarith
      linarith
    · left; exact hlt
  obtain ⟨k, hk⟩ := hex
  obtain ⟨δ, hδ0, hδ1, hδv, hU1⟩ := stop_prefs_v hfin (lt_of_le_of_lt (hγk1 k) hγ01)
    (hγs _ (hγk0 k) (hγk1 k))
  have hv : M.v.comp (fun y => 1 * y) ∈ AgentPrefs M.v := scaled_mem one_pos
  obtain ⟨ξ, hξm, hmap, hind⟩ := S.rich
  have hS3 := cond_stop_S3 hℓbar huniq hfin hφ hwp hh hW hξm hmap hind (hγk0 k)
    (lt_of_le_of_lt (hγk1 k) hγ01) hδ0 hδ1 hδv hv (l1 := topL)
    (fun a b hab q hq => by simpa only [StatePayoff.comp, Function.comp, one_mul] using hU1 a b hab q hq)
    (fun a b hab _ q hq => by simpa only [StatePayoff.comp, Function.comp, one_mul] using hδv a b hab q hq)
    (hAG k) (fun ω hω => ⟨hω.1, le_top' _, hω.2⟩)
  have hXpos : M.P (stopC S ξ (γk k) δ ∩ A k) ≠ 0 := by
    have h0 := pos_bad (S := S) hp0 hp1 (Gtop_le_top' S _ (hAG k)) hk
    refine fun hX => h0 (measure_mono_null (fun ω hω => ?_) hX)
    have h2 : M.θ ω = 0 := hω.2
    exact ⟨⟨hω.1.2, Or.inl h2⟩, hω.1⟩
  have hΨ := hS3.2 hXpos
  set F' : Learning S := fullRevL S hfin hh (stopC_meas S hξm (γk k) δ)
  set ℓa := contLStar S F' (M.v.comp (fun y => 1 * y)) φ h
  have hρa := isContLStar_contLStar (hwp F' _ hv h hh)
  -- the event where every level after `h` is forbidden is null
  set Q : Set Ω := {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤}
  have hQ : M.P Q = 0 := by
    have hB : MeasurableSet {ω | φ (ℓa ω) ω = ⊤} :=
      phi_stop_measurable hφ.2.1 F' hρa.1.1 (measurableSet_singleton ⊤)
    by_contra hQ
    apply hΨ
    refine eExp_eq_bot_of_ae M.P hB ?_ (ae_of_all _ fun ω hω => ?_)
    · intro h0; apply hQ
      refine measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hρa.1.2.1) h0)
      by_cases hle : h ω ≤ ℓa ω
      · right; exact hω _ hle
      · left; exact hle
    · simp only [mem_setOf_eq] at hω; rw [hω]; rfl
  -- the first non-forbidden level
  set Rh : L.Lvl → Set Ω := fun l => {ω | h ω ≤ l ∧ φ l ω ≠ ⊤}
  have hRh : ∀ l, MeasurableSet[S.G l] (Rh l) := fun l =>
    (measurableSet_stop_le hh l).inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  exact hQ

/-- **Stopping case from identification.** If, under conditional weak dominance, every agent's
continuation response equals `h` a.s. on the stopping event, there is no strict improvement. -/
theorem stop_noDom_of_eq {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal} (hwp : ContWellPosed S φ)
    {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    (heqA : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∀ᵐ ω ∂M.P, lstar S F u (sandbox ℓbar) ω = h ω →
        contLStar S F u φ h ω = h ω) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  classical
  rintro ⟨hW, F, u, hu, A, hA, hlt⟩
  have hvW := contW_of_principal L M.hv
  have hτ := hℓbar.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hLb : IsLStar S F u (sandbox ℓbar) (lstar S F u (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F u hu)
  set ℓs := lstar S F u (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hLb.1.1
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  set ℓ' := contLStar S F u φ h with hℓ'def
  have hℓ'F : IsStopLevel F.F ℓ' := hρ.1.1
  have heq := heqA hW F u hu
  set B : Set Ω := A ∩ {ω | h ω = ℓs ω} with hBdef
  have eB : A ∩ stopEvent S (sandbox ℓbar) h F u = B := by
    ext ω; simp only [stopEvent, mem_inter_iff, mem_setOf_eq, hBdef]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [eB] at hlt
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hBh : MeasurableSet[stopSigma F.F h] B := hAF.inter (eq_mem_stopSigma hfin hhF hℓsF)
  have hBs : MeasurableSet[stopSigma F.F ℓs] B := stopSigma_of_eq_on hhF hBh fun ω hω => hω.2.symm
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  have L1 : ∫ ω in B, princRV M F.F ℓs ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    unfold princRV; exact setIntegral_ind_belief M hℓsF hvW hBs
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] (B ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hBh
  have hB2ae : (B ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P] B := by
    filter_upwards [hρ.1.2.1] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have L2 : ∫ ω in B, princRV M F.F ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  have L3 : ∫ ω in B, rv M M.v ℓ' ω ∂M.P = ∫ ω in B, rv M M.v ℓs ω ∂M.P := by
    refine setIntegral_congr_ae hBm ?_
    filter_upwards [heq] with ω h1 hω
    have e1 : ℓ' ω = h ω := h1 hω.2.symm
    simp only [rv]; rw [e1, hω.2]
  rw [L1, L2, L3] at hlt
  exact lt_irrefl _ hlt

/-- **Stopping case, all-prohibited branch (no assumption on subsidies).** -/
theorem stop_Qpos_noDom {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  classical
  have hall : ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
      ∀ᵐ ω ∂M.P, contLStar S F u φ h ω = ⟨L.top, top_mem L⟩ :=
    fun F u hu => cont_top_of_Q_pos hφ hwp hh hQ F hu
  have hvprefs : M.v ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine stop_noDom_of_eq hℓbar hfin hwp hh fun hW F u hu => ?_
  have hR : M.P {ω | h ω < ℓbar ω} = 0 := by
    by_contra hR; exact hQ (stop_Q_null hℓbar huniq hfin hp0 hp1 hφ hwp hh hW hR)
  have h1 := cond_noInfo_stop hℓbar huniq hfin hh hwp hW hvprefs
  have h2 := hall ⟨S.G, S.G_rc, fun _ => le_rfl⟩ M.v hvprefs
  rw [measure_eq_zero_iff_ae_notMem] at hR
  filter_upwards [h1, h2, hall F u hu, sb_le hℓbar.1.1 F hu, hR] with ω a b c d e hs
  have hle : h ω ≤ ℓbar ω := hs ▸ d
  have heq : h ω = ℓbar ω := le_antisymm hle (not_lt.1 fun hc => e hc)
  have e1 := a heq
  rw [b] at e1
  rw [c, e1, heq]

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-! ### The stopping case with a reachable infinite subsidy -/

lemma eqSet_G {S : Setting M L} {a b : Ω → L.Lvl} (ha : IsStopLevel S.G a)
    (hb : IsStopLevel S.G b) : MeasurableSet[S.G ⟨L.top, top_mem L⟩] {ω | a ω = b ω} := by
  have e : {ω | a ω = b ω} = {ω | a ω ≤ b ω} ∩ {ω | b ω ≤ a ω} := by
    ext ω; simp only [mem_setOf_eq, mem_inter_iff, le_antisymm_iff]
  rw [e]
  exact (measurableSet_le (measurable_stop_G ha) (measurable_stop_G hb)).inter
    (measurableSet_le (measurable_stop_G hb) (measurable_stop_G ha))

/-- Conditional weak dominance on the stopping event, read on true-state payoffs. -/
lemma dom_rv_s {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω) :
    ∫ ω in A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω},
        rv M M.v (lstar S F M.v (sandbox ℓbar)) ω ∂M.P ≤
      ∫ ω in A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω},
        rv M M.v (contLStar S F M.v φ h) ω ∂M.P := by
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAF : MeasurableSet[stopSigma F.F h] A := stopSigma_le_of_le F.finer h _ hA
  have hE : MeasurableSet[stopSigma F.F h] {ω | ℓs ω = h ω} :=
    stopSigma_of_eq_on hℓsF (eq_mem_stopSigma hfin hℓsF hhF) fun ω hω => hω.symm
  have hAE := hAF.inter hE
  have hAEs : MeasurableSet[stopSigma F.F ℓs] (A ∩ {ω | ℓs ω = h ω}) :=
    stopSigma_of_eq_on hhF hAE fun ω hω => hω.2
  have hB2 : MeasurableSet[stopSigma F.F ℓ'] ((A ∩ {ω | ℓs ω = h ω}) ∩ {ω | h ω ≤ ℓ' ω}) :=
    measurableSet_stopSigma_inter_le' hhF hℓ'F hAE
  have hB2ae : ((A ∩ {ω | ℓs ω = h ω}) ∩ {ω | h ω ≤ ℓ' ω} : Set Ω) =ᵐ[M.P]
      (A ∩ {ω | ℓs ω = h ω} : Set Ω) := by
    filter_upwards [hℓ'h] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩
  have hd := hW F M.v (v_prefs M) A hA
  simp only [stopEvent] at hd
  rw [← hℓsdef, ← hℓ'def] at hd
  have L1 : ∫ ω in A ∩ {ω | ℓs ω = h ω}, princRV M F.F ℓs ω ∂M.P =
      ∫ ω in A ∩ {ω | ℓs ω = h ω}, rv M M.v ℓs ω ∂M.P := by
    unfold princRV
    exact setIntegral_ind_belief M hℓsF hvW hAEs
  have L2 : ∫ ω in A ∩ {ω | ℓs ω = h ω}, princRV M F.F ℓ' ω ∂M.P =
      ∫ ω in A ∩ {ω | ℓs ω = h ω}, rv M M.v ℓ' ω ∂M.P := by
    unfold princRV
    rw [← setIntegral_congr_set hB2ae, setIntegral_ind_belief M hℓ'F hvW hB2,
      setIntegral_congr_set hB2ae]
  rw [L1, L2] at hd
  exact hd

/-- The dominance inequality off `Z` on the stopping event. -/
lemma dom_eps_s {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    (hAZ : ∀ᵐ ω ∂M.P, ω ∈ A → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω) :
    ∫ ω, (A ∩ {ω | ξ ω < ε}ᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
      rv M M.v (contLStar S F M.v φ h) ω) ω ∂M.P ≤ 2 * C * ε := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAm : MeasurableSet A := stopSigma_le _ _ _ hA
  set E : Set Ω := {ω | ℓs ω = h ω} with hEdef
  have hEm : MeasurableSet E := stopSigma_le _ _ _ (eq_mem_stopSigma hfin hℓsF hhF)
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set D : Ω → ℝ := fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω with hDdef
  have hDi : Integrable D M.P :=
    (integrable_rv M hvW (measurable_stop hℓsF)).sub (integrable_rv M hvW (measurable_stop hℓ'F))
  have hd := dom_rv_s hτ hfin hh hW F hA hℓ'F hℓ'h
  rw [← hℓsdef, ← hℓ'def] at hd
  have hd0 : ∫ ω, (A ∩ E).indicator D ω ∂M.P ≤ 0 := by
    rw [integral_indicator (hAm.inter hEm)]
    simp only [hDdef]
    rw [integral_sub ((integrable_rv M hvW (measurable_stop hℓsF)).integrableOn)
      ((integrable_rv M hvW (measurable_stop hℓ'F)).integrableOn)]
    linarith
  have hsplit : (A ∩ E).indicator D = fun ω =>
      ((A ∩ E) ∩ Zᶜ).indicator D ω + ((A ∩ E) ∩ Z).indicator D ω := by
    funext ω
    by_cases hz : ω ∈ Z
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
  have hI1 : Integrable (((A ∩ E) ∩ Zᶜ).indicator D) M.P :=
    hDi.indicator ((hAm.inter hEm).inter hZm.compl)
  have hI2 : Integrable (((A ∩ E) ∩ Z).indicator D) M.P := hDi.indicator ((hAm.inter hEm).inter hZm)
  rw [hsplit, integral_add hI1 hI2] at hd0
  have hZpart : -(2 * C * ε) ≤ ∫ ω, ((A ∩ E) ∩ Z).indicator D ω ∂M.P := by
    have hb : ∀ ω, -(Z.indicator (fun _ => 2 * C) ω) ≤ ((A ∩ E) ∩ Z).indicator D ω := by
      intro ω
      by_cases hz : ω ∈ Z
      · rw [indicator_of_mem hz]
        by_cases ha : ω ∈ (A ∩ E) ∩ Z
        · rw [indicator_of_mem ha]
          have := hC ℓs ω; have := hC ℓ' ω
          simp only [hDdef]
          rw [abs_le] at *; linarith
        · rw [indicator_of_notMem ha]
          have := hC ℓs ω; have := abs_nonneg (rv M M.v ℓs ω); linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]; simp
    have hint := integral_mono ((integrable_const (2 * C)).indicator hZm).neg hI2 hb
    simp only [Pi.neg_apply] at hint
    rw [integral_neg, integral_indicator_const _ hZm, realMeas_xi M hξ hmap h0 h1] at hint
    simp only [smul_eq_mul] at hint
    linarith
  have hae : (A ∩ Zᶜ).indicator D =ᵐ[M.P] ((A ∩ E) ∩ Zᶜ).indicator D := by
    filter_upwards [hAZ] with ω hω
    by_cases ha : ω ∈ A ∩ Zᶜ
    · have hE : ω ∈ E := hω ha.1 (not_lt.1 ha.2)
      rw [indicator_of_mem ha, indicator_of_mem (show ω ∈ (A ∩ E) ∩ Zᶜ from ⟨⟨ha.1, hE⟩, ha.2⟩)]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun h' => ha ⟨h'.1.1, h'.2⟩)]
  rw [integral_congr_ae hae]
  linarith

/-- The dominance inequality off `Z` on the stopping event, general form. -/
lemma dom_eps_s0 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hτ : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) (F : Learning S)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G h] A)
    (hℓ'F : IsStopLevel F.F (contLStar S F M.v φ h))
    (hℓ'h : ∀ᵐ ω ∂M.P, h ω ≤ contLStar S F M.v φ h ω)
    {ξ : Ω → ℝ} (hξ : Measurable ξ) (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {C : ℝ} (hC : ∀ (ℓ : Ω → L.Lvl) ω, |rv M M.v ℓ ω| ≤ C)
    :
    ∫ ω, ((A ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ {ω | ξ ω < ε}ᶜ).indicator
      (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
      rv M M.v (contLStar S F M.v φ h) ω) ω ∂M.P ≤ 2 * C * ε := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  set ℓ' := contLStar S F M.v φ h with hℓ'def
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hhF : IsStopLevel F.F h := isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hh i)
  have hAm : MeasurableSet A := stopSigma_le _ _ _ hA
  set E : Set Ω := {ω | ℓs ω = h ω} with hEdef
  have hEm : MeasurableSet E := stopSigma_le _ _ _ (eq_mem_stopSigma hfin hℓsF hhF)
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set D : Ω → ℝ := fun ω => rv M M.v ℓs ω - rv M M.v ℓ' ω with hDdef
  have hDi : Integrable D M.P :=
    (integrable_rv M hvW (measurable_stop hℓsF)).sub (integrable_rv M hvW (measurable_stop hℓ'F))
  have hd := dom_rv_s hτ hfin hh hW F hA hℓ'F hℓ'h
  rw [← hℓsdef, ← hℓ'def] at hd
  have hd0 : ∫ ω, (A ∩ E).indicator D ω ∂M.P ≤ 0 := by
    rw [integral_indicator (hAm.inter hEm)]
    simp only [hDdef]
    rw [integral_sub ((integrable_rv M hvW (measurable_stop hℓsF)).integrableOn)
      ((integrable_rv M hvW (measurable_stop hℓ'F)).integrableOn)]
    linarith
  have hsplit : (A ∩ E).indicator D = fun ω =>
      ((A ∩ E) ∩ Zᶜ).indicator D ω + ((A ∩ E) ∩ Z).indicator D ω := by
    funext ω
    by_cases hz : ω ∈ Z
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
    · by_cases ha : ω ∈ A ∩ E
      · simp [indicator, ha, hz]
      · simp [indicator, ha]
  have hI1 : Integrable (((A ∩ E) ∩ Zᶜ).indicator D) M.P :=
    hDi.indicator ((hAm.inter hEm).inter hZm.compl)
  have hI2 : Integrable (((A ∩ E) ∩ Z).indicator D) M.P := hDi.indicator ((hAm.inter hEm).inter hZm)
  rw [hsplit, integral_add hI1 hI2] at hd0
  have hZpart : -(2 * C * ε) ≤ ∫ ω, ((A ∩ E) ∩ Z).indicator D ω ∂M.P := by
    have hb : ∀ ω, -(Z.indicator (fun _ => 2 * C) ω) ≤ ((A ∩ E) ∩ Z).indicator D ω := by
      intro ω
      by_cases hz : ω ∈ Z
      · rw [indicator_of_mem hz]
        by_cases ha : ω ∈ (A ∩ E) ∩ Z
        · rw [indicator_of_mem ha]
          have := hC ℓs ω; have := hC ℓ' ω
          simp only [hDdef]
          rw [abs_le] at *; linarith
        · rw [indicator_of_notMem ha]
          have := hC ℓs ω; have := abs_nonneg (rv M M.v ℓs ω); linarith
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]; simp
    have hint := integral_mono ((integrable_const (2 * C)).indicator hZm).neg hI2 hb
    simp only [Pi.neg_apply] at hint
    rw [integral_neg, integral_indicator_const _ hZm, realMeas_xi M hξ hmap h0 h1] at hint
    simp only [smul_eq_mul] at hint
    linarith
  linarith

/-- **Step S1.** -/
theorem stop_C1 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) :
    ∃ κ : Ω → L.Lvl, IsStopLevel S.G κ ∧ (∀ ω, h ω ≤ κ ω) ∧ (∀ᵐ ω ∂M.P, φ (κ ω) ω ≠ ⊤) ∧
      (∀ ρ : Ω → L.Lvl, IsStopLevel S.G ρ → (∀ᵐ ω ∂M.P, h ω ≤ ρ ω) →
        (∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤) → ∀ᵐ ω ∂M.P, ρ ω ≤ κ ω) ∧
      (∀ᵐ ω ∂M.P, h ω = ℓbar ω → κ ω = ℓbar ω) := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨κ, hκ, hκh, hκf, hκmax, -⟩ := cont_kappa hℓbar hfin hφ hwp hh ht htb hQ hξ hmap hind
    (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set B : Set Ω := {ω | h ω = ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := eq_mem_stopSigma hfin hh hτ
  have hBl : MeasurableSet[stopSigma S.G ℓbar] B :=
    stopSigma_of_eq_on hh hBh fun ω hω => hω.symm
  have hBMg : MeasurableSet[MgS S] B :=
    set_Mg S (eqSet_G hh hτ)
  have hBm : MeasurableSet B := stopSigma_le _ _ _ hBh
  set f : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v κ ω with hfdef
  have hfMg : Measurable[MgS S] (B.indicator f) :=
    Measurable.indicator (m := MgS S) ((measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hκ))) hBMg
  have hfi : Integrable (B.indicator f) M.P :=
    ((integrable_rv M hvW (measurable_stop hτ)).sub
      (integrable_rv M hvW (measurable_stop hκ))).indicator hBm
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, B.indicator f ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    obtain ⟨κe, hκe, hκeh, hκef, hκemax, hℓ'e⟩ :=
      cont_kappa hℓbar hfin hφ hwp hh ht htb hQ hξ hmap hind h0 h1
    have hκeq : ∀ᵐ ω ∂M.P, κe ω = κ ω := by
      filter_upwards [hκmax κe hκe (ae_of_all _ hκeh) hκef,
        hκemax κ hκ (ae_of_all _ hκh) hκf] with ω a b
      exact le_antisymm a b
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    set F : Learning S := mixRL S hfin hτ MeasurableSet.empty Z with hFdef
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    have hsb := sb_mix_ge hℓbar hfin hτ (fun _ => le_rfl) MeasurableSet.empty hξ hmap hind
      h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω := by
      filter_upwards [hsb, hble] with ω h1 h2 hB hz
      have hB' : h ω = ℓbar ω := hB
      rw [hB']; exact le_antisymm h2 (h1 hz)
    have hde := dom_eps_s hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    have hae : (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
        rv M M.v (contLStar S F M.v φ h) ω) =ᵐ[M.P] Zᶜ.indicator (B.indicator f) := by
      filter_upwards [hsb, hble, hℓ'e, hκeq] with ω e1 e2 e3 e4
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        rw [indicator_of_mem hz]
        by_cases hb : ω ∈ B
        · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩), indicator_of_mem hb]
          have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
          have hc : contLStar S F M.v φ h ω = κ ω := (e3 hz').trans e4
          simp only [hfdef, rv, hs, hc]
        · rw [indicator_of_notMem (fun h' => hb h'.1), indicator_of_notMem hb]
      · rw [indicator_of_notMem (fun h' => hz h'.2), indicator_of_notMem hz]
    rw [integral_congr_ae hae, integral_compl_xi S hξ hmap hind hfMg hfi h0.le h1.le] at hde
    linarith
  have hX : ∫ ω, B.indicator f ω ∂M.P ≤ 0 := nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by
    have := hineq ε h0 h1; linarith
  set κ' : Ω → L.Lvl := fun ω => if ω ∈ B then κ ω else ℓbar ω with hκ'def
  have hκ' : IsStopLevel S.G κ' := isStopLevel_ite_mixed hh hκ hτ hBh hBl fun ω _ => hκh ω
  have hJ : J M M.v κ' - J M M.v ℓbar = -∫ ω, B.indicator f ω ∂M.P := by
    unfold J
    rw [← integral_sub (integrable_rv M hvW (measurable_stop hκ'))
      (integrable_rv M hvW (measurable_stop hτ)), ← integral_neg]
    congr 1; funext ω
    by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb, hfdef, rv, hκ'def, if_pos hb]; ring
    · simp only [indicator_of_notMem hb, rv, hκ'def, if_neg hb, sub_self, neg_zero]
  have hopt : IsPrincipalOpt S κ' := ⟨hκ', fun ℓ'' h'' => (hℓbar.1.2 ℓ'' h'').trans (by
    rw [payVal_eq M hτ hvW, payVal_eq M hκ' hvW]; linarith)⟩
  have heq := huniq κ' ℓbar hopt hℓbar.1
  refine ⟨κ, hκ, hκh, hκf, hκmax, ?_⟩
  filter_upwards [heq] with ω h1 hB
  simp only [hκ'def, if_pos (show ω ∈ B from hB)] at h1
  exact h1

/-- **Step S2.** -/
theorem stop_C2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω = ℓbar ω → ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨κ, hκ, hκh, hκf, hκmax, hκB⟩ := stop_C1 hℓbar huniq hfin hφ hwp hh ht htb hQ hW
  obtain ⟨C, hC⟩ := rv_bound M hvW
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set B : Set Ω := {ω | h ω = ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := eq_mem_stopSigma hfin hh hτ
  have hBG : MeasurableSet[S.G topL] B :=
    eqSet_G hh hτ
  set κ2 : Ω → L.Lvl := fun ω => if ω ∈ B then ℓbar ω else κ ω with hκ2def
  have hκ2 : IsStopLevel S.G κ2 :=
    isStopLevel_ite_ge hh hτ hκ hBh (fun ω hω => le_of_eq hω) (fun ω _ => hκh ω)
  have hκ2h : ∀ ω, h ω ≤ κ2 ω := fun ω => by
    simp only [hκ2def]; split_ifs with hb
    · exact le_of_eq hb
    · exact hκh ω
  have hκ2f : ∀ᵐ ω ∂M.P, φ (κ2 ω) ω ≠ ⊤ := by
    filter_upwards [hκf, hκB] with ω h1 h2
    simp only [hκ2def]; split_ifs with hb
    · rw [← h2 hb]; exact h1
    · exact h1
  set lam := lastNP hfin φ with hlamdef
  have hlamG : Measurable[S.G topL] lam :=
    measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.mono (le_topLvV l)) le_rfl
  set D : Set Ω := B ∩ {ω | ℓbar ω < lam ω} with hDdef
  have hDG : MeasurableSet[S.G topL] D := hBG.inter (measurableSet_lt (measurable_stop_G hτ) hlamG)
  set P0 : Set Ω := D ∩ {ω | M.θ ω = 0} with hP0def
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hP0m : MeasurableSet P0 := ((S.G.le _) _ hDG).inter hθ0m
  have hP0Mg : MeasurableSet[MgS S] P0 :=
    (set_Mg S hDG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  set Rν : L.Lvl → Set Ω := fun l => {ω | ℓbar ω < l ∧ φ l ω ≠ ⊤} with hRνdef
  have hRν : ∀ l, MeasurableSet[S.G l] (Rν l) := fun l => by
    have e : Rν l = {ω | l ≤ ℓbar ω}ᶜ ∩ {ω | φ l ω ≠ ⊤} := by
      ext ω; simp [hRνdef, not_le]
    rw [e]
    exact (measurableSet_le_stop hfin hτ l).compl.inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ν : Ω → L.Lvl := firstHit hfin Rν with hνdef
  have hνG : IsStopLevel S.G ν := firstHit_stop hfin hRν
  have hνge : ∀ ω, ℓbar ω ≤ ν ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rν k
    · exact le_of_lt (firstHit_mem hfin Rν hex).1
    · push_neg at hex
      rw [show ν ω = topL from firstHit_none hfin Rν hex]; exact le_topLvV _
  have hex : ∀ᵐ ω ∂M.P, ∃ k, φ k ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    by_contra hno; push_neg at hno
    exact hω fun l _ => hno l
  have hνD : ∀ᵐ ω ∂M.P, ω ∈ D → ℓbar ω < ν ω ∧ φ (ν ω) ω ≠ ⊤ := by
    filter_upwards [hex] with ω hω hD
    have : ω ∈ Rν (lam ω) := ⟨hD.2, lastNP_ne_top hfin φ hω⟩
    exact firstHit_mem hfin Rν ⟨_, this⟩
  -- the bad part of `D` is null
  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (ℓbar ω) - M.v.bad (ν ω) with hgdef
  have hgI : Integrable g M.P := (hbadI (measurable_stop hτ)).sub (hbadI (measurable_stop hνG))
  have hgi : Integrable (P0.indicator g) M.P := hgI.indicator hP0m
  have hgMg : Measurable[MgS S] (P0.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hτ) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hνG) hvW.2)) hP0Mg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, P0.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRL S hfin hτ hP0m Z with hFdef
    have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F.F l] B' :=
      fun l B' hB' hBZ => mixR_sub (hσ := hτ) (hP0 := hP0m) l hB' hBZ
    have hFG : ∀ {s : Ω → L.Lvl}, IsStopLevel S.G s → IsStopLevel F.F s := fun hs =>
      isStopLevel_mixR_of_G (hσ := hτ) (hP0 := hP0m) (Z := Z) hs
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have hP0s : MeasurableSet[stopSigma F.F ℓbar] P0 := by
      refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
        (fun i => mixR_P0 (S := S) (hσ := hτ) (hP0 := hP0m) (Z := Z) i)
      have := mixR_P0 (S := S) (hσ := hτ) (hP0 := hP0m) (Z := Z) topL
      rwa [show P0 ∩ {ω | ℓbar ω ≤ topL} = P0 from
        inter_eq_left.2 fun ω _ => le_topLvV _] at this
    set ρ : Ω → L.Lvl := fun ω => if ω ∈ P0 then ν ω else κ2 ω with hρdef
    have hρ : IsStopLevel F.F ρ :=
      isStopLevel_ite_W (hFG hτ) (hFG hνG) (hFG hκ2) hP0s (fun ω _ => hνge ω)
        (fun ω hω => by simp only [hκ2def, if_pos hω.1.1, le_refl])
    have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
      simp only [hρdef]; split_ifs with hp
      · exact (le_of_eq hp.1.1).trans (hνge ω)
      · exact hκ2h ω
    have hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
      filter_upwards [hνD, hκ2f] with ω h1 h2
      simp only [hρdef]; split_ifs with hp
      · exact (h1 hp.1).2
      · exact h2
    have reg := cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind h0 h1.le hZF hvW hℓ hρ
      (ae_of_all _ hρh) (hρf.mono fun ω h' _ => h')
    obtain ⟨τ1, hτ1, hτ1e⟩ := cell_repR (hσ := hτ) (hP0 := hP0m) (Z := Z) hfin
      (K := Zᶜ ∩ P0ᶜ) inter_subset_left
      (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓ.1.1
    have hgood : ∀ {A : Set Ω}, MeasurableSet[S.G topL] A →
        (∀ᵐ ω ∂M.P, ε ≤ ξ ω → M.θ ω = 1 → ω ∉ A) → M.P A = 0 := by
      intro A hA hn
      by_contra hne
      apply pos_good hp0 (Gtop_le_top' S _ hA) hne
      refine null_of_off_Z S hξ hmap hind
        ((set_Mg S hA).inter (θ_meas_Mg S (measurableSet_singleton 1))) h0.le h1 ?_
      filter_upwards [hn] with ω hω hz hc
      exact hω hz hc.2 hc.1
    have hKof : ∀ ω, ε ≤ ξ ω → M.θ ω = 1 → ω ∈ Zᶜ ∩ P0ᶜ := fun ω hz hθ =>
      ⟨fun h'' => (not_lt.2 hz) h'', fun h'' => by
        have := h''.2; simp only [mem_setOf_eq] at this; rw [hθ] at this; exact one_ne_zero this⟩
    have hτ1f : ∀ᵐ ω ∂M.P, φ (τ1 ω) ω ≠ ⊤ := by
      have h0' := hgood (phi_stop_meas_G hφ.2.1 hτ1 (measurableSet_singleton ⊤)) (by
        filter_upwards [reg.2.1] with ω h1' hz hθ
        intro hc; apply h1'; rw [hτ1e ω (hKof ω hz hθ)]; exact hc)
      rw [measure_eq_zero_iff_ae_notMem] at h0'; exact h0'
    have hτ1h : ∀ᵐ ω ∂M.P, h ω ≤ τ1 ω := by
      have h0' := hgood (measurableSet_lt (measurable_stop_G hτ1) (measurable_stop_G hh)) (by
        filter_upwards [hℓ.1.2.1] with ω h1' hz hθ
        intro hc; rw [hτ1e ω (hKof ω hz hθ)] at h1'; exact absurd hc (not_lt.2 h1'))
      rw [measure_eq_zero_iff_ae_notMem] at h0'
      filter_upwards [h0'] with ω hω
      simpa only [mem_setOf_eq, not_lt] using hω
    have hτ1κ := hκmax τ1 hτ1 hτ1h hτ1f
    have hsb := sb_mix_ge hℓbar hfin hτ (fun _ => le_rfl) hP0m hξ hmap hind h0.le h1.le
    have hble := sb_le hτ F (v_prefs M)
    have hAZ : ∀ᵐ ω ∂M.P, ω ∈ B → ε ≤ ξ ω → lstar S F M.v (sandbox ℓbar) ω = h ω := by
      filter_upwards [hsb, hble] with ω h1 h2 hB hz
      have hB' : h ω = ℓbar ω := hB
      rw [hB']; exact le_antisymm h2 (h1 hz)
    have hde := dom_eps_s hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC hAZ
    rw [← hℓ'def] at hde
    have hlow : Zᶜ.indicator (P0.indicator g) ≤ᵐ[M.P]
        (B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω) := by
      filter_upwards [hsb, hble, reg.2.2, hτ1κ, hκB] with ω e1 e2 e3 e4 e5
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        have hs : lstar S F M.v (sandbox ℓbar) ω = ℓbar ω := le_antisymm e2 (e1 hz')
        by_cases hp : ω ∈ P0
        · have hb : ω ∈ B := hp.1.1
          rw [indicator_of_mem hz, indicator_of_mem hp,
            indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
          have hθ : M.θ ω = 0 := hp.2
          have hle := e3 hz'
          simp only [hρdef, if_pos hp] at hle
          simp only [hgdef, rv_zero M.v hθ, hs]
          linarith [bad_le M.hv hle]
        · rw [indicator_of_mem hz, indicator_of_notMem hp]
          by_cases hb : ω ∈ B
          · rw [indicator_of_mem (show ω ∈ B ∩ Zᶜ from ⟨hb, hz⟩)]
            have h1' : ℓ' ω = τ1 ω := hτ1e ω ⟨hz, hp⟩
            have hup : ℓ' ω ≤ ℓbar ω := by rw [h1', ← e5 hb]; exact e4
            have hlo := e3 hz'
            simp only [hρdef, if_neg hp, hκ2def, if_pos hb] at hlo
            have : ℓ' ω = ℓbar ω := le_antisymm hup hlo
            simp only [rv, hs, this, sub_self, le_refl]
          · rw [indicator_of_notMem (fun h' => hb h'.1)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable ((B ∩ Zᶜ).indicator (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω -
          rv M M.v ℓ' ω)) M.P :=
      ((integrable_rv M hvW (measurable_stop (isLStar_lstar
        ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))).1.1)).sub
        (integrable_rv M hvW (measurable_stop hℓ.1.1))).indicator
        ((stopSigma_le _ _ _ hBh).inter hZm.compl)
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    linarith
  have hX : ∫ ω, P0.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hP00 : M.P P0 = 0 := by
    refine null_of_pos_setIntegral_nonpos hP0m hgI.integrableOn ?_ ?_
    · filter_upwards [hνD] with ω h1 hp
      exact sub_pos.2 (bad_lt M.hv (h1 hp.1).1)
    · rw [← integral_indicator hP0m]; exact hX
  have hD0 : M.P D = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 (Gtop_le_top' S _ hDG) hne hP00
  rw [measure_eq_zero_iff_ae_notMem] at hD0
  filter_upwards [hD0] with ω hω hB l hl
  by_contra hne
  exact hω ⟨hB, lt_of_lt_of_le hl (le_lastNP hfin φ hne)⟩


/-! ### The sandbox agent off `Z` when a bad-state event is revealed -/

/-- Off `Z` and off a revealed bad-state event `P₀`, the principal-type sandbox agent reaches `ℓ̄`. -/
theorem sb_mix_good {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) (hP0Mg : MeasurableSet[MgS S] P0)
    (hP0θ : ∀ ω ∈ P0, M.θ ω = 0) {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hmap : M.P.map ξ = volume.restrict (Set.Icc 0 1))
    (hind : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap M.θ inferInstance ⊔ Filtration.top' S.G) M.P)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ᵐ ω ∂M.P, ε ≤ ξ ω → ω ∉ P0 →
      ℓbar ω ≤ lstar S (mixRL S hfin hσ hP0 {ω | ξ ω < ε}) M.v (sandbox ℓbar) ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set Z : Set Ω := {ω | ξ ω < ε} with hZdef
  have hZm : MeasurableSet Z := hξ measurableSet_Iio
  set F : Learning S := mixRL S hfin hσ hP0 Z with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  have hsb := sb_mix_ge hℓbar hfin hσ hσb hP0 hξ hmap hind h0 h1
  rw [← hZdef] at hsb
  obtain ⟨τs, hτs, hτse⟩ := cell_repR (hσ := hσ) (hP0 := hP0) (Z := Z) hfin
    (K := Zᶜ ∩ P0ᶜ) inter_subset_left
    (Or.inr (Disjoint.mono_left inter_subset_right disjoint_compl_left)) hℓsF
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  have hP0σ : MeasurableSet[stopSigma F.F σ] P0 := by
    refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
      (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) i)
    have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) topL
    rwa [show P0 ∩ {ω | σ ω ≤ topL} = P0 from
      inter_eq_left.2 fun ω _ => le_topLvV _] at this
  set W : Set Ω := (Zᶜ ∩ (P0ᶜ ∩ {ω | σ ω ≤ ℓs ω})) ∩ {ω | ℓs ω < ℓbar ω} with hWdef
  have hWs : MeasurableSet[stopSigma F.F ℓs] W :=
    ((mem_stopSigma_of_all hℓsF hZc).inter
      (measurableSet_stopSigma_inter_le' (hFG hσ) hℓsF hP0σ.compl)).inter
      (lt_mem_stopSigma hfin hℓsF (hFG hτ))
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then ℓbar ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m := isStopLevel_piece2 hℓsF (hFG hτ) hWs (fun ω hω => le_of_lt hω.2)
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact le_rfl
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  set g' : Ω → L.Lvl := fun ω => if ω ∈ {ω | τs ω < ℓbar ω} then τs ω else ℓbar ω with hg'def
  have hg' : IsStopLevel S.G g' :=
    isStopLevel_ite_W hτs hτs hτ (lt_mem_stopSigma hfin hτs hτ) (fun ω _ => le_rfl)
      (fun ω hω => le_of_lt hω)
  have hJg' : J M M.v g' ≤ J M M.v ℓbar := by
    have := hℓbar.1.2 g' hg'
    rwa [payVal_eq M hg' hvW, payVal_eq M hτ hvW] at this
  set f : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v g' ω with hfdef
  have e1 : (fun ω => rv M M.v m ω - rv M M.v ℓs ω) =ᵐ[M.P] Zᶜ.indicator (P0ᶜ.indicator f) := by
    filter_upwards [hsb] with ω hs
    by_cases hz : ω ∈ Zᶜ
    · have hz' : ε ≤ ξ ω := not_lt.1 hz
      rw [indicator_of_mem hz]
      by_cases hp : ω ∈ P0
      · have hW : ω ∉ W := fun h => h.1.2.1 hp
        rw [indicator_of_notMem (show ω ∉ P0ᶜ from fun h => h hp)]
        simp only [rv, hmdef, if_neg hW, sub_self]
      · rw [indicator_of_mem (show ω ∈ P0ᶜ from hp)]
        have hτω : ℓs ω = τs ω := hτse ω ⟨hz, hp⟩
        by_cases hlt : ℓs ω < ℓbar ω
        · have hW : ω ∈ W := ⟨⟨hz, hp, hs hz'⟩, hlt⟩
          have hlt' : τs ω < ℓbar ω := hτω ▸ hlt
          have hg'ω : g' ω = ℓs ω := by
            simp only [hg'def, mem_setOf_eq, if_pos hlt', hτω]
          simp only [hfdef, rv, hmdef, if_pos hW, hg'ω]
        · have hW : ω ∉ W := fun h => hlt h.2
          have hlt' : ¬ τs ω < ℓbar ω := hτω ▸ hlt
          have hg'ω : g' ω = ℓbar ω := by
            simp only [hg'def, mem_setOf_eq, if_neg hlt']
          simp only [hfdef, rv, hmdef, if_neg hW, hg'ω, sub_self]
    · rw [indicator_of_notMem hz]
      have hW : ω ∉ W := fun h => hz h.1.1
      simp only [rv, hmdef, if_neg hW, sub_self]
  have hIm := integrable_rv M hvW (measurable_stop hm)
  have hIs := integrable_rv M hvW (measurable_stop hℓsF)
  have hIb := integrable_rv M hvW (measurable_stop hτ)
  have hIg := integrable_rv M hvW (measurable_stop hg')
  have hfi : Integrable f M.P := hIb.sub hIg
  have hfMg : Measurable[MgS S] f :=
    (measurable_rv_MgS S hvW (meas_MgS_of_stop hτ)).sub
      (measurable_rv_MgS S hvW (meas_MgS_of_stop hg'))
  have hc := integral_compl_xi S hξ hmap hind (f := P0ᶜ.indicator f)
    (Measurable.indicator (m := MgS S) hfMg hP0Mg.compl) (hfi.indicator hP0.compl) h0 h1
  rw [← hZdef] at hc
  have hpos : ∫ ω, f ω ∂M.P ≤ ∫ ω, P0ᶜ.indicator f ω ∂M.P := by
    refine integral_mono hfi (hfi.indicator hP0.compl) fun ω => ?_
    by_cases hp : ω ∈ P0
    · rw [indicator_of_notMem (show ω ∉ P0ᶜ from fun h => h hp)]
      have hθ := hP0θ ω hp
      have hg'b : g' ω ≤ ℓbar ω := by
        simp only [hg'def, mem_setOf_eq]; split_ifs with hl
        · exact le_of_lt hl
        · exact le_rfl
      simp only [hfdef, rv_zero M.v hθ]
      linarith [bad_le M.hv hg'b]
    · rw [indicator_of_mem (show ω ∈ P0ᶜ from hp)]
  have hf0 : 0 ≤ ∫ ω, f ω ∂M.P := by
    simp only [hfdef]; rw [integral_sub hIb hIg]; unfold J at hJg'; linarith
  have key : J M M.v m - J M M.v ℓs = (1 - ε) * ∫ ω, P0ᶜ.indicator f ω ∂M.P := by
    unfold J
    rw [← integral_sub hIm hIs, integral_congr_ae e1, hc]
  have hge : J M M.v ℓs ≤ J M M.v m := by
    have := mul_nonneg (sub_nonneg.2 h1) (hf0.trans hpos); linarith
  have hmopt : IsOpt S F M.v (sandbox ℓbar) m := ⟨hm, fun ℓ'' h'' => (hL.1.2 ℓ'' h'').trans (by
    rw [hobj ℓs hℓsF hble, hobj m hm hmb]; exact EReal.coe_le_coe_iff.2 hge)⟩
  filter_upwards [hL.2 m hmopt, hsb] with ω h hs hz hp
  by_contra hlt
  have hz' : ω ∈ Zᶜ := fun h' => (not_lt.2 hz) h'
  have hW : ω ∈ W := ⟨⟨hz', hp, hs hz⟩, lt_of_not_ge hlt⟩
  simp only [hmdef, if_pos hW] at h
  exact hlt h

/-- Off `Z` and on a revealed bad-state event `P₀`, the principal-type sandbox agent stops at the
revelation level `σ`. -/
theorem sb_mix_bad {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) {σ : Ω → L.Lvl} (hσ : IsStopLevel S.G σ) (hσb : ∀ ω, σ ω ≤ ℓbar ω)
    {P0 : Set Ω} (hP0 : MeasurableSet P0) (hP0θ : ∀ ω ∈ P0, M.θ ω = 0) (Z : Set Ω)
    (hZm : MeasurableSet Z) :
    ∀ᵐ ω ∂M.P, ω ∉ Z → ω ∈ P0 →
      lstar S (mixRL S hfin hσ hP0 Z) M.v (sandbox ℓbar) ω ≤ σ ω := by
  classical
  haveI := M.isProb
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set F : Learning S := mixRL S hfin hσ hP0 Z with hFdef
  have hL : IsLStar S F M.v (sandbox ℓbar) (lstar S F M.v (sandbox ℓbar)) :=
    isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))
  set ℓs := lstar S F M.v (sandbox ℓbar) with hℓsdef
  have hℓsF : IsStopLevel F.F ℓs := hL.1.1
  have hFG : ∀ {t : Ω → L.Lvl}, IsStopLevel S.G t → IsStopLevel F.F t := fun ht =>
    isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0) (Z := Z) ht
  have hZc : ∀ l, MeasurableSet[F.F l] Zᶜ := fun l =>
    (mixR_sub (hσ := hσ) (hP0 := hP0) l hZm subset_rfl).compl
  have hP0σ : MeasurableSet[stopSigma F.F σ] P0 := by
    refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
      (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) i)
    have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0) (Z := Z) topL
    rwa [show P0 ∩ {ω | σ ω ≤ topL} = P0 from
      inter_eq_left.2 fun ω _ => le_topLvV _] at this
  set W : Set Ω := (Zᶜ ∩ P0) ∩ {ω | σ ω ≤ ℓs ω} with hWdef
  have hWσ : MeasurableSet[stopSigma F.F σ] W :=
    ((mem_stopSigma_of_all (hFG hσ) hZc).inter hP0σ).inter (le_mem_stopSigma hfin (hFG hσ) hℓsF)
  have hWm : MeasurableSet W := stopSigma_le _ _ _ hWσ
  set m : Ω → L.Lvl := fun ω => if ω ∈ W then σ ω else ℓs ω with hmdef
  have hm : IsStopLevel F.F m :=
    isStopLevel_ite_W (hFG hσ) (hFG hσ) hℓsF hWσ (fun _ _ => le_rfl) (fun ω hω => hω.2)
  have hble : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := sb_le hτ F (v_prefs M)
  have hmb : ∀ᵐ ω ∂M.P, m ω ≤ ℓbar ω := by
    filter_upwards [hble] with ω h
    simp only [hmdef]; split_ifs
    · exact hσb ω
    · exact h
  have hobj : ∀ m', IsStopLevel F.F m' → (∀ᵐ ω ∂M.P, m' ω ≤ ℓbar ω) →
      agentObj S F M.v (sandbox ℓbar) m' = ((J M M.v m' : ℝ) : EReal) := fun m' hm' hb => by
    rw [agentObj_sandbox F hvW (measurable_stop hτ) hm', if_pos hb]
  have hJd := J_diff_C M hvW (measurable_stop hm) (measurable_stop hℓsF) (C := W) (ℓ1' := σ)
    (ℓ2' := ℓs) (ae_of_all _ fun ω hω => by simp only [hmdef, if_neg hω])
    (ae_of_all _ fun ω hω => by simp only [hmdef, if_pos hω]) (ae_of_all _ fun _ _ => rfl)
  have hopt := hL.1.2 m hm
  rw [hobj m hm hmb, hobj ℓs hℓsF hble, EReal.coe_le_coe_iff] at hopt
  set W2 : Set Ω := W ∩ {ω | σ ω < ℓs ω} with hW2def
  have hW2m : MeasurableSet W2 :=
    hWm.inter (measurableSet_lt (measurable_stop hσ) (measurable_stop hℓsF))
  set f : Ω → ℝ := fun ω => rv M M.v σ ω - rv M M.v ℓs ω with hfdef
  have hfi : Integrable f M.P :=
    (integrable_rv M hvW (measurable_stop hσ)).sub (integrable_rv M hvW (measurable_stop hℓsF))
  have hWW2 : W.indicator f = W2.indicator f := by
    funext ω
    by_cases hw : ω ∈ W
    · by_cases hw2 : ω ∈ W2
      · rw [indicator_of_mem hw, indicator_of_mem hw2]
      · rw [indicator_of_mem hw, indicator_of_notMem hw2]
        have heq : σ ω = ℓs ω := le_antisymm hw.2 (not_lt.1 fun h => hw2 ⟨hw, h⟩)
        simp only [hfdef, rv, heq, sub_self]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw h.1)]
  have h00 : M.P W2 = 0 := by
    refine null_of_pos_setIntegral_nonpos hW2m hfi.integrableOn
      (ae_of_all _ fun ω hω => ?_) ?_
    · have hθ := hP0θ ω hω.1.1.2
      simp only [hfdef, rv_zero M.v hθ]
      exact sub_pos.2 (bad_lt M.hv hω.2)
    · rw [← integral_indicator hW2m, ← hWW2]
      have : ∫ ω, W.indicator f ω ∂M.P = J M M.v m - J M M.v ℓs := hJd.symm
      linarith
  rw [measure_eq_zero_iff_ae_notMem] at h00
  filter_upwards [h00] with ω hω hz hp
  by_contra hlt
  have hlt' : σ ω < ℓs ω := lt_of_not_ge hlt
  exact hω ⟨⟨⟨hz, hp⟩, le_of_lt hlt'⟩, hlt'⟩

/-! ### Step S3: every level above `h` is prohibited on `{h < ℓ̄}` -/

theorem stop_C3 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h)
    {t : Ω → L.Lvl} (ht : IsStopLevel S.G t) (htb : M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω < l → φ l ω = ⊤ := by
  classical
  haveI := M.isProb
  haveI : Finite L.Lvl := hfin.to_subtype
  have hτ := hℓbar.1.1
  have hvW := contW_of_principal L M.hv
  obtain ⟨ξ, hξ, hmap, hind⟩ := S.rich
  obtain ⟨C, hC⟩ := rv_bound M hvW
  obtain ⟨κ, hκ, hκh, hκf⟩ := exists_rho hfin hφ.1.1 hh hQ
  set topL : L.Lvl := ⟨L.top, top_mem L⟩ with htopL
  set σ : Ω → L.Lvl := fun ω => min (h ω) (ℓbar ω) with hσdef
  have hσ : IsStopLevel S.G σ := isStopLevel_min hh hτ
  have hσb : ∀ ω, σ ω ≤ ℓbar ω := fun ω => min_le_right _ _
  have hσh : ∀ ω, σ ω ≤ h ω := fun ω => min_le_left _ _
  set B : Set Ω := {ω | h ω < ℓbar ω} with hBdef
  have hBh : MeasurableSet[stopSigma S.G h] B := lt_mem_stopSigma hfin hh hτ
  have hBG : MeasurableSet[S.G topL] B :=
    measurableSet_lt (measurable_stop_G hh) (measurable_stop_G hτ)
  set lam := lastNP hfin φ with hlamdef
  have hlamG : Measurable[S.G topL] lam :=
    measurable_lastNP hfin fun l => (hφ.1.1 l).mono (S.G.mono (le_topLvV l)) le_rfl
  set D : Set Ω := B ∩ {ω | h ω < lam ω} with hDdef
  have hDG : MeasurableSet[S.G topL] D := hBG.inter (measurableSet_lt (measurable_stop_G hh) hlamG)
  set P0 : Set Ω := D ∩ {ω | M.θ ω = 0} with hP0def
  have hθ0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hP0m : MeasurableSet P0 := ((S.G.le _) _ hDG).inter hθ0m
  have hP0Mg : MeasurableSet[MgS S] P0 :=
    (set_Mg S hDG).inter (θ_meas_Mg S (measurableSet_singleton 0))
  have hP0θ : ∀ ω ∈ P0, M.θ ω = 0 := fun ω hω => hω.2
  set Rν : L.Lvl → Set Ω := fun l => {ω | h ω < l ∧ φ l ω ≠ ⊤} with hRνdef
  have hRν : ∀ l, MeasurableSet[S.G l] (Rν l) := fun l => by
    have e : Rν l = {ω | l ≤ h ω}ᶜ ∩ {ω | φ l ω ≠ ⊤} := by
      ext ω; simp [hRνdef, not_le]
    rw [e]
    exact (measurableSet_le_stop hfin hh l).compl.inter (hφ.1.1 l (measurableSet_singleton ⊤).compl)
  set ν : Ω → L.Lvl := firstHit hfin Rν with hνdef
  have hνG : IsStopLevel S.G ν := firstHit_stop hfin hRν
  have hνge : ∀ ω, h ω ≤ ν ω := fun ω => by
    by_cases hex : ∃ k, ω ∈ Rν k
    · exact le_of_lt (firstHit_mem hfin Rν hex).1
    · push_neg at hex
      rw [show ν ω = topL from firstHit_none hfin Rν hex]; exact le_topLvV _
  have hex : ∀ᵐ ω ∂M.P, ∃ k, φ k ω ≠ ⊤ := by
    rw [measure_eq_zero_iff_ae_notMem] at hQ
    filter_upwards [hQ] with ω hω
    by_contra hno; push_neg at hno
    exact hω fun l _ => hno l
  have hνD : ∀ᵐ ω ∂M.P, ω ∈ D → h ω < ν ω ∧ φ (ν ω) ω ≠ ⊤ := by
    filter_upwards [hex] with ω hω hD
    have : ω ∈ Rν (lam ω) := ⟨hD.2, lastNP_ne_top hfin φ hω⟩
    exact firstHit_mem hfin Rν ⟨_, this⟩
  have hbadI : ∀ {s : Ω → L.Lvl}, Measurable s → Integrable (fun ω => M.v.bad (s ω)) M.P := by
    intro s hs
    obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
    exact Integrable.of_bound (measurable_comp_lvl hs hvW.2).aestronglyMeasurable Cb
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  set g : Ω → ℝ := fun ω => M.v.bad (h ω) - M.v.bad (ν ω) with hgdef
  have hgI : Integrable g M.P := (hbadI (measurable_stop hh)).sub (hbadI (measurable_stop hνG))
  have hgi : Integrable (P0.indicator g) M.P := hgI.indicator hP0m
  have hgMg : Measurable[MgS S] (P0.indicator g) :=
    Measurable.indicator (m := MgS S) ((measurable_comp_lvl (meas_MgS_of_stop hh) hvW.2).sub
      (measurable_comp_lvl (meas_MgS_of_stop hνG) hvW.2)) hP0Mg
  have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * ∫ ω, P0.indicator g ω ∂M.P ≤ ε * (2 * C) := by
    intro ε h0 h1
    set Z : Set Ω := {ω | ξ ω < ε} with hZdef
    have hZm : MeasurableSet Z := hξ measurableSet_Iio
    set F : Learning S := mixRL S hfin hσ hP0m Z with hFdef
    have hZF : ∀ l (B' : Set Ω), MeasurableSet B' → B' ⊆ Z → MeasurableSet[F.F l] B' :=
      fun l B' hB' hBZ => mixR_sub (hσ := hσ) (hP0 := hP0m) l hB' hBZ
    have hFG : ∀ {s : Ω → L.Lvl}, IsStopLevel S.G s → IsStopLevel F.F s := fun hs =>
      isStopLevel_mixR_of_G (hσ := hσ) (hP0 := hP0m) (Z := Z) hs
    have hℓ := isContLStar_contLStar (hwp F M.v (v_prefs M) h hh)
    set ℓ' := contLStar S F M.v φ h with hℓ'def
    have hP0s : MeasurableSet[stopSigma F.F σ] P0 := by
      refine measurableSet_stopSigma_of (le_iSup_F F.F topL ?_)
        (fun i => mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0m) (Z := Z) i)
      have := mixR_P0 (S := S) (hσ := hσ) (hP0 := hP0m) (Z := Z) topL
      rwa [show P0 ∩ {ω | σ ω ≤ topL} = P0 from
        inter_eq_left.2 fun ω _ => le_topLvV _] at this
    set ρ : Ω → L.Lvl := fun ω => if ω ∈ P0 then ν ω else κ ω with hρdef
    have hρ : IsStopLevel F.F ρ :=
      isStopLevel_ite_W (hFG hσ) (hFG hνG) (hFG hκ) hP0s (fun ω _ => (hσh ω).trans (hνge ω))
        (fun ω _ => (hσh ω).trans (hκh ω))
    have hρh : ∀ ω, h ω ≤ ρ ω := fun ω => by
      simp only [hρdef]; split_ifs with hp
      · exact hνge ω
      · exact hκh ω
    have hρf : ∀ᵐ ω ∂M.P, φ (ρ ω) ω ≠ ⊤ := by
      filter_upwards [hνD, hκf] with ω h1 h2
      simp only [hρdef]; split_ifs with hp
      · exact (h1 hp.1).2
      · exact h2
    have reg := cont_mix_regime hfin hφ hh ht htb hQ hξ hmap hind h0 h1.le hZF hvW hℓ hρ
      (ae_of_all _ hρh) (hρf.mono fun ω h' _ => h')
    have hsb := sb_mix_ge hℓbar hfin hσ hσb hP0m hξ hmap hind h0.le h1.le
    have hgd := sb_mix_good hℓbar hfin hσ hσb hP0m hP0Mg hP0θ hξ hmap hind h0.le h1.le
    have hbd := sb_mix_bad hℓbar hfin hσ hσb hP0m hP0θ Z hZm
    have hde := dom_eps_s0 hτ hfin hh hW F hBh hℓ.1.1 hℓ.1.2.1 hξ hmap h0.le h1.le hC
    rw [← hℓ'def] at hde
    have hlow : Zᶜ.indicator (P0.indicator g) ≤ᵐ[M.P]
        ((B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ).indicator
          (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω - rv M M.v ℓ' ω) := by
      filter_upwards [hsb, hgd, hbd, reg.2.2] with ω e1 e2 e3 e4
      by_cases hz : ω ∈ Zᶜ
      · have hz' : ε ≤ ξ ω := not_lt.1 hz
        by_cases hp : ω ∈ P0
        · have hb : ω ∈ B := hp.1.1
          have hσω : σ ω = h ω := min_eq_left (le_of_lt hb)
          have hs : lstar S F M.v (sandbox ℓbar) ω = h ω :=
            le_antisymm ((e3 hz hp).trans (le_of_eq hσω)) (hσω ▸ e1 hz')
          rw [indicator_of_mem hz, indicator_of_mem hp,
            indicator_of_mem (show ω ∈ (B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ
              from ⟨⟨hb, hs⟩, hz⟩)]
          have hθ : M.θ ω = 0 := hp.2
          have hle := e4 hz'
          simp only [hρdef, if_pos hp] at hle
          simp only [hgdef, rv_zero M.v hθ, hs]
          linarith [bad_le M.hv hle]
        · rw [indicator_of_mem hz, indicator_of_notMem hp]
          have hn : ω ∉ (B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ := by
            rintro ⟨⟨hb, hs⟩, -⟩
            have hb' : h ω < ℓbar ω := hb
            have hs' : lstar S F M.v (sandbox ℓbar) ω = h ω := hs
            have := e2 hz' hp
            rw [hs'] at this
            exact absurd hb' (not_lt.2 this)
          rw [indicator_of_notMem hn]
      · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz h'.2)]
    have hR : Integrable (((B ∩ {ω | lstar S F M.v (sandbox ℓbar) ω = h ω}) ∩ Zᶜ).indicator
        (fun ω => rv M M.v (lstar S F M.v (sandbox ℓbar)) ω - rv M M.v ℓ' ω)) M.P := by
      have hLs := (isLStar_lstar ((sandbox_inPhi_v2 hτ).2.2 F M.v (v_prefs M))).1.1
      have hhF : IsStopLevel F.F h := hFG hh
      refine ((integrable_rv M hvW (measurable_stop hLs)).sub
        (integrable_rv M hvW (measurable_stop hℓ.1.1))).indicator ?_
      exact ((stopSigma_le _ _ _ hBh).inter
        (stopSigma_le _ _ _ (eq_mem_stopSigma hfin hLs hhF))).inter hZm.compl
    have hint := integral_mono_ae (hgi.indicator hZm.compl) hR hlow
    rw [integral_compl_xi S hξ hmap hind hgMg hgi h0.le h1.le] at hint
    linarith
  have hX : ∫ ω, P0.indicator g ω ∂M.P ≤ 0 :=
    nonpos_of_eps (a := 2 * C) fun ε h0 h1 => by have := hineq ε h0 h1; linarith
  have hP00 : M.P P0 = 0 := by
    refine null_of_pos_setIntegral_nonpos hP0m hgI.integrableOn ?_ ?_
    · filter_upwards [hνD] with ω h1 hp
      exact sub_pos.2 (bad_lt M.hv (h1 hp.1).1)
    · rw [← integral_indicator hP0m]; exact hX
  have hD0 : M.P D = 0 := by
    by_contra hne
    exact pos_bad hp0 hp1 (Gtop_le_top' S _ hDG) hne hP00
  rw [measure_eq_zero_iff_ae_notMem] at hD0
  filter_upwards [hD0] with ω hω hB l hl
  by_contra hne
  exact hω ⟨hB, lt_of_lt_of_le hl (le_lastNP hfin φ hne)⟩

/-- **Theorem 3, stopping case with a reachable infinite subsidy.** -/
theorem stop_reach_qnull {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) {h : Ω → L.Lvl} (hh : IsStopLevel S.G h) {φ : L.Lvl → Ω → EReal}
    (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by
  obtain ⟨t, ht, htb⟩ := hreach
  refine stop_noDom_of_eq hℓbar hfin hwp hh fun hW F u hu => ?_
  have h2 := stop_C2 hℓbar huniq hfin hp0 hp1 hφ hwp hh ht htb hQ hW
  have h3 := stop_C3 hℓbar hfin hp0 hp1 hφ hwp hh ht htb hQ hW
  have hvu := contW_of_prefs L M.hv hu
  have hρ := isContLStar_contLStar (hwp F u hu h hh)
  have hobj := obj_ne_bot_Q hfin hφ hh hQ F hvu hρ.1
  have hft := ae_ne_top_of_obj hφ F u hρ.1.1 hobj
  have hble := sb_le hℓbar.1.1 F hu
  filter_upwards [h2, h3, hft, hρ.1.2.1, hble] with ω e2 e3 ef eh eb hE
  have hhb : h ω ≤ ℓbar ω := by rw [← hE]; exact eb
  by_contra hne
  have hlt : h ω < contLStar S F u φ h ω := lt_of_le_of_ne eh (Ne.symm hne)
  rcases lt_or_eq_of_le hhb with hl | he
  · exact ef (e3 hl _ hlt)
  · exact ef (e2 he _ (by rw [← he]; exact hlt))

end Aux

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) :=
  Aux.stop_reach_qnull hℓbar huniq hfin hp0 hp1 hh hφ hwp hreach hQ
