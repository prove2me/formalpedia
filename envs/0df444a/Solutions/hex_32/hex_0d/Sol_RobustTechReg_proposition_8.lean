-- Prove2me | solution 1 for RobustTechReg.proposition_8
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:43:56.712466+00:00
-- url     : https://prove2.me/submissions/a54da9fc-d165-4655-b4fe-5df6d98b0953

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

private def value : StatePayoff := ⟨id, fun x => -x⟩

private def economy (P : Measure Ω) [IsProbabilityMeasure P] : Model Ω where
  P := P
  isProb := inferInstance
  θ := 0
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inl rfl
  v := value
  hv := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => neg_lt_neg h,
    contDiff_id.contDiffOn, contDiff_id.neg.contDiffOn, rfl, neg_zero⟩

private def market (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) (L : TechSpace) :
    Setting (economy P) L where
  G := MeasureTheory.Filtration.const _ ⊥ bot_le
  G_rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  signal := by
    refine ⟨0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, ?_⟩
    intro l
    change (⊥ : MeasurableSpace Ω) = _
    simp [MeasurableSpace.comap_const]
  absCont := by simp [Model.prior, economy]
  adverse := by simp [Model.prior, economy]
  rich := by
    refine ⟨ξ, hξ, hlaw, ?_⟩
    change Indep _ (MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) _ ⊔ ⨆ _ : L.Lvl, ⊥) P
    simpa [MeasurableSpace.comap_const] using (indep_bot_right (MeasurableSpace.comap ξ inferInstance) (μ := P))

private def levels : TechSpace where
  carrier := {0, 1}
  isCompact := (Set.finite_singleton (1 : ℝ)).insert 0 |>.isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by simp [Set.insert_subset_iff]
  discrete_or_continuous := Or.inl ((Set.finite_singleton _).insert _)

private def low : levels.Lvl := ⟨0, by simp [levels]⟩
private def high : levels.Lvl := ⟨1, by simp [levels]⟩

private lemma splitLevel (x : levels.Lvl) : x = low ∨ x = high := by
  rcases x.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private lemma low_lt_high : low < high := show (0 : ℝ) < 1 from zero_lt_one

private instance : Finite levels.Lvl := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
private instance : DiscreteTopology levels.Lvl := Finite.instDiscreteTopology

private lemma zero_belief (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (l : Ω → L.Lvl) :
    belief (economy P) F l = 0 := condExp_zero

private lemma identity_pref (P : Measure Ω) [IsProbabilityMeasure P] :
    value ∈ AgentPrefs (economy P).v :=
  ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

private lemma boundedUI {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ) (hm : ∀ i, Measurable (f i)) (hb : ∀ i ω, ‖f i ω‖ ≤ 1) :
    UniformIntegrable f 1 P := by
  have h : UniformIntegrable (fun _ : ι => fun _ : Ω => (1 : ℝ)) 1 P :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const _)
  refine ⟨fun i => (hm i).aestronglyMeasurable, ?_, ?_⟩
  · intro ε he
    obtain ⟨δ, hd, hδ⟩ := h.2.1 he
    refine ⟨δ, hd, fun i s hs hμ => le_trans (eLpNorm_mono ?_) (hδ i s hs hμ)⟩
    intro ω
    by_cases hw : ω ∈ s
    · simpa [hw] using hb i ω
    · simp [hw]
  · obtain ⟨c, hc⟩ := h.2.2
    exact ⟨c, fun i => le_trans (eLpNorm_mono fun ω => by simpa using hb i ω) (hc i)⟩

private lemma level_meas (F : Filtration levels.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) : Measurable l := by
  apply measurable_to_countable'
  intro x
  have hm : MeasurableSet {ω | l ω ≤ low} := by
    apply F.le low
    simpa using IsStoppingTime.measurableSet_le hl low
  rcases splitLevel x with rfl|rfl
  · have e : l ⁻¹' {low} = {ω | l ω ≤ low} := by
      ext ω
      rcases splitLevel (l ω) with h|h <;> simp [h, low_lt_high.not_ge, low_lt_high.ne']
    exact e.symm ▸ hm
  · have e : l ⁻¹' {high} = {ω | l ω ≤ low}ᶜ := by
      ext ω
      rcases splitLevel (l ω) with h|h <;> simp [h, low_lt_high.not_ge, low_lt_high.ne]
    rw [e]
    exact hm.compl

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ) (g : ℝ → ℝ)
    (hgc : ConvexOn ℝ Set.univ g)
    (hrel : ∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
      ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)),
    (⨅ F : Learning S, ⨆ ℓ ∈ {ℓ | IsUndominatedStop S F u φ ℓ}, ((payVal M F.F M.v ℓ : ℝ) : EReal)) =
      worstL S u φ) := by
  intro claim
  let S := market P ξ hξ hlaw levels
  let φ : levels.Lvl → Ω → EReal := fun x _ => ((-(x : ℝ) : ℝ) : EReal)
  have hφ : InPhi S φ := by
    refine ⟨fun _ => measurable_const, fun _ => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
    simp only [φ, EReal.toReal_coe]
    apply boundedUI (P := P)
    · exact fun i => (measurable_subtype_coe.comp (level_meas S.G i.val i.property)).neg
    · intro i ω
      rcases splitLevel (i.val ω) with h|h <;> simp [h, low, high]
  let g := fun x : ℝ => x + ‖x‖
  have hgc : ConvexOn ℝ Set.univ g := (convexOn_id convex_univ).add (convexOn_norm convex_univ)
  have e := claim S (fun _ => rfl) value (identity_pref P) φ hφ g hgc (by
    intro x ω
    simp only [φ, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rcases splitLevel x with rfl|rfl <;> norm_num [g, value, economy, low, high])
  have hz (F : Learning S) (l : Ω → levels.Lvl) : agentObj S F value φ l = 0 := by
    simp only [agentObj, zero_belief, Pi.zero_apply, StatePayoff.ind, value, zero_mul,
      sub_zero, one_mul, zero_add, φ, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    simp [eExp]
  have hbest (F : Learning S) : IsOpt S F value φ (fun _ => high) :=
    ⟨isStoppingTime_const F.F high, fun l _ => by rw [hz, hz]⟩
  have hbig (F : Learning S) : ∃ l, IsLStar S F value φ l := by
    refine ⟨fun _ => high, hbest F, fun l _ => Eventually.of_forall fun ω => ?_⟩
    rcases splitLevel (l ω) with h|h
    · exact h.le.trans low_lt_high.le
    · exact h.le
  let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have htop : lstar S F value φ =ᵐ[P] fun _ => high := by
    have h := (hbig F).choose_spec.2 _ (hbest F)
    rw [lstar, dif_pos (hbig F)]
    filter_upwards [h] with ω hw
    rcases splitLevel ((hbig F).choose ω) with hx|hx
    · exact (low_lt_high.not_ge (hw.trans hx.le)).elim
    · exact hx
  have hneg : outcome S F value φ = -1 := by
    rw [outcome, if_pos (hbig F), payVal, zero_belief]
    change (∫ ω, value.ind 0 (lstar S F value φ ω) ∂P) = _
    calc
      _ = ∫ _ : Ω, (-1 : ℝ) ∂P := integral_congr_ae (htop.mono fun ω hw => by
        rw [hw]
        simp [StatePayoff.ind, value, high])
      _ = _ := by simp
  have hnonneg : 0 ≤ worstL S value φ := by
    rw [← e]
    apply le_iInf
    intro F'
    have hu : IsUndominatedStop S F' value φ (fun _ => low) := by
      refine ⟨isStoppingTime_const F'.F low, ?_⟩
      simp [zero_belief, StatePayoff.ind, value, φ]
    refine le_iSup₂_of_le (fun _ => low) hu ?_
    simp only [payVal, zero_belief]
    simp [StatePayoff.ind, economy, value, low]
  have hle := hnonneg.trans (iInf_le (fun F' => (outcome S F' value φ : EReal)) F)
  rw [hneg] at hle
  exact (show ¬ (0 : ℝ) ≤ -1 by norm_num) (EReal.coe_le_coe_iff.mp (by simpa using hle))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ) (g : ℝ → ℝ)
    (hgc : ConvexOn ℝ Set.univ g)
    (hrel : ∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
      ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)),
    (⨅ F : Learning S, ⨆ ℓ ∈ {ℓ | IsUndominatedStop S F u φ ℓ}, ((payVal M F.F M.v ℓ : ℝ) : EReal)) =
      worstL S u φ) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
