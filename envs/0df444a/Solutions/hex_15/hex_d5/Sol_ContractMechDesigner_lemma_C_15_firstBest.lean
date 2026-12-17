-- Prove2me | solution 1 for ContractMechDesigner.lemma_C_15_firstBest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:23:09.519225+00:00
-- url     : https://prove2.me/submissions/daa1c94e-c30a-4b28-8dd2-4b53642d1e3f

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace CMDAux
open ContractMechDesigner


/-- Support of a pushforward along a homeomorphism. -/
theorem mem_support_map_homeomorph (μ : Measure ℝ) (e : ℝ ≃ₜ ℝ) (x : ℝ) :
    x ∈ (μ.map e).support ↔ e.symm x ∈ μ.support := by
  have hmap : μ.map e = μ.map e.toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  constructor
  · intro h V hV
    have hU : e.symm ⁻¹' V ∈ nhds x := e.symm.continuous.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' (e.symm ⁻¹' V) = V := by
      ext y; simp
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = e ⁻¹' U := rfl
    rw [this]
    apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hU

/-- The map `c ↦ a - c` as a homeomorphism (its own inverse). -/
def negShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun c := a - c
  invFun c := a - c
  left_inv c := by simp
  right_inv c := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_negShift (μ : Measure ℝ) (a x : ℝ) :
    x ∈ (μ.map fun c => a - c).support ↔ a - x ∈ μ.support := by
  have : (fun c => a - c) = (negShift a : ℝ → ℝ) := rfl
  rw [this, mem_support_map_homeomorph]
  rfl

/-- The map `c ↦ (a j - c j)_j` as a homeomorphism of `Fin n → ℝ`. -/
def negShiftPi {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun j => negShift (a j)

theorem negShiftPi_apply {n : ℕ} (a c : Fin n → ℝ) :
    (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) c = fun j => a j - c j := rfl

theorem pi_map_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) :
    Measure.pi (fun j => (G j).map fun c => a j - c) =
      (Measure.pi G).map fun c => fun j => a j - c j := by
  rw [Measure.pi_map_pi (fun i => by fun_prop)]

theorem integral_pi_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(Measure.pi fun j => (G j).map fun c => a j - c) =
      ∫ c, f (fun j => a j - c j) ∂(Measure.pi G) := by
  rw [pi_map_negShift]
  have : (fun c : Fin n → ℝ => fun j => a j - c j) = (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) :=
    rfl
  rw [this, (negShiftPi a).isClosedEmbedding.integral_map]
  rfl



theorem measurable_density (μ : Measure ℝ) : Measurable (density μ) := by
  unfold density
  exact measurable_derivWithin_Ici _

theorem measurable_virtualValue (μ : Measure ℝ) : Measurable (virtualValue μ) := by
  unfold virtualValue
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  exact measurable_id.sub ((measurable_const.sub h1).div (measurable_density μ))

theorem measurableSet_vvDomain (μ : Measure ℝ) : MeasurableSet (vvDomain μ) := by
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  have : vvDomain μ = μ.support ∩ ({z | cdf μ z = 1} ∪ {z | 0 < density μ z}) := by
    ext z; simp only [vvDomain, mem_setOf_eq, mem_inter_iff, mem_union]
  rw [this]
  exact Measure.isClosed_support.measurableSet.inter
    ((measurableSet_eq_fun h1 measurable_const).union
      (measurableSet_lt measurable_const (measurable_density μ)))

theorem measurableSet_vwmWins {n : ℕ} (laws : Fin n → Measure ℝ) (i : Fin n) :
    MeasurableSet {v : Fin n → ℝ | vwmWins laws v i} := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : {v : Fin n → ℝ | vwmWins laws v i} =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | 0 ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [vwmWins, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))



/-- The translation `w ↦ w + a` as a homeomorphism. -/
def addShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun w := w + a
  invFun w := w - a
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_add (μ : Measure ℝ) (a z : ℝ) :
    z ∈ (μ.map fun w => w + a).support ↔ z - a ∈ μ.support := by
  have hmap : μ.map (fun w => w + a) = μ.map (addShift a).toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  have hcont1 : Continuous fun w : ℝ => w + a := by fun_prop
  have hcont2 : Continuous fun w : ℝ => w - a := by fun_prop
  constructor
  · intro h V hV
    have hU : (fun w => w - a) ⁻¹' V ∈ nhds z := hcont2.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' ((fun w => w - a) ⁻¹' V) = V := by
      ext y; simp [addShift]
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = (fun w => w + a) ⁻¹' U := rfl
    rw [this]
    apply hcont1.continuousAt.preimage_mem_nhds
    simpa using hU

instance isProbabilityMeasure_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (μ.map fun w => w + a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem cdf_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    cdf (μ.map fun w => w + a) z = cdf μ (z - a) := by
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext w; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith

theorem cdf_map_add_fun (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (cdf (μ.map fun w => w + a) : ℝ → ℝ) = fun z => cdf μ (z - a) := by
  funext z; exact cdf_map_add μ a z

theorem density_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    density (μ.map fun w => w + a) z = density μ (z - a) := by
  unfold density
  rw [cdf_map_add_fun, derivWithin_comp_sub_const]
  congr 1
  ext y
  simp only [Set.mem_vadd_set, mem_Ici, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩; linarith
  · intro hy; exact ⟨y + a, by linarith, by ring⟩

theorem virtualValue_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    virtualValue (μ.map fun w => w + a) z = virtualValue μ (z - a) + a := by
  unfold virtualValue
  rw [density_map_add, cdf_map_add]
  ring

theorem hazardRate_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    hazardRate (μ.map fun w => w + a) z = hazardRate μ (z - a) := by
  unfold hazardRate
  rw [density_map_add, cdf_map_add]

theorem mem_vvDomain_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    z ∈ vvDomain (μ.map fun w => w + a) ↔ z - a ∈ vvDomain μ := by
  simp only [vvDomain, mem_setOf_eq, mem_support_map_add, cdf_map_add, density_map_add]

theorem survival_map_add (μ : Measure ℝ) (a p : ℝ) :
    survival (μ.map fun w => w + a) p = survival μ (p - a) := by
  unfold survival
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith

theorem isRegular_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsRegular (μ.map fun w => w + a) ↔ IsRegular μ := by
  -- reduce both directions to a single implication applied with `a` and `-a`
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsRegular ν → IsRegular (ν.map fun w => w + b) := by
    intro ν _ b ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_vvDomain_map_add] at hx hy
      rw [virtualValue_map_add, virtualValue_map_add]
      have := h1 hx hy (by linarith)
      linarith
    · intro z hz hzv y hy
      rw [mem_support_map_add] at hz hy
      rw [mem_vvDomain_map_add] at hzv
      have := h2 _ hz hzv _ hy
      linarith
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

theorem isMHR_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsMHR (μ.map fun w => w + a) ↔ IsMHR μ := by
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsMHR ν → IsMHR (ν.map fun w => w + b) := by
    intro ν _ b h x hx y hy hxy
    simp only [mem_setOf_eq, mem_support_map_add, cdf_map_add] at hx hy
    rw [hazardRate_map_add, hazardRate_map_add]
    exact h hx hy (by linarith)
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

/-- The contracted law is the contribution law translated by `⟨t, γ_i⟩ − r_i`. -/
theorem contractedLaw_eq_map {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    contractedLaw I t i = (contribLaw I i).map fun w => w + (payment I t i - reward I i) := by
  unfold contractedLaw contribLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext c
  simp only [Function.comp]
  ring

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem density_nonneg (μ : Measure ℝ) (z : ℝ) : 0 ≤ density μ z := by
  unfold density
  exact ((cdf μ).mono.monotoneOn _).derivWithin_nonneg

theorem virtualValue_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    virtualValue μ z ≤ z := by
  unfold virtualValue
  have h1 : 0 ≤ 1 - cdf μ z := sub_nonneg.2 (cdf_le_one μ z)
  have := div_nonneg h1 (density_nonneg μ z)
  linarith

theorem support_subset_Iic (μ : Measure ℝ) {r : ℝ} (hr : μ (Ioi r) = 0) :
    μ.support ⊆ Iic r := by
  apply Measure.support_subset_of_isClosed isClosed_Iic
  rw [mem_ae_iff, compl_Iic]; exact hr

theorem measure_Ioi_eq_zero_of_upper (μ : Measure ℝ) {b : ℝ} (hb : ∀ y ∈ μ.support, y ≤ b) :
    μ (Ioi b) = 0 := by
  apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
  intro y hy hys
  exact absurd (hb y hys) (not_le.2 hy)

theorem cdf_eq_one_of_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : ∀ y ∈ μ.support, y ≤ b) : cdf μ b = 1 := by
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    measure_Ioi_eq_zero_of_upper μ hb]
  simp

/-- The top of the support of a law satisfying Assumption 2.3 and carried by `(-∞, r]`. -/
theorem exists_top (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) :
    ∃ b ∈ μ.support, (∀ y ∈ μ.support, y ≤ b) ∧ cdf μ b = 1 ∧ 0 < b := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddAbove μ.support := ⟨r, fun y hy => support_subset_Iic μ hr hy⟩
  set b := sSup μ.support
  have hb : b ∈ μ.support := Measure.isClosed_support.csSup_mem hne hbdd
  have hub : ∀ y ∈ μ.support, y ≤ b := fun y hy => le_csSup hbdd hy
  refine ⟨b, hb, hub, cdf_eq_one_of_upper μ hub, ?_⟩
  have hpos : 0 < μ (Ioi 0) := by
    have h0 := hμ.nondegenerate
    rw [cdf_eq_real, Measure.real] at h0
    have : μ (Iic 0) ≠ 1 := by
      intro h; rw [h] at h0; simp at h0
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    have hle : μ (Iic 0) ≤ 1 := prob_le_one
    exact tsub_pos_of_lt (lt_of_le_of_ne hle this)
  obtain ⟨y, hy0, hys⟩ := Measure.nonempty_inter_support_of_pos hpos
  exact lt_of_lt_of_le hy0 (hub y hys)

theorem top_mem_vvDomain (μ : Measure ℝ) {b : ℝ} (hb : b ∈ μ.support) (hb1 : cdf μ b = 1) :
    b ∈ vvDomain μ := ⟨hb, Or.inl hb1⟩

theorem virtualValue_top (μ : Measure ℝ) {b : ℝ} (hb1 : cdf μ b = 1) :
    virtualValue μ b = b := by
  simp [virtualValue, hb1]

/-- Below the top of the support, the CDF is `< 1`. -/
theorem cdf_lt_one_of_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ] {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : cdf μ y < 1 := by
  have hpos : 0 < μ (Ioi y) :=
    (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  have hne : μ (Ioi y) ≠ ⊤ := measure_ne_top _ _
  have h1 : (1 - μ (Ioi y)) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have h2 : (1 - μ (Ioi y)).toReal < (1 : ENNReal).toReal :=
    (ENNReal.toReal_lt_toReal (by simp) ENNReal.one_ne_top).2 h1
  simpa using h2

/-- No atom strictly below the top of the support. -/
theorem measure_singleton_of_lt_top (μ : Measure ℝ) (hμ : Assumption23 μ) {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : μ {y} = 0 := by
  by_contra h
  exact absurd (hμ.atom_right y h b hb) (not_le.2 hyb)

/-- Almost every point is in `vvDomain`. -/
theorem ae_vvDomain (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) : μ (vvDomain μ)ᶜ = 0 := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  -- complement ⊆ supportᶜ ∪ (support \ vvDomain), the latter has at most one point z0
  by_cases hex : ∃ z0 ∈ μ.support, z0 ∉ vvDomain μ
  · obtain ⟨z0, hz0, hz0v⟩ := hex
    have hsub : (vvDomain μ)ᶜ ⊆ μ.supportᶜ ∪ {z0} := by
      intro z hz
      by_cases hzs : z ∈ μ.support
      · right
        have h1 := hμ.regular.2 z hzs hz z0 hz0
        have h2 := hμ.regular.2 z0 hz0 hz0v z hzs
        simp [le_antisymm h1 h2]
      · left; exact hzs
    apply measure_mono_null hsub
    rw [measure_union_null_iff]
    refine ⟨Measure.measure_compl_support, ?_⟩
    by_contra h
    -- an atom at z0: then z0 is the top, cdf = 1, contradiction
    have hz0top : ∀ y ∈ μ.support, y ≤ z0 := hμ.atom_right z0 h
    exact hz0v ⟨hz0, Or.inl (cdf_eq_one_of_upper μ hz0top)⟩
  · push_neg at hex
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro z hz hzs
    exact hz (hex z hzs)

/-- An interior point of the support below the top has positive density. -/
theorem mem_interior_support (μ : Measure ℝ) (hμ : Assumption23 μ) {y1 y y2 : ℝ}
    (h1 : y1 ∈ μ.support) (h2 : y2 ∈ μ.support) (hy1 : y1 < y) (hy2 : y < y2) :
    y ∈ interior μ.support := by
  have hIcc : Icc y1 y2 ⊆ μ.support := hμ.support_ordConnected.out h1 h2
  exact interior_mono hIcc (by rw [interior_Icc]; exact ⟨hy1, hy2⟩)

theorem density_pos_of_between (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {y1 y b : ℝ} (h1 : y1 ∈ μ.support) (hb : b ∈ μ.support) (hy : y ∈ μ.support)
    (hy1 : y1 < y) (hyb : y < b) : 0 < density μ y := by
  rcases (density_nonneg μ y).lt_or_eq with h | h
  · exact h
  · exfalso
    have hnot : y ∉ vvDomain μ := by
      rintro ⟨_, hc | hd⟩
      · exact absurd hc (cdf_lt_one_of_lt_top μ hb hyb).ne
      · linarith
    exact absurd (hμ.regular.2 y hy hnot y1 h1) (not_le.2 hy1)

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem survival_eq_of_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ}
    (hy : μ {y} = 0) : survival μ y = 1 - cdf μ y := by
  unfold survival
  rw [cdf_eq_real, Measure.real]
  have h1 : μ (Ici y) = μ (Ioi y) := by
    rw [← Ioi_union_left, measure_union (by simp) (measurableSet_singleton y), hy, add_zero]
  rw [h1, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

/-- `y ↦ Pr[v ≥ y]` is left-continuous. -/
theorem tendsto_survival_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Tendsto (survival μ) (𝓝[<] y) (𝓝 (survival μ y)) := by
  have h1 := tendsto_measure_biInter_gt (μ := μ) (s := fun u => Ici (-u)) (a := -y)
    (fun u _ => measurableSet_Ici.nullMeasurableSet)
    (fun i j _ hij => Ici_subset_Ici.2 (by linarith))
    ⟨-y + 1, by linarith, measure_ne_top _ _⟩
  have hI : ⋂ u > -y, Ici (-u) = Ici y := by
    ext z
    simp only [mem_iInter, mem_Ici, gt_iff_lt]
    constructor
    · intro h
      by_contra hz
      push Not at hz
      have := h (-((z + y) / 2)) (by linarith)
      linarith
    · intro hz u hu; linarith
  rw [hI] at h1
  have h2 := h1.comp (tendsto_neg_nhdsLT (a := y))
  have h3 : Tendsto (fun y' => μ (Ici y')) (𝓝[<] y) (𝓝 (μ (Ici y))) := by
    refine h2.congr fun y' => ?_
    simp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

theorem cdf_continuousAt_interior (μ : Measure ℝ) (hμ : Assumption23 μ) {y : ℝ}
    (hy : y ∈ interior μ.support) : ContinuousAt (cdf μ) y := by
  rw [continuousAt_iff_continuous_left_right]
  obtain ⟨⟨d, hd⟩, _⟩ := hμ.differentiable y hy
  exact ⟨hd.continuousWithinAt, (cdf μ).right_continuous y⟩

/-- Right derivative of `R̃(y) = (y - x)(1 - F(y))` at interior points. -/
theorem hasDerivWithinAt_rev (μ : Measure ℝ) (hμ : Assumption23 μ) (x : ℝ) {y : ℝ}
    (hy : y ∈ interior μ.support) :
    HasDerivWithinAt (fun y => (y - x) * (1 - cdf μ y))
      ((1 - cdf μ y) - (y - x) * density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h1 : HasDerivWithinAt (fun y => y - x) 1 (Ici y) y := (hasDerivWithinAt_id y _).sub_const x
  have h2 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  have := h1.mul h2
  refine this.congr_deriv ?_
  ring

/-- Claim C: if `z ∈ vvDomain μ` and `x = ϕ(z)`, then `z` maximizes `y ↦ (y − x)·Pr[v ≥ y]` over the
support. -/
theorem revenue_shift_max (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {r : ℝ} (hr : μ (Ioi r) = 0) {z : ℝ} (hz : z ∈ vvDomain μ) {y : ℝ} (hy : y ∈ μ.support) :
    (y - virtualValue μ z) * survival μ y ≤ (z - virtualValue μ z) * survival μ z := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  set x := virtualValue μ z with hxdef
  obtain ⟨hzs, hzdom⟩ := hz
  by_cases hz1 : cdf μ z = 1
  · -- z is the top
    have hx : x = z := by rw [hxdef, virtualValue_top μ hz1]
    have hyz : y ≤ z := by
      by_contra hwz
      push Not at hwz
      exact absurd hz1 (cdf_lt_one_of_lt_top μ hy hwz).ne
    rw [hx, sub_self, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
  · have hzd : 0 < density μ z := hzdom.resolve_left hz1
    have hzb : z < b := lt_of_le_of_ne (hub z hzs) (fun h => hz1 (h ▸ hb1))
    have hzv : z ∈ vvDomain μ := ⟨hzs, Or.inr hzd⟩
    set R : ℝ → ℝ := fun t => (t - x) * (1 - cdf μ t) with hR
    set D : ℝ → ℝ := fun t => (1 - cdf μ t) - (t - x) * density μ t with hD
    -- interior points between a support point and the top
    have hint : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b →
        t ∈ interior μ.support ∧ t ∈ vvDomain μ ∧ 0 < density μ t := by
      intro y1 t h1 h1t htb
      have hti := mem_interior_support μ hμ h1 hb h1t htb
      have hts : t ∈ μ.support := interior_subset hti
      have hd := density_pos_of_between μ hμ h1 hb hts h1t htb
      exact ⟨hti, ⟨hts, Or.inr hd⟩, hd⟩
    have hDsign : ∀ t, 0 < density μ t → D t = density μ t * (x - virtualValue μ t) := by
      intro t ht
      simp only [hD, virtualValue]
      field_simp
      ring
    have hRcont : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b → ContinuousAt R t := by
      intro y1 t h1 h1t htb
      have hc := cdf_continuousAt_interior μ hμ (hint h1 h1t htb).1
      exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.sub hc)
    have hRright : ∀ t, Tendsto R (𝓝[>] t) (𝓝 (R t)) := by
      intro t
      have hc : ContinuousWithinAt (cdf μ) (Ioi t) t :=
        ((cdf μ).right_continuous t).mono Ioi_subset_Ici_self
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul
        (continuousWithinAt_const.sub hc)).tendsto
    have hmono := hμ.regular.1
    -- decreasing after z
    have hdec : ∀ y' ∈ Ioo z b, R y' ≤ R z := by
      rintro y' ⟨hzy', hy'b⟩
      have key : ∀ c ∈ Ioo z y', R y' ≤ R c := by
        rintro c ⟨hzc, hcy'⟩
        have hcont : ContinuousOn R (Icc c y') := fun t ht =>
          (hRcont hzs (lt_of_lt_of_le hzc ht.1) (lt_of_le_of_lt ht.2 hy'b)).continuousWithinAt
        have := image_le_of_deriv_right_le_deriv_boundary (f := R) (f' := D) (a := c) (b := y')
          (B := fun _ => R c) (B' := fun _ => 0) hcont
          (fun t ht => hasDerivWithinAt_rev μ hμ x
            (hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)).1)
          le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
          (fun t ht => by
            obtain ⟨_, htv, htd⟩ := hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)
            rw [hDsign t htd]
            have : x ≤ virtualValue μ t := hmono hzv htv (by linarith [ht.1])
            exact mul_nonpos_of_nonneg_of_nonpos htd.le (by linarith))
          (right_mem_Icc.2 hcy'.le)
        exact this
      apply ge_of_tendsto (hRright z)
      filter_upwards [Ioo_mem_nhdsGT hzy'] with c hc
      exact key c hc
    -- increasing before z
    have hinc : ∀ y ∈ μ.support, y < z → R y ≤ R z := by
      intro y hys hyz
      have key1 : ∀ y' ∈ Ioo y z, R y' ≤ R z := by
        rintro y' ⟨hyy', hy'z⟩
        have key : ∀ c ∈ Ioo y' z, R y' ≤ R c := by
          rintro c ⟨hy'c, hcz⟩
          have hcont : ContinuousOn (fun t => -R t) (Icc y' c) := fun t ht =>
            (hRcont hys (lt_of_lt_of_le hyy' ht.1)
              (by linarith [ht.2])).neg.continuousWithinAt
          have := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -R t)
            (f' := fun t => -D t) (a := y') (b := c)
            (B := fun _ => -R y') (B' := fun _ => 0) hcont
            (fun t ht => (hasDerivWithinAt_rev μ hμ x
              (hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])).1).neg)
            le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
            (fun t ht => by
              obtain ⟨_, htv, htd⟩ := hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])
              rw [hDsign t htd]
              have : virtualValue μ t ≤ x := hmono htv hzv (by linarith [ht.2])
              have := mul_nonneg htd.le (sub_nonneg.2 this)
              linarith)
            (right_mem_Icc.2 hy'c.le)
          linarith
        have hcz : Tendsto R (𝓝[<] z) (𝓝 (R z)) :=
          (hRcont hys hyz hzb).tendsto.mono_left nhdsWithin_le_nhds
        apply ge_of_tendsto hcz
        filter_upwards [Ioo_mem_nhdsLT hy'z] with c hc
        exact key c hc
      apply le_of_tendsto (hRright y)
      filter_upwards [Ioo_mem_nhdsGT hyz] with c hc
      exact key1 c hc
    have hsurv : ∀ t ∈ μ.support, t < b → survival μ t = 1 - cdf μ t := fun t _ htb =>
      survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb htb)
    rw [hsurv z hzs hzb]
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · rw [hsurv y hy (lt_trans hyz hzb)]; exact hinc y hy hyz
    · rw [hsurv y hy hzb]
    · rcases (hub y hy).lt_or_eq with hyb | hyb
      · rw [hsurv y hy hyb]; exact hdec y ⟨hzy, hyb⟩
      · -- y = b: left limit
        subst hyb
        have ht : Tendsto (fun t => (t - x) * survival μ t) (𝓝[<] y) (𝓝 ((y - x) * survival μ y)) :=
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).mul
            (tendsto_survival_left μ y)
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hzy] with c hc
        rw [hsurv c (by
          rcases hμ.support_ordConnected.out hzs hy ⟨hc.1.le, hc.2.le⟩ with h
          exact h) hc.2]
        exact hdec c hc

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

/-- Mean value inequality from right derivatives on the open interval. -/
theorem rd_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivWithinAt f (f' y) (Ici y) y) (hC : ∀ y ∈ Ioo a b, f' y ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have key : ∀ a' ∈ Ioo a b, f b ≤ f a' + C * (b - a') := by
    intro a' ha'
    have hB : ∀ y, HasDerivWithinAt (fun y => f a' + C * (y - a')) C (Ici y) y := fun y =>
      ((((hasDerivWithinAt_id y (Ici y)).sub_const a').const_mul C).const_add (f a')).congr_deriv
        (by simp)
    have := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := a') (b := b)
      (hc.mono (Icc_subset_Icc ha'.1.le le_rfl))
      (fun y hy => hd y ⟨ha'.1.trans_le hy.1, hy.2⟩)
      (B := fun y => f a' + C * (y - a')) (B' := fun _ => C) (by simp)
      (by fun_prop) (fun y _ => hB y)
      (fun y hy => hC y ⟨ha'.1.trans_le hy.1, hy.2⟩)
    exact this ⟨ha'.2.le, le_rfl⟩
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    have := (hc a ⟨le_rfl, hab⟩).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT h] at this
  have h2 : Tendsto (fun a' => C * (b - a')) (𝓝[>] a) (𝓝 (C * (b - a))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto (h1.add h2) (eventually_of_mem (Ioo_mem_nhdsGT h) key)
  linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- On `[x, b)` (no atoms there) the survival function is `1 − F`. -/
theorem survival_eq_below_top (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    survival μ y = 1 - cdf μ y :=
  survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb hyb)

/-- Exponential lower bound on the survival function from an upper bound `K` on the hazard rate,
in the case where some point of the support lies at or below `x`. -/
theorem survival_ge_of_hazard_aux (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  rcases hxz.eq_or_lt with hxz' | hxz'
  · subst hxz'; simp
  have hint : ∀ y ∈ Ioo x z, y ∈ interior μ.support := fun y hy =>
    mem_interior_support μ hμ hy1 hb (hy1x.trans_lt hy.1) (hy.2.trans_le hzb)
  set Φ := fun y => -(survival μ y * Real.exp (K * (y - x))) with hΦ
  -- continuity
  have hcS : ContinuousOn (survival μ) (Icc x z) := by
    intro y hy
    rcases hy.2.lt_or_eq with hyz | hyz
    · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
        exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
        (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
      refine continuousWithinAt_const.sub ?_
      rcases hy.1.lt_or_eq with hxy | hxy
      · exact (cdf_continuousAt_interior μ hμ (hint y ⟨hxy, hyz⟩)).continuousWithinAt
      · subst hxy
        exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
    · subst hyz
      have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
      rw [continuousWithinAt_Iio_iff_Iic] at this
      exact this.mono fun u hu => hu.2
  have hcΦ : ContinuousOn Φ (Icc x z) :=
    (hcS.mul ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn)).neg
  -- right derivative
  have hd : ∀ y ∈ Ioo x z, HasDerivWithinAt Φ
      (-((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K))) (Ici y) y := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hF := (hμ.differentiable y (hint y hy)).2
    have hS : HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
      have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y :=
        hF.const_sub 1
      refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
      exact survival_eq_below_top μ hμ hb hy'
    have hE : HasDerivWithinAt (fun y => Real.exp (K * (y - x))) (Real.exp (K * (y - x)) * K)
        (Ici y) y := by
      have := (((hasDerivAt_id y).sub_const x).const_mul K).exp
      simpa using this.hasDerivWithinAt
    exact (hS.mul hE).neg
  have hbound : ∀ y ∈ Ioo x z, -((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K)) ≤ 0 := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hcdf := cdf_lt_one_of_lt_top μ hb hyb
    have hpos : 0 < 1 - cdf μ y := by linarith
    have hhz := hh y hy
    rw [hazardRate, div_le_iff₀ hpos] at hhz
    rw [survival_eq_below_top μ hμ hb hyb]
    have he := Real.exp_pos (K * (y - x))
    nlinarith
  have := rd_le hxz'.le hcΦ hd hbound
  simp only [hΦ, sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul] at this
  have hexp : Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) = 1 := by
    rw [← Real.exp_add]; simp
  have hS0 : 0 ≤ survival μ z := ENNReal.toReal_nonneg
  have h2 : survival μ x ≤ survival μ z * Real.exp (K * (z - x)) := by linarith
  calc survival μ x * Real.exp (-(K * (z - x)))
      ≤ survival μ z * Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = survival μ z := by rw [mul_assoc, hexp, mul_one]

theorem survival_antitone : Antitone (survival μ) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.2 h))

theorem survival_le_one (y : ℝ) : survival μ y ≤ 1 := by
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Exponential lower bound on the survival function from a hazard-rate bound. -/
theorem survival_ge_of_hazard (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hK : 0 ≤ K) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, y ∈ μ.support → hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ x
  · obtain ⟨y1, hy1, hy1x⟩ := hx
    refine survival_ge_of_hazard_aux μ hμ hb ⟨y1, hy1, hy1x⟩ hxz hzb fun y hy => hh y hy ?_
    exact hμ.support_ordConnected.out hy1 hb ⟨hy1x.trans hy.1.le, (hy.2.trans_le hzb).le⟩
  push Not at hx
  -- every support point is `> x`; let `a0` be the bottom of the support
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨x, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hxa0 : x ≤ a0 := le_csInf hne fun y hy => (hx y hy).le
  have hSa0 : survival μ a0 = 1 := by
    unfold survival
    have hc : μ (Iio a0) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro y hy hys
      exact absurd (csInf_le hbdd hys) (not_le.2 hy)
    have : μ (Ici a0) = 1 := by
      rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
    simp [this]
  have hSx : survival μ x = 1 := by
    have h1 := survival_antitone μ hxa0
    have h2 := survival_le_one μ x
    linarith
  rcases le_or_gt z a0 with hza | hza
  · have h1 : survival μ z = 1 := by
      have := survival_antitone μ hza
      have h2 := survival_le_one μ z
      linarith
    rw [h1, hSx, one_mul]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ K * (z - x) := mul_nonneg hK (by linarith)
    linarith
  · have h := survival_ge_of_hazard_aux μ hμ hb (x := a0) (z := z) (K := K) ⟨a0, ha0, le_rfl⟩
      hza.le hzb fun y hy => hh y ⟨hxa0.trans_lt hy.1, hy.2⟩
        (hμ.support_ordConnected.out ha0 hb ⟨hy.1.le, (hy.2.trans_le hzb).le⟩)
    rw [hSa0, one_mul] at h
    rw [hSx, one_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have : K * (z - a0) ≤ K * (z - x) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith

/-- Below the smallest point `z` with virtual value `≥ x`, the hazard rate is at most
`1/(z − x)` (MHR). -/
theorem hazard_le_of_min (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z y : ℝ} (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) (hy : y ∈ μ.support)
    (hmin : ∀ y' ∈ vvDomain μ, x ≤ virtualValue μ y' → z ≤ y') :
    hazardRate μ y ≤ 1 / (z - x) := by
  by_contra H
  push Not at H
  have hzx : 0 < z - x := by linarith
  have hpos : 0 < hazardRate μ y := lt_trans (by positivity) H
  set c := x + 1 / hazardRate μ y
  have hc : c < z := by
    have : 1 / hazardRate μ y < z - x := by
      rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hzx] at H; linarith
    simp only [c]; linarith
  set y' := (max y c + z) / 2
  have hy'1 : y < y' := by have := le_max_left y c; simp only [y']; linarith
  have hy'2 : y' < z := by have := max_lt hyz hc; simp only [y']; linarith
  have hy'c : c < y' := by have := le_max_right y c; simp only [y']; linarith
  have hy'b : y' < b := hy'2.trans_le hzb
  have hy's : y' ∈ μ.support := hμ.support_ordConnected.out hy hb ⟨hy'1.le, hy'b.le⟩
  have hd : 0 < density μ y' := density_pos_of_between μ hμ hy hb hy's hy'1 hy'b
  have hvv : y' ∈ vvDomain μ := ⟨hy's, Or.inr hd⟩
  have hϕ : virtualValue μ y' < x := by
    by_contra h'; push Not at h'
    exact absurd (hmin y' hvv h') (not_le.2 hy'2)
  have hmono : hazardRate μ y ≤ hazardRate μ y' :=
    hmhr ⟨hy, cdf_lt_one_of_lt_top μ hb (hyz.trans_le hzb)⟩
      ⟨hy's, cdf_lt_one_of_lt_top μ hb hy'b⟩ hy'1.le
  have h1 : (1 - cdf μ y') / density μ y' ≤ 1 / hazardRate μ y := by
    have : (1 - cdf μ y') / density μ y' = 1 / hazardRate μ y' := by
      simp [hazardRate]
    rw [this]
    exact one_div_le_one_div_of_le hpos hmono
  simp only [virtualValue] at hϕ
  simp only [c] at hy'c
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem survival_continuousOn (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hzb : z ≤ b) :
    ContinuousOn (survival μ) (Icc x z) := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  intro y hy
  rcases hy.2.lt_or_eq with hyz | hyz
  · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
      exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
      (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
    refine continuousWithinAt_const.sub ?_
    rcases hy.1.lt_or_eq with hxy | hxy
    · exact (cdf_continuousAt_interior μ hμ (mem_interior_support μ hμ hy1 hb
        (hy1x.trans_lt hxy) (hyz.trans_le hzb))).continuousWithinAt
    · subst hxy
      exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
  · subst hyz
    have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
    rw [continuousWithinAt_Iio_iff_Iic] at this
    exact this.mono fun u hu => hu.2

theorem hasDerivWithinAt_survival (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
  exact survival_eq_below_top μ hμ hb hy'

theorem hazardRate_nonneg (y : ℝ) : 0 ≤ hazardRate μ y := by
  unfold hazardRate
  apply div_nonneg (density_nonneg μ y)
  have : cdf μ y ≤ 1 := cdf_le_one μ y
  linarith

theorem survival_pos_of_lt_top {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    0 < survival μ y := by
  unfold survival
  have hpos : 0 < μ (Ioi y) := (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono Ioi_subset_Ici_self)).ne'
    (measure_ne_top _ _)

/-- Right derivative of `L = −log S` at interior points below the top. -/
theorem hasDerivWithinAt_negLogSurv (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (fun t => -Real.log (survival μ t)) (hazardRate μ y) (Ici y) y := by
  have hS := hasDerivWithinAt_survival μ hμ hb hy hyb
  have hpos := survival_pos_of_lt_top μ hb hyb
  have := (hS.log hpos.ne').neg
  refine this.congr_deriv ?_
  rw [survival_eq_below_top μ hμ hb hyb, hazardRate]
  ring

/-- Bottom of the support: below it the survival function is `1`. -/
theorem survival_eq_one_below {y : ℝ} (hy : ∀ y1 ∈ μ.support, y ≤ y1) : survival μ y = 1 := by
  unfold survival
  have hc : μ (Iio y) = 0 := by
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro u hu hus
    exact absurd (hy u hus) (not_le.2 hu)
  have : μ (Ici y) = 1 := by
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
  simp [this]

theorem density_eq_zero_below {u : ℝ} (hu : ∀ y1 ∈ μ.support, u < y1) : density μ u = 0 := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hu y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hu a0 ha0
  have hzero : ∀ t < a0, cdf μ t = 0 := by
    intro t ht
    rw [cdf_eq_real, Measure.real]
    have : μ (Iic t) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro s hs hss
      exact absurd (csInf_le hbdd hss) (not_le.2 (lt_of_le_of_lt hs ht))
    simp [this]
  have hd : HasDerivWithinAt (cdf μ) 0 (Ici u) u := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici u) u := hasDerivWithinAt_const _ _ _
    refine h0.congr_of_eventuallyEq ?_ (hzero u hua)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hua)] with t ht
    exact hzero t ht
  exact hd.derivWithin (uniqueDiffWithinAt_Ici u)

/-- (G1) supporting-line inequality from the left endpoint. -/
theorem negLogSurv_G1 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hub : u < b) (hvb : v ≤ b) (hSv : 0 < survival μ v) :
    hazardRate μ u * (v - u) ≤ -Real.log (survival μ v) - -Real.log (survival μ u) := by
  have hSu : survival μ v ≤ survival μ u := survival_antitone μ huv
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · obtain ⟨y1, hy1, hy1u⟩ := hx
    have hus : u ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u, hub.le⟩
    have hint : ∀ t ∈ Ioo u v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans_le hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb
    have hpos : ∀ t ∈ Icc u v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => hazardRate μ u * t - -Real.log (survival μ t)) (Icc u v) :=
      (continuousOn_const.mul continuousOn_id).sub (hcS.log hpos).neg
    have hd : ∀ t ∈ Ioo u v, HasDerivWithinAt
        (fun t => hazardRate μ u * t - -Real.log (survival μ t))
        (hazardRate μ u * 1 - hazardRate μ t) (Ici t) t := fun t ht =>
      ((hasDerivWithinAt_id t _).const_mul _).sub
        (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans_le hvb))
    have hbd : ∀ t ∈ Ioo u v, hazardRate μ u * 1 - hazardRate μ t ≤ 0 := by
      intro t ht
      have htb : t < b := ht.2.trans_le hvb
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hus, cdf_lt_one_of_lt_top μ hb hub⟩ ⟨hts, cdf_lt_one_of_lt_top μ hb htb⟩
        ht.1.le
      linarith
    have := rd_le huv hcL hd hbd
    simp only [zero_mul] at this
    linarith
  · push Not at hx
    have hd0 := density_eq_zero_below μ hx
    have : hazardRate μ u = 0 := by simp [hazardRate, hd0]
    rw [this, zero_mul]
    have := Real.log_le_log hSv hSu
    linarith

/-- (G2) supporting-line inequality from the right endpoint. -/
theorem negLogSurv_G2 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hvb : v < b) :
    -Real.log (survival μ v) - -Real.log (survival μ u) ≤ hazardRate μ v * (v - u) := by
  have hSv := survival_pos_of_lt_top μ hb hvb
  have hhv := hazardRate_nonneg μ v
  -- the case where a support point lies below `u`
  have main : ∀ u', u' ≤ v → (∃ y1 ∈ μ.support, y1 ≤ u') →
      -Real.log (survival μ v) - -Real.log (survival μ u') ≤ hazardRate μ v * (v - u') := by
    intro u' huv' hx
    obtain ⟨y1, hy1, hy1u⟩ := hx
    have hvs : v ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u.trans huv', hvb.le⟩
    have hint : ∀ t ∈ Ioo u' v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb.le
    have hpos : ∀ t ∈ Icc u' v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => -Real.log (survival μ t) - hazardRate μ v * t) (Icc u' v) :=
      (hcS.log hpos).neg.sub (continuousOn_const.mul continuousOn_id)
    have hd : ∀ t ∈ Ioo u' v, HasDerivWithinAt
        (fun t => -Real.log (survival μ t) - hazardRate μ v * t)
        (hazardRate μ t - hazardRate μ v * 1) (Ici t) t := fun t ht =>
      (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans hvb)).sub
        ((hasDerivWithinAt_id t _).const_mul _)
    have hbd : ∀ t ∈ Ioo u' v, hazardRate μ t - hazardRate μ v * 1 ≤ 0 := by
      intro t ht
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hts, cdf_lt_one_of_lt_top μ hb (ht.2.trans hvb)⟩
        ⟨hvs, cdf_lt_one_of_lt_top μ hb hvb⟩ ht.2.le
      linarith
    have := rd_le huv' hcL hd hbd
    simp only [zero_mul] at this
    linarith
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · exact main u huv hx
  push Not at hx
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hx a0 ha0
  have hSu : survival μ u = 1 := survival_eq_one_below μ fun y hy => (hx y hy).le
  have hSa : survival μ a0 = 1 := survival_eq_one_below μ fun y hy => csInf_le hbdd hy
  rcases lt_or_ge v a0 with hva | hva
  · have hSv1 : survival μ v = 1 := survival_eq_one_below μ fun y hy =>
      (hva.trans_le (csInf_le hbdd hy)).le
    rw [hSv1, hSu]; simp only [Real.log_one, neg_zero, sub_self]
    exact mul_nonneg hhv (by linarith)
  · have h := main a0 hva ⟨a0, ha0, le_rfl⟩
    rw [hSa] at h; rw [hSu]
    have : hazardRate μ v * (v - a0) ≤ hazardRate μ v * (v - u) :=
      mul_le_mul_of_nonneg_left (by linarith) hhv
    linarith

end CMDAux


open MeasureTheory Set Filter Topology

namespace CMDAux

theorem integral_exp_geom (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) ^ k * Real.exp (-t) = 1 / (k + 1) := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1))
      ((1 - Real.exp (-x)) ^ k * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have := ((hasDerivAt_neg x).exp).const_sub 1
      simpa using this
    have := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-x)) ^ k * Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.out])
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  have ht : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1)) atTop
      (𝓝 ((1 - 0) ^ (k + 1) / (k + 1))) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((tendsto_const_nhds.sub this).pow (k + 1)).div_const _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht]
  simp

theorem integrableOn_exp_geom (k : ℕ) :
    IntegrableOn (fun t => (1 - Real.exp (-t)) ^ k * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1))
      ((1 - Real.exp (-x)) ^ k * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have := ((hasDerivAt_neg x).exp).const_sub 1
      simpa using this
    have := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-x)) ^ k * Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.out])
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  have ht : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1)) atTop
      (𝓝 ((1 - 0) ^ (k + 1) / (k + 1))) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((tendsto_const_nhds.sub this).pow (k + 1)).div_const _
  exact integrableOn_Ioi_deriv_of_nonneg' hd hpos ht

theorem one_sub_pow_eq_sum (n : ℕ) (t : ℝ) :
    1 - (1 - Real.exp (-t)) ^ n =
      ∑ k ∈ Finset.range n, (1 - Real.exp (-t)) ^ k * Real.exp (-t) := by
  have := geom_sum_mul (1 - Real.exp (-t)) n
  rw [← Finset.sum_mul]
  linarith

theorem integrableOn_one_sub_pow (n : ℕ) :
    IntegrableOn (fun t => 1 - (1 - Real.exp (-t)) ^ n) (Ioi (0 : ℝ)) := by
  simp_rw [one_sub_pow_eq_sum]
  exact integrable_finset_sum _ fun k _ => integrableOn_exp_geom k

theorem integral_one_sub_pow (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ n) = (harmonic n : ℝ) := by
  simp_rw [one_sub_pow_eq_sum]
  rw [integral_finset_sum _ fun k _ => integrableOn_exp_geom k]
  simp_rw [integral_exp_geom]
  simp [harmonic, one_div]

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Probability integral transform for the (left-continuous) survival function. -/
theorem pit {u : ℝ} (hu : 0 ≤ u) : μ {y | survival μ y ≤ u} ≤ ENNReal.ofReal u := by
  set A := {y | survival μ y ≤ u} with hAdef
  have hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A := fun y hy y' h =>
    (survival_antitone μ h).trans hy
  have key : ∀ a : ℕ → ℝ, Antitone a → (∀ k, a k ∈ A) → A ⊆ ⋃ k, Ici (a k) →
      μ A ≤ ENNReal.ofReal u := by
    intro a ha hA hsub
    have hmono : Monotone fun k => Ici (a k) := fun i j hij => Ici_subset_Ici.2 (ha hij)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    calc μ A ≤ μ (⋃ k, Ici (a k)) := measure_mono hsub
      _ ≤ ENNReal.ofReal u := le_of_tendsto' ht fun k => by
          have := hA k
          simp only [hAdef, mem_setOf_eq, survival] at this
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu).2 this
  by_cases hne : A.Nonempty
  · by_cases hbdd : BddBelow A
    · set y0 := sInf A
      by_cases hy0 : y0 ∈ A
      · apply key (fun _ => y0) antitone_const (fun _ => hy0)
        intro y hy; exact mem_iUnion.2 ⟨0, csInf_le hbdd hy⟩
      · apply key (fun k => y0 + 1 / ((k : ℝ) + 1))
        · intro i j hij
          simp only
          have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          linarith
        · intro k
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          obtain ⟨a, haA, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf A < y0 + 1 / ((k : ℝ) + 1) by
            linarith)
          exact hup a haA _ hlt.le
        · intro y hy
          have h1 : y0 ≤ y := csInf_le hbdd hy
          have h2 : y0 < y := lt_of_le_of_ne h1 (fun h => hy0 (h ▸ hy))
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
          exact mem_iUnion.2 ⟨k, by simp only [mem_Ici]; linarith⟩
    · apply key (fun k => -(k : ℝ))
      · intro i j hij; simp only [neg_le_neg_iff]; exact_mod_cast hij
      · intro k
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨a, haA, hlt⟩ := hbdd (-(k : ℝ))
        exact hup a haA _ hlt.le
      · intro y _
        obtain ⟨k, hk⟩ := exists_nat_ge (-y)
        exact mem_iUnion.2 ⟨k, by simp only [mem_Ici]; linarith⟩
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

theorem measurable_survival : Measurable (survival μ) := (survival_antitone μ).measurable

theorem measurable_ell (q : ℝ) : Measurable fun y => Real.log (q / survival μ y) :=
  Real.measurable_log.comp ((measurable_survival μ).const_div q)

theorem tail_ell {q t : ℝ} (hq : 0 < q) :
    μ {y | t < Real.log (q / survival μ y)} ≤ ENNReal.ofReal (q * Real.exp (-t)) := by
  refine le_trans (measure_mono ?_) (pit μ (by positivity))
  intro y hy
  simp only [mem_setOf_eq] at hy ⊢
  have hS0 : 0 ≤ survival μ y := ENNReal.toReal_nonneg
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have hqS : 0 < q / survival μ y := div_pos hq h
    rw [Real.lt_log_iff_exp_lt hqS, lt_div_iff₀ h] at hy
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos t)]
    linarith

theorem prob_exists_mem {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∈ A}).toReal = 1 - (1 - (μ A).toReal) ^ n := by
  have hmeas : MeasurableSet {w : Fin n → ℝ | ∃ i, w i ∈ A} := by
    have : {w : Fin n → ℝ | ∃ i, w i ∈ A} = ⋃ i, (fun w => w i) ⁻¹' A := by ext w; simp
    rw [this]; exact MeasurableSet.iUnion fun i => measurable_pi_apply i hA
  have hc : {w : Fin n → ℝ | ∃ i, w i ∈ A}ᶜ = Set.pi univ fun _ => Aᶜ := by
    ext w; simp
  have h3 : ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∈ A}) = 1 - ∏ _ : Fin n, μ Aᶜ := by
    have := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ) hmeas.compl
    rw [compl_compl, hc, Measure.pi_pi] at this
    exact this
  have h2 : (μ Aᶜ).toReal = 1 - (μ A).toReal := by
    rw [prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  rw [h3, ENNReal.toReal_sub_of_le (by
      calc ∏ _ : Fin n, μ Aᶜ ≤ ∏ _ : Fin n, (1 : ENNReal) :=
            Finset.prod_le_prod' fun _ _ => prob_le_one
        _ = 1 := by simp) ENNReal.one_ne_top,
    ENNReal.toReal_prod]
  simp [h2]

/-- `Y = max(0, max_i ℓ(w_i))` is integrable with `E[Y] ≤ H_n`. -/
theorem expect_Y {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Integrable (fun w : Fin n → ℝ => max 0 (⨆ i, Real.log (q / survival μ (w i))))
        (Measure.pi fun _ : Fin n => μ) ∧
      ∫ w, max 0 (⨆ i, Real.log (q / survival μ (w i))) ∂(Measure.pi fun _ : Fin n => μ) ≤
        (harmonic n : ℝ) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := Measure.pi fun _ : Fin n => μ
  set ℓ := fun y => Real.log (q / survival μ y) with hℓ
  set Y := fun w : Fin n → ℝ => max 0 (⨆ i, ℓ (w i)) with hY
  have hYm : Measurable Y :=
    measurable_const.max (Measurable.iSup fun i => (measurable_ell μ q).comp (measurable_pi_apply i))
  have hY0 : ∀ w, 0 ≤ Y w := fun w => le_max_left _ _
  have hlc := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hY0) hYm.aemeasurable
  -- tail bound
  have htail : ∀ t ∈ Ioi (0 : ℝ), P {w | t < Y w} ≤
      ENNReal.ofReal (1 - (1 - Real.exp (-t)) ^ n) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set B := {y | t < ℓ y}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_ell μ q)
    have hset : {w | t < Y w} = {w | ∃ i, w i ∈ B} := by
      ext w
      simp only [mem_setOf_eq, hY, lt_max_iff, B]
      constructor
      · rintro (h | h)
        · exact absurd h (not_lt.2 ht0.le)
        · exact (lt_ciSup_iff (Finite.bddAbove_range _)).1 h
      · rintro ⟨i, hi⟩
        exact Or.inr (lt_of_lt_of_le hi (le_ciSup (f := fun i => ℓ (w i)) (Finite.bddAbove_range _) i))
    rw [hset]
    have hmB : (μ B).toReal ≤ Real.exp (-t) := by
      have h1 := tail_ell μ (t := t) hq
      have h2 : (μ B).toReal ≤ q * Real.exp (-t) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1 h1
      have h3 : q * Real.exp (-t) ≤ Real.exp (-t) := by
        have := Real.exp_pos (-t); nlinarith
      linarith
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hep := Real.exp_pos (-t)
    have hmB0 : (μ B).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
      have : (1 - Real.exp (-t)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith), prob_exists_mem μ hB]
    have : (1 - Real.exp (-t)) ^ n ≤ (1 - (μ B).toReal) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    linarith
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - (1 - Real.exp (-t)) ^ n := by
    intro t ht
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.out])
    have hep := Real.exp_pos (-t)
    have : (1 - Real.exp (-t)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hbound : ∫⁻ w, ENNReal.ofReal (Y w) ∂P ≤ ENNReal.ofReal (harmonic n : ℝ) := by
    rw [hlc, ← integral_one_sub_pow n,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_one_sub_pow n)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))]
    exact setLIntegral_mono (by fun_prop) htail
  have hint : Integrable Y P := by
    refine ⟨hYm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hY0)]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hY0) hYm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by exact_mod_cast (harmonic_pos hn.ne').le) hbound

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

/-- Winner event with a common threshold `x` on the virtual values. -/
def winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {w | w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i) ∧
    (∀ j, w j ∈ vvDomain (laws j) → virtualValue (laws j) (w j) ≤ virtualValue (laws i) (w i)) ∧
    (∀ j, j < i → w j ∈ vvDomain (laws j) →
      virtualValue (laws j) (w j) < virtualValue (laws i) (w i))}

/-- Some agent has a real virtual value at least `x`. -/
def anySet (laws : Fin n → Measure ℝ) (x : ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ i, w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i)}

theorem measurableSet_anySet (laws : Fin n → Measure ℝ) (x : ℝ) :
    MeasurableSet (anySet laws x) := by
  have : anySet laws x = ⋃ i, ({w : Fin n → ℝ | w i ∈ vvDomain (laws i)} ∩
      {w | x ≤ virtualValue (laws i) (w i)}) := by
    ext w; simp [anySet]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    ((measurable_pi_apply i) (measurableSet_vvDomain _)).inter
      (measurableSet_le measurable_const ((measurable_virtualValue _).comp (measurable_pi_apply i)))

theorem winSet_disjoint (laws : Fin n → Measure ℝ) (x : ℝ) {i k : Fin n} (hik : i ≠ k) :
    Disjoint (winSet laws x i) (winSet laws x k) := by
  rw [Set.disjoint_left]
  rintro w ⟨hi1, _, hi3, hi4⟩ ⟨hk1, _, hk3, hk4⟩
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem iUnion_winSet (laws : Fin n → Measure ℝ) (x : ℝ) :
    ⋃ i, winSet laws x i = anySet laws x := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, h1, h2, _⟩; exact ⟨i, h1, h2⟩
  · rintro ⟨i0, h1, h2⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j => w j ∈ vvDomain (laws j)
    have hS : S.Nonempty := ⟨i0, by simp [S, h1]⟩
    let φ : Fin n → ℝ := fun j => virtualValue (laws j) (w j)
    let mx := S.sup' hS φ
    let T : Finset (Fin n) := S.filter fun j => φ j = mx
    have hT : T.Nonempty := by
      obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS φ
      exact ⟨j, by simp [T, hj, hjm, mx]⟩
    let i := T.min' hT
    have hiT : i ∈ T := Finset.min'_mem T hT
    have hiS : i ∈ S := (Finset.mem_filter.1 hiT).1
    have hiφ : φ i = mx := (Finset.mem_filter.1 hiT).2
    have hiD : w i ∈ vvDomain (laws i) := (Finset.mem_filter.1 hiS).2
    have hle : ∀ j, w j ∈ vvDomain (laws j) → φ j ≤ φ i := by
      intro j hj
      rw [hiφ]
      exact Finset.le_sup' φ (by simp [S, hj])
    refine ⟨i, hiD, ?_, hle, ?_⟩
    · have := hle i0 h1; exact le_trans h2 this
    · intro j hji hj
      rcases (hle j hj).lt_or_eq with h | h
      · exact h
      · exfalso
        have hjT : j ∈ T := by simp [T, S, hj, h, hiφ]
        have := Finset.min'_le T j hjT
        exact absurd hji (not_lt.2 this)

theorem measurableSet_winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) :
    MeasurableSet (winSet laws x i) := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : winSet laws x i =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | x ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [winSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))

theorem sum_winSet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (x : ℝ) :
    ∑ i, (P (winSet laws x i)).toReal = (P (anySet laws x)).toReal := by
  rw [← iUnion_winSet, measure_iUnion (fun i k hik => winSet_disjoint laws x hik)
    (measurableSet_winSet laws x), ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),
    tsum_fintype]

/-- Principal's utility for identical reward profiles. -/
theorem utility_identical {m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (hγ : ∀ i, gamma I i = γ)
    (t : Fin m → ℝ) :
    principalUtility I t = (∑ j, γ j - ∑ j, t j * γ j) *
      ∑ i, ((Measure.pi fun j => contribLaw I j)
        (winSet (contribLaw I) (∑ j, γ j - ∑ j, t j * γ j) i)).toReal := by
  set r := ∑ j, γ j
  set s := ∑ j, t j * γ j
  have hrew : ∀ i, reward I i = r := fun i => by simp [reward, hγ, r]
  have hpay : ∀ i, payment I t i = s := fun i => by simp [payment, hγ, s]
  have hshare : ∀ i, principalShare I t i = r - s := fun i => by
    simp only [principalShare, hγ, r, s, sub_mul, one_mul, Finset.sum_sub_distrib]
  -- part (i)
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hint := integral_pi_negShift I.G (payment I t)
    (fun v => ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) v i)
  have hcp : ∀ c, contractedProfile I t c = fun j => payment I t j - c j := fun c => rfl
  simp only [hcp]
  rw [← hint, show (Measure.pi fun j => (I.G j).map fun c => payment I t j - c) =
    Measure.pi (contractedLaw I t) from rfl]
  have hind : ∀ i, (fun v => vwmAlloc (contractedLaw I t) v i) =
      Set.indicator {w | vwmWins (contractedLaw I t) w i} (1 : (Fin n → ℝ) → ℝ) := by
    intro i; funext v
    simp only [vwmAlloc, Set.indicator]
    rfl
  rw [integral_finsetSum]
  swap
  · intro i _
    apply Integrable.const_mul
    rw [hind i]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_vwmWins _ i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hind i, integral_indicator_one (measurableSet_vwmWins _ i), hshare]
  congr 1
  -- translate the product law
  have hlaw : contractedLaw I t = fun j => (contribLaw I j).map fun w => w + (s - r) := by
    funext j; rw [contractedLaw_eq_map, hpay, hrew]
  have hpi : Measure.pi (contractedLaw I t) =
      (Measure.pi fun j => contribLaw I j).map fun w j => w j + (s - r) := by
    rw [hlaw]
    exact (Measure.pi_map_pi (f := fun _ w => w + (s - r)) (fun j => by fun_prop)).symm
  rw [hpi, Measure.real, Measure.map_apply (by fun_prop) (measurableSet_vwmWins _ i)]
  congr 2
  ext w
  simp only [mem_preimage, mem_setOf_eq, vwmWins, winSet, hlaw, mem_vvDomain_map_add,
    virtualValue_map_add, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem contribLaw_Ioi {n m : ℕ} (I : Instance n m) (i : Fin n) :
    contribLaw I i (Ioi (reward I i)) = 0 := by
  unfold contribLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono_null _ (I.G_nonneg i)
  intro c hc
  simp only [mem_preimage, mem_Ioi] at hc
  simp only [mem_Iio]; linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n m : ℕ}

theorem vwmWins_unique (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) {i k : Fin n}
    (hi : vwmWins laws v i) (hk : vwmWins laws v k) : i = k := by
  by_contra hik
  obtain ⟨hi1, _, hi3, hi4⟩ := hi
  obtain ⟨hk1, _, hk3, hk4⟩ := hk
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem principalShare_eq (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    principalShare I t i = reward I i - payment I t i := by
  simp only [principalShare, reward, payment, sub_mul, one_mul, Finset.sum_sub_distrib]

theorem ae_costs_nonneg (I : Instance n m) :
    ∀ᵐ c ∂(Measure.pi I.G), ∀ i, 0 ≤ c i := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(I.G i), 0 ≤ x := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
    rw [e]; exact I.G_nonneg i
  exact (measurePreserving_eval I.G i).quasiMeasurePreserving.ae h

theorem measurable_vwmAlloc (laws : Fin n → Measure ℝ) (i : Fin n) :
    Measurable fun v => vwmAlloc laws v i := by
  classical
  have : (fun v => vwmAlloc laws v i) = fun v => if vwmWins laws v i then (1 : ℝ) else 0 := by
    funext v; simp only [vwmAlloc]
  rw [this]
  exact Measurable.ite (measurableSet_vwmWins laws i) measurable_const measurable_const

theorem measurable_sbInt (μ : Measure ℝ) :
    Measurable fun w : Fin n → ℝ => max (⨆ i, virtualValue μ (w i)) 0 :=
  (Measurable.iSup fun i => (measurable_virtualValue μ).comp (measurable_pi_apply i)).max
    measurable_const

theorem measurable_fbInt :
    Measurable fun w : Fin n → ℝ => max (⨆ i, w i) 0 :=
  (Measurable.iSup fun i => measurable_pi_apply i).max measurable_const

/-- The second-best benchmark as an integral over costs. -/
theorem secondBest_eq_cost (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) (f : (Fin n → ℝ) → ℝ) :
    ∫ w, f w ∂(Measure.pi fun _ : Fin n => μ) = ∫ c, f (fun j => r - c j) ∂(Measure.pi I.G) := by
  have hpi : (Measure.pi fun _ : Fin n => μ) = Measure.pi fun j => (I.G j).map fun c => r - c := by
    congr 1; funext j; rw [← hF j]; simp only [contribLaw, hrew]
  rw [hpi]
  exact integral_pi_negShift I.G (fun _ => r) f

/-- `U(t) ≤ U_sb` for every `t`, when all agents share the reward `r` and the law `μ`. -/
theorem utility_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) : principalUtility I t ≤ secondBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlaw : ∀ i, contractedLaw I t i = μ.map fun w => w + (payment I t i - r) := by
    intro i; rw [contractedLaw_eq_map, hF, hrew]
  unfold secondBest
  rw [secondBest_eq_cost I μ r hrew hF]
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hrew] at this
  apply integral_mono_ae
  · apply integrable_finset_sum
    intro i _
    apply Integrable.const_mul
    apply Integrable.of_bound (C := 1)
    · exact ((measurable_vwmAlloc _ i).comp
        (show Measurable fun c : Fin n → ℝ => contractedProfile I t c by
          unfold contractedProfile; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ?_
      classical
      simp only [Function.comp, vwmAlloc]
      split_ifs <;> simp
  · apply Integrable.of_bound (C := max r 0)
    · exact (measurable_sbInt μ |>.comp (by fun_prop :
        Measurable fun c : Fin n → ℝ => fun j => r - c j)).aestronglyMeasurable
    · filter_upwards [ae_costs_nonneg I] with c hc
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le_max_right
      apply ciSup_le
      intro i
      have := virtualValue_le μ (r - c i)
      linarith [hc i]
  · refine Eventually.of_forall fun c => ?_
    classical
    show ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) (contractedProfile I t c) i ≤
      max (⨆ i, virtualValue μ (r - c i)) 0
    by_cases h : ∃ i, vwmWins (contractedLaw I t) (contractedProfile I t c) i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp only [vwmAlloc, if_pos hi, mul_one, principalShare_eq, hrew]
        obtain ⟨h1, h2, _, _⟩ := hi
        rw [hlaw i, virtualValue_map_add] at h2
        simp only [contractedProfile] at h2
        have h3 : r - payment I t i ≤ virtualValue μ (r - c i) := by
          have e : payment I t i - c i - (payment I t i - r) = r - c i := by ring
          rw [e] at h2; linarith
        calc r - payment I t i ≤ virtualValue μ (r - c i) := h3
          _ ≤ ⨆ j, virtualValue μ (r - c j) :=
            le_ciSup (Finite.bddAbove_range fun j => virtualValue μ (r - c j)) i
          _ ≤ _ := le_max_left _ _
      · intro k _ hki
        have : ¬ vwmWins (contractedLaw I t) (contractedProfile I t c) k := fun hk =>
          hki (vwmWins_unique _ _ hk hi)
        simp [vwmAlloc, this]
      · simp
    · push Not at h
      have : ∀ i, vwmAlloc (contractedLaw I t) (contractedProfile I t c) i = 0 := fun i => by
        simp [vwmAlloc, h i]
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact le_max_right _ _

/-- `U_sb ≤ U_fb`. -/
theorem secondBest_le_firstBest (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hn : 0 < n) (hμr : μ (Ioi r) = 0) : secondBest μ n ≤ firstBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => μ), ∀ i, w i ≤ r := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂μ, x ≤ r := by
      rw [ae_iff]
      have e : {a : ℝ | ¬ a ≤ r} = Ioi r := by ext a; simp
      rw [e]; exact hμr
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  unfold secondBest firstBest
  apply integral_mono_ae
  · apply Integrable.of_bound (C := max r 0) (measurable_sbInt μ).aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le_max_right
    exact ciSup_le fun i => (virtualValue_le μ (w i)).trans (hw i)
  · apply Integrable.of_bound (C := max r 0) measurable_fbInt.aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right _ (ciSup_le hw)
  · refine Eventually.of_forall fun w => max_le_max_right _ ?_
    exact ciSup_mono (Finite.bddAbove_range _) fun i => virtualValue_le μ (w i)

/-- `U* ≤ U_sb`, and `U(t) ≤ U*` for every contract `t`. -/
theorem optimalPayoff_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) :
    optimalPayoff I ≤ secondBest μ n := by
  refine csSup_le ?_ ?_
  · exact ⟨principalUtility I 0, 0, fun _ => le_rfl, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  exact utility_le_secondBest I μ r hn hrew hF t

theorem utility_le_optimalPayoff (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) (ht : IsContract t) : principalUtility I t ≤ optimalPayoff I :=
  le_csSup ⟨secondBest μ n, by rintro _ ⟨s, _, rfl⟩; exact utility_le_secondBest I μ r hn hrew hF s⟩
    ⟨t, ht, rfl⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem ell_eq {q y : ℝ} (hq : 0 < q) (hS : 0 < survival μ y) :
    Real.log (q / survival μ y) = Real.log q + -Real.log (survival μ y) := by
  rw [Real.log_div hq.ne' hS.ne']; ring

theorem survival_zero_ge (hμ : Assumption23 μ) : 1 - cdf μ 0 ≤ survival μ 0 := by
  unfold survival
  rw [cdf_eq_real, Measure.real, ← ENNReal.toReal_one]
  rw [← ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ← prob_compl_eq_one_sub measurableSet_Iic,
    compl_Iic]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Ioi_subset_Ici_self)

/-- The core inequality behind Lemmas C.15–C.16: `(1 − F(0)) e^{−δ H_n} ≤ Pr[w ≥ δ U_fb]`. -/
theorem c15_fb (hμ : Assumption23 μ) (hmhr : IsMHR μ) {r : ℝ} (hμr : μ (Ioi r) = 0)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    (1 - cdf μ 0) * Real.exp (-(δ * (harmonic n : ℝ))) ≤ survival μ (δ * firstBest μ n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set q := 1 - cdf μ 0 with hqdef
  have hq : 0 < q := by have := hμ.nondegenerate; linarith
  have hq1 : q ≤ 1 := by have := cdf_nonneg μ 0; linarith
  set S := survival μ with hSdef
  have hS0 : q ≤ S 0 := survival_zero_ge μ hμ
  have hS0pos : 0 < S 0 := lt_of_lt_of_le hq hS0
  set ℓ := fun y => Real.log (q / S y) with hℓ
  have hℓ0 : ℓ 0 ≤ 0 := by
    simp only [hℓ]
    exact Real.log_nonpos (div_nonneg hq.le hS0pos.le) ((div_le_one hS0pos).2 hS0)
  have hℓlow : ∀ y, Real.log q ≤ ℓ y := by
    intro y
    simp only [hℓ]
    have hSy0 : 0 ≤ S y := ENNReal.toReal_nonneg
    rcases hSy0.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]; exact Real.log_nonpos hq.le hq1
    · apply Real.log_le_log hq
      rw [le_div_iff₀ h]
      have := survival_le_one μ y
      nlinarith
  obtain ⟨b, hb, hub, hb1, hb0⟩ := exists_top μ hμ hμr
  have hμb : μ (Ioi b) = 0 := measure_Ioi_eq_zero_of_upper μ hub
  set P := Measure.pi fun _ : Fin n => μ
  set W := fun w : Fin n → ℝ => max (⨆ i, w i) 0 with hW
  set M := firstBest μ n with hM
  have hMW : M = ∫ w, W w ∂P := rfl
  -- almost sure facts
  have hae_b : ∀ᵐ w ∂P, ∀ i, w i ≤ b := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂μ, x ≤ b := by
      rw [ae_iff]
      have e : {a : ℝ | ¬ a ≤ b} = Ioi b := by ext a; simp
      rw [e]; exact hμb
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  have hae_S : ∀ᵐ w ∂P, ∀ i, 0 < S (w i) := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂μ, 0 < S x := by
      rw [ae_iff]
      have e : {a : ℝ | ¬ 0 < S a} = {a | S a ≤ 0} := by ext a; simp
      rw [e]
      exact le_antisymm (by simpa using pit μ (le_refl (0 : ℝ))) bot_le
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  have hWcases : ∀ w, W w = 0 ∨ ∃ j, W w = w j := by
    intro w
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := w)
    simp only [hW]
    rcases le_total (⨆ i, w i) 0 with h | h
    · left; exact max_eq_right h
    · right; exact ⟨j, by rw [max_eq_left h, hj]⟩
  have hW0 : ∀ w, 0 ≤ W w := fun w => le_max_right _ _
  have hWb : ∀ᵐ w ∂P, W w ≤ b := by
    filter_upwards [hae_b] with w hw
    exact max_le (ciSup_le hw) hb0.le
  have hWS : ∀ᵐ w ∂P, 0 < S (W w) := by
    filter_upwards [hae_S] with w hw
    rcases hWcases w with h | ⟨j, h⟩
    · rw [h]; exact hS0pos
    · rw [h]; exact hw j
  have hWm : Measurable W := measurable_fbInt
  have hWint : Integrable W P := by
    apply Integrable.of_bound hWm.aestronglyMeasurable b
    filter_upwards [hWb] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 w)]; exact hw
  have hM0 : 0 ≤ M := integral_nonneg hW0
  have hMb : M ≤ b := by
    have := integral_mono_ae hWint (integrable_const b) hWb
    rw [hMW]; simpa using this
  -- integrability of `ℓ ∘ W`
  obtain ⟨hYint, hYle⟩ := expect_Y μ hn hq hq1
  set Y := fun w : Fin n → ℝ => max 0 (⨆ i, Real.log (q / survival μ (w i))) with hY
  have hℓY : ∀ w, ℓ (W w) ≤ Y w := by
    intro w
    rcases hWcases w with h | ⟨j, h⟩
    · rw [h]; exact hℓ0.trans (le_max_left _ _)
    · rw [h]
      exact (le_ciSup (f := fun i => Real.log (q / survival μ (w i))) (Finite.bddAbove_range _) j).trans
        (le_max_right _ _)
  have hℓm : Measurable fun w => ℓ (W w) := (measurable_ell μ q).comp hWm
  have hℓint : Integrable (fun w => ℓ (W w)) P := by
    refine Integrable.mono' (hYint.add (integrable_const |Real.log q|)) hℓm.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hℓlow (W w)
    have h2 := hℓY w
    have h3 := neg_abs_le (Real.log q)
    have h4 : 0 ≤ Y w := le_max_left _ _
    have h5 := abs_nonneg (Real.log q)
    constructor <;> simp only [Pi.add_apply] <;> linarith
  have hEℓ : ∫ w, ℓ (W w) ∂P ≤ (harmonic n : ℝ) :=
    (integral_mono hℓint hYint hℓY).trans hYle
  -- positivity of `S` at `M`
  have hSM : 0 < S M := by
    rcases hMb.lt_or_eq with h | h
    · exact survival_pos_of_lt_top μ hb h
    · -- `W = b` almost surely
      have hint0 : ∫ w, (b - W w) ∂P = 0 := by
        rw [integral_sub (integrable_const b) hWint, ← hMW, h]; simp
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hWb] with w hw; simp only [Pi.zero_apply, Pi.sub_apply]; linarith)
        ((integrable_const b).sub hWint)).1 hint0
      obtain ⟨w, hw1, hw2⟩ := (hae0.and hWS).exists
      simp only [Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hw1
      rw [h, hw1]; exact hw2
  -- Jensen: `ℓ(M) ≤ E ℓ(W)`
  have hJ : ℓ M ≤ ∫ w, ℓ (W w) ∂P := by
    rcases hMb.lt_or_eq with hMb' | hMb'
    · set D := hazardRate μ M
      have hline : ∀ᵐ w ∂P, ℓ M + D * (W w - M) ≤ ℓ (W w) := by
        filter_upwards [hWb, hWS] with w hwb hws
        simp only [hℓ]
        rw [ell_eq μ hq hSM, ell_eq μ hq hws]
        rcases le_total M (W w) with hle | hle
        · have := negLogSurv_G1 μ hμ hmhr hb hle hMb' hwb hws
          linarith
        · have := negLogSurv_G2 μ hμ hmhr hb hle hMb'
          nlinarith
      have h2 : Integrable (fun w => D * (W w - M)) P := by
        exact (hWint.sub (integrable_const M)).const_mul D
      have hlin : Integrable (fun w => ℓ M + D * (W w - M)) P := by
        exact (integrable_const (ℓ M)).add h2
      have hsub : Integrable (fun w => W w - M) P := by exact hWint.sub (integrable_const M)
      have hcalc : ∫ w, (ℓ M + D * (W w - M)) ∂P = ℓ M := by
        rw [integral_add (integrable_const (ℓ M)) h2, integral_const_mul,
          integral_sub hWint (integrable_const M), ← hMW]
        simp
      have := integral_mono_ae hlin hℓint hline
      rwa [hcalc] at this
    · have hint0 : ∫ w, (b - W w) ∂P = 0 := by
        rw [integral_sub (integrable_const b) hWint, ← hMW, hMb']; simp
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hWb] with w hw; simp only [Pi.zero_apply, Pi.sub_apply]; linarith)
        ((integrable_const b).sub hWint)).1 hint0
      have : (fun w => ℓ (W w)) =ᵐ[P] fun _ => ℓ M := by
        filter_upwards [hae0] with w hw
        simp only [Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hw
        rw [← hw, hMb']
      rw [integral_congr_ae this]; simp
  -- chord inequality
  set x := δ * M with hx
  have hx0 : 0 ≤ x := mul_nonneg hδ.1 hM0
  have hxM : x ≤ M := by
    have := mul_le_mul_of_nonneg_right hδ.2 hM0; simp only [one_mul] at this; exact this
  have hchord : ℓ x ≤ δ * ℓ M + (1 - δ) * ℓ 0 := by
    rcases hxM.lt_or_eq with hxM' | hxM'
    · have hxb : x < b := hxM'.trans_le hMb
      have hSx : 0 < S x := survival_pos_of_lt_top μ hb hxb
      have hMpos : 0 < M := lt_of_le_of_lt hx0 hxM'
      set D := hazardRate μ x
      have h1 := negLogSurv_G2 μ hμ hmhr hb hx0 hxb
      have h2 := negLogSurv_G1 μ hμ hmhr hb hxM'.le hxb hMb hSM
      simp only [hℓ]
      rw [ell_eq μ hq hSx, ell_eq μ hq hSM, ell_eq μ hq hS0pos]
      simp only [sub_zero] at h1
      -- (M - x)(L x - L 0) ≤ x (L M - L x)
      have key : (M - x) * (-Real.log (S x) - -Real.log (S 0)) ≤
          x * (-Real.log (S M) - -Real.log (S x)) := by
        calc (M - x) * (-Real.log (S x) - -Real.log (S 0)) ≤ (M - x) * (D * x) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = x * (D * (M - x)) := by ring
          _ ≤ x * (-Real.log (S M) - -Real.log (S x)) := mul_le_mul_of_nonneg_left h2 hx0
      have hxd : x = δ * M := hx
      rw [hxd] at key
      have key2 : M * ((-Real.log (S x)) - (δ * -Real.log (S M) + (1 - δ) * -Real.log (S 0))) ≤ 0 := by
        rw [hxd]; nlinarith
      have hle : -Real.log (S x) - (δ * -Real.log (S M) + (1 - δ) * -Real.log (S 0)) ≤ 0 := by
        by_contra hc; push Not at hc
        have := mul_pos hMpos hc; linarith
      have e : δ * (Real.log q + -Real.log (S M)) + (1 - δ) * (Real.log q + -Real.log (S 0)) =
          Real.log q + (δ * -Real.log (S M) + (1 - δ) * -Real.log (S 0)) := by ring
      rw [e]; linarith
    · rcases eq_or_ne M 0 with hM0' | hM0'
      · have : x = 0 := by rw [hx, hM0', mul_zero]
        rw [this, hM0']
        have e : δ * ℓ 0 + (1 - δ) * ℓ 0 = ℓ 0 := by ring
        rw [e]
      · have hδ1 : δ = 1 := by
          have : δ * M = 1 * M := by rw [one_mul]; exact hxM'
          exact mul_right_cancel₀ hM0' this
        rw [hxM', hδ1]; simp
  have hfinal : ℓ x ≤ δ * (harmonic n : ℝ) := by
    have h1 : δ * ℓ M ≤ δ * (harmonic n : ℝ) :=
      mul_le_mul_of_nonneg_left (hJ.trans hEℓ) hδ.1
    have h2 : (1 - δ) * ℓ 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hδ.2]) hℓ0
    linarith
  -- conclude
  have hSx : 0 < S x := by
    rcases hxM.lt_or_eq with h | h
    · exact survival_pos_of_lt_top μ hb (h.trans_le hMb)
    · rw [h]; exact hSM
  simp only [hℓ] at hfinal
  rw [Real.log_le_iff_le_exp (div_pos hq hSx), div_le_iff₀ hSx] at hfinal
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hmhr : IsMHR μ) (r : ℝ) (hr : μ (Ioi r) = 0) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    (1 - cdf μ 0) * Real.exp (-(δ * (harmonic n : ℝ))) ≤ survival μ (δ * firstBest μ n) :=
  CMDAux.c15_fb μ hμ hmhr hr hn hδ
