-- Prove2me | solution 1 for RobustTechReg.lemma_8
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:35:05.463039+00:00
-- url     : https://prove2.me/submissions/92da1858-44b2-44d5-ba60-2acae70a7976

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

namespace T1Counter

/-! ### Technology space `{1, 2, 3}` -/

def L3 : TechSpace where
  carrier := {1, 2, 3}
  isCompact := (Set.toFinite _).isCompact
  nonempty := ⟨1, by simp⟩
  nonneg := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num
  discrete_or_continuous := Or.inl (Set.toFinite _)

instance : DiscreteTopology L3.Lvl := by
  show DiscreteTopology ↥({1, 2, 3} : Set ℝ)
  infer_instance

def a1 : L3.Lvl := ⟨1, by simp [L3]⟩
def a2 : L3.Lvl := ⟨2, by simp [L3]⟩
def a3 : L3.Lvl := ⟨3, by simp [L3]⟩

lemma lvl_cases (x : L3.Lvl) : x = a1 ∨ x = a2 ∨ x = a3 := by
  have hx := x.2
  simp only [L3, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

@[simp] lemma a1_val : (a1 : ℝ) = 1 := rfl
@[simp] lemma a2_val : (a2 : ℝ) = 2 := rfl
@[simp] lemma a3_val : (a3 : ℝ) = 3 := rfl

lemma le_iff_val (x y : L3.Lvl) : x ≤ y ↔ (x : ℝ) ≤ (y : ℝ) := Iff.rfl

lemma val_ge_one (x : L3.Lvl) : (1 : ℝ) ≤ x := by
  rcases lvl_cases x with rfl | rfl | rfl <;> norm_num

lemma le_a3 (x : L3.Lvl) : x ≤ a3 := by
  rw [le_iff_val]; rcases lvl_cases x with rfl | rfl | rfl <;> norm_num

/-! ### Probability space -/

abbrev Ω := ℝ × ℝ

noncomputable def μU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProb_μU : IsProbabilityMeasure μU := by
  constructor
  rw [μU, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

noncomputable def P3 : Measure Ω := μU.prod μU

instance isProb_P3 : IsProbabilityMeasure P3 := by unfold P3; infer_instance

def v3 : StatePayoff where
  good := id
  bad := fun l => -l

lemma hv3 : IsPrincipalPayoff v3 where
  good_strictMono := fun _ _ _ _ h => h
  bad_strictAnti := fun _ _ _ _ h => by dsimp [v3]; linarith
  good_C1 := contDiffOn_id
  bad_C1 := contDiffOn_id.neg
  good_zero := rfl
  bad_zero := by simp [v3]

/-- the technology is harmful almost surely: `θ ≡ 0` -/
noncomputable def M3 : Model Ω where
  P := P3
  isProb := isProb_P3
  θ := fun _ => 0
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inl rfl
  v := v3
  hv := hv3

lemma M3_prior : M3.prior = 0 := by simp [Model.prior, M3]

/-! ### The principal's filtration: the noise coordinate `ω.2` is revealed at level 2 -/

noncomputable def X3 (l : L3.Lvl) (ω : Ω) : Fin 1 → ℝ := fun _ => if (2 : ℝ) ≤ l then ω.2 else 0

lemma X3_meas (l : L3.Lvl) : Measurable (X3 l) := by
  unfold X3
  by_cases h : (2 : ℝ) ≤ l
  · simp only [h, if_true]; exact measurable_pi_lambda _ fun _ => measurable_snd
  · simp only [h, if_false]; exact measurable_const

noncomputable def G3 : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω) where
  seq := fun l => ⨆ l' : L3.Lvl, ⨆ (_ : l' ≤ l), MeasurableSpace.comap (X3 l') inferInstance
  mono' := fun _ _ hij => iSup_mono fun l' => iSup_mono' fun h => ⟨h.trans hij, le_rfl⟩
  le' := fun _ => iSup₂_le fun l' _ => (X3_meas l').comap_le

lemma near_eq (l l' : L3.Lvl) (h1 : l ≤ l') (h2 : (l' : ℝ) < l + 1 / 2) : l' = l := by
  rw [le_iff_val] at h1
  rcases lvl_cases l with rfl | rfl | rfl <;> rcases lvl_cases l' with rfl | rfl | rfl <;>
    first | rfl | (norm_num at h1; done) | (norm_num at h2; done)

lemma G3_rc : IsRightContinuous G3 := by
  intro l
  refine iInf_le_of_le (1 / 2) (iInf_le_of_le (by norm_num) ?_)
  refine iSup₂_le fun l' hl' => ?_
  rw [near_eq l l' hl'.1 hl'.2]

lemma top_le_snd : Filtration.top' G3 ≤ MeasurableSpace.comap Prod.snd inferInstance := by
  refine iSup_le fun l => iSup₂_le fun l' _ => ?_
  have : X3 l' = (fun y : ℝ => (fun _ : Fin 1 => if (2 : ℝ) ≤ l' then y else 0)) ∘ Prod.snd := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  refine Measurable.comap_le ?_
  by_cases h : (2 : ℝ) ≤ l'
  · simp only [h, if_true]; exact measurable_pi_lambda _ fun _ => measurable_id
  · simp only [h, if_false]; exact measurable_const

noncomputable def S3 : Setting M3 L3 where
  G := G3
  G_rc := G3_rc
  signal := ⟨1, X3, X3_meas, fun _ _ => continuous_of_discreteTopology.continuousWithinAt,
    fun _ => rfl⟩
  absCont := by intro h; rw [M3_prior] at h; exact absurd h (lt_irrefl 0)
  adverse := by intro h; rw [M3_prior] at h; exact absurd h (lt_irrefl 0)
  rich := by
    refine ⟨Prod.fst, measurable_fst, ?_, ?_⟩
    · change P3.map Prod.fst = μU
      rw [P3, Measure.map_fst_prod, measure_univ, one_smul]
    · have h1 : MeasurableSpace.comap M3.θ (inferInstance : MeasurableSpace ℝ) = ⊥ :=
        MeasurableSpace.comap_const _
      change Indep _ (MeasurableSpace.comap M3.θ inferInstance ⊔ Filtration.top' G3) M3.P
      rw [h1, bot_sup_eq]
      have hind : IndepFun (fun ω : Ω => id ω.1) (fun ω : Ω => id ω.2) (μU.prod μU) :=
        indepFun_prod measurable_id measurable_id
      exact indep_of_indep_of_le_right hind top_le_snd

/-- the noise event revealed at level 2 -/
def A : Set Ω := {ω | ω.2 < 1 / 2}

lemma A_meas_G (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet[G3 a2] {ω : Ω | ω.2 ∈ B} := by
  have hc : MeasurableSet[MeasurableSpace.comap (X3 a2) inferInstance] {ω : Ω | ω.2 ∈ B} := by
    refine ⟨{f : Fin 1 → ℝ | f 0 ∈ B}, (measurable_pi_apply 0) hB, ?_⟩
    ext ω; simp [X3]
  exact (le_iSup₂ (f := fun l' (_ : l' ≤ a2) => MeasurableSpace.comap (X3 l') inferInstance)
    a2 le_rfl) _ hc

lemma P3_A : P3 A ≠ 0 := by
  have : A = Set.univ ×ˢ Set.Iio (1 / 2 : ℝ) := by ext ω; simp [A]
  rw [this, P3, Measure.prod_prod, measure_univ, one_mul, μU,
    Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]
  norm_num

lemma P3_Ac : P3 Aᶜ ≠ 0 := by
  have : Aᶜ = Set.univ ×ˢ Set.Ici (1 / 2 : ℝ) := by ext ω; simp [A]
  rw [this, P3, Measure.prod_prod, measure_univ, one_mul, μU,
    Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc (1 / 2) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_Icc]
  norm_num

/-! ### Extended-real expectations -/

lemma eExp_mono (X Y : Ω → EReal) (h : ∀ ω, X ω ≤ Y ω) : eExp P3 X ≤ eExp P3 Y := by
  unfold eExp
  have hneg : ∫⁻ ω, (-Y ω).toENNReal ∂P3 ≤ ∫⁻ ω, (-X ω).toENNReal ∂P3 :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h ω))
  have hpos : ∫⁻ ω, (X ω).toENNReal ∂P3 ≤ ∫⁻ ω, (Y ω).toENNReal ∂P3 :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (h ω)
  by_cases hX : ∫⁻ ω, (-X ω).toENNReal ∂P3 = ⊤
  · rw [if_pos hX]; exact bot_le
  · have hY : ¬ ∫⁻ ω, (-Y ω).toENNReal ∂P3 = ⊤ := fun hY => hX (top_le_iff.mp (hY ▸ hneg))
    rw [if_neg hX, if_neg hY]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

lemma eExp_const (c : ℝ) : eExp P3 (fun _ => (c : EReal)) = (c : EReal) := by
  dsimp [eExp]
  have h1 : ∫⁻ _ : Ω, (-(c : EReal)).toENNReal ∂P3 = ENNReal.ofReal (-c) := by
    simp [measure_univ]
  have h2 : ∫⁻ _ : Ω, ENNReal.ofReal c ∂P3 = ENNReal.ofReal c := by
    simp [measure_univ]
  rw [h1, h2, if_neg ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      ← EReal.coe_sub]
  congr 1
  rcases le_total c 0 with hc | hc
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]; ring
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]; ring

lemma eExp_top (X : Ω → EReal) (c : ℝ) (hc : ∀ ω, (c : EReal) ≤ X ω) (B : Set Ω)
    (hB : MeasurableSet B) (hPB : P3 B ≠ 0) (hX : ∀ ω ∈ B, X ω = ⊤) : eExp P3 X = ⊤ := by
  unfold eExp
  have hneg : ∫⁻ ω, (-X ω).toENNReal ∂P3 ≤ ENNReal.ofReal (-c) := by
    calc ∫⁻ ω, (-X ω).toENNReal ∂P3 ≤ ∫⁻ _, ENNReal.ofReal (-c) ∂P3 :=
          lintegral_mono fun ω => by
            rw [← EReal.real_coe_toENNReal]
            exact EReal.toENNReal_le_toENNReal (by
              rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr (hc ω))
      _ = ENNReal.ofReal (-c) := by simp [measure_univ]
  have hne : ∫⁻ ω, (-X ω).toENNReal ∂P3 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hneg
  have hpos : ∫⁻ ω, (X ω).toENNReal ∂P3 = ⊤ := by
    have : (⊤ : ℝ≥0∞) * P3 B ≤ ∫⁻ ω, (X ω).toENNReal ∂P3 := by
      calc (⊤ : ℝ≥0∞) * P3 B = ∫⁻ _ in B, (⊤ : ℝ≥0∞) ∂P3 := by rw [setLIntegral_const]
        _ = ∫⁻ ω in B, (X ω).toENNReal ∂P3 :=
            setLIntegral_congr_fun hB (fun ω hω => by rw [hX ω hω]; rfl)
        _ ≤ ∫⁻ ω, (X ω).toENNReal ∂P3 := setLIntegral_le_lintegral _ _
    rw [ENNReal.top_mul hPB] at this
    exact top_le_iff.mp this
  rw [if_neg hne, hpos, EReal.coe_ennreal_top]
  exact EReal.top_sub (fun h => hne (EReal.coe_ennreal_eq_top_iff.mp h))

lemma eExp_bot (X : Ω → EReal) (B : Set Ω) (hB : MeasurableSet B) (hPB : P3 B ≠ 0)
    (hX : ∀ ω ∈ B, X ω = ⊥) : eExp P3 X = ⊥ := by
  unfold eExp
  have : ∫⁻ ω, (-X ω).toENNReal ∂P3 = ⊤ := by
    have h : (⊤ : ℝ≥0∞) * P3 B ≤ ∫⁻ ω, (-X ω).toENNReal ∂P3 := by
      calc (⊤ : ℝ≥0∞) * P3 B = ∫⁻ _ in B, (⊤ : ℝ≥0∞) ∂P3 := by rw [setLIntegral_const]
        _ = ∫⁻ ω in B, (-X ω).toENNReal ∂P3 :=
            setLIntegral_congr_fun hB (fun ω hω => by rw [hX ω hω]; rfl)
        _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P3 := setLIntegral_le_lintegral _ _
    rw [ENNReal.top_mul hPB] at h
    exact top_le_iff.mp h
  rw [if_pos this]

lemma eExp_le_zero (X : Ω → EReal) (h : ∀ᵐ ω ∂P3, X ω ≤ 0) : eExp P3 X ≤ 0 := by
  unfold eExp
  split_ifs
  · exact bot_le
  · have : ∫⁻ ω, (X ω).toENNReal ∂P3 = 0 := by
      rw [lintegral_congr_ae (h.mono fun ω hω => EReal.toENNReal_of_nonpos hω)]
      simp
    rw [this, EReal.coe_ennreal_zero]
    calc (0 : EReal) - _ ≤ 0 - 0 := EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
      _ = 0 := sub_zero 0

/-! ### Stopping levels and beliefs -/

lemma isStop_iff (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl) :
    IsStopLevel F ℓ ↔ ∀ i, MeasurableSet[F i] {ω | ℓ ω ≤ i} := by
  unfold IsStopLevel IsStoppingTime
  simp only [WithTop.coe_le_coe]

lemma isStop_const (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (c : L3.Lvl) :
    IsStopLevel F (fun _ => c) := by
  rw [isStop_iff]
  intro i
  by_cases hi : c ≤ i
  · have : {ω : Ω | c ≤ i} = Set.univ := by ext; simp [hi]
    rw [this]; exact @MeasurableSet.univ _ (F i)
  · have : {ω : Ω | c ≤ i} = ∅ := by ext; simp [hi]
    rw [this]; exact @MeasurableSet.empty _ (F i)

/-- stop at level 2 on `B`, at level 3 off `B` -/
noncomputable def ℓB (B : Set Ω) : Ω → L3.Lvl := fun ω => by
  classical exact if ω ∈ B then a2 else a3

lemma isStop_ℓB (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (B : Set Ω)
    (hB : MeasurableSet[F a2] B) : IsStopLevel F (ℓB B) := by
  classical
  rw [isStop_iff]
  intro i
  rcases lvl_cases i with rfl | rfl | rfl
  · have : {ω | ℓB B ω ≤ a1} = ∅ := by
      ext ω; simp only [ℓB, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, le_iff_val]
      split_ifs <;> norm_num
    rw [this]; exact @MeasurableSet.empty _ (F a1)
  · have : {ω | ℓB B ω ≤ a2} = B := by
      ext ω; simp only [ℓB, Set.mem_setOf_eq, le_iff_val]
      split_ifs with h <;> simp [h] <;> norm_num
    rw [this]; exact hB
  · have : {ω | ℓB B ω ≤ a3} = Set.univ := by
      ext ω; simp [le_a3]
    rw [this]; exact @MeasurableSet.univ _ (F a3)

lemma stopSigma_le' (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω))
    (ℓ : Ω → L3.Lvl) : stopSigma F ℓ ≤ (inferInstance : MeasurableSpace Ω) :=
  MeasurableSpace.generateFrom_le fun _ hs => Filtration.top'_le F _ hs.1

lemma belief_zero (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl) :
    belief M3 F ℓ = fun _ => 0 := by
  have : IsProbabilityMeasure M3.P := isProb_P3
  exact condExp_const (stopSigma_le' F ℓ) (0 : ℝ)

lemma ind_belief (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl)
    (ω : Ω) (l : ℝ) : M3.v.ind (belief M3 F ℓ ω) l = -l := by
  rw [belief_zero]; simp [StatePayoff.ind, M3, v3]

lemma agentObj_eq (F : Learning S3) (φ : L3.Lvl → Ω → EReal) (ℓ : Ω → L3.Lvl) :
    agentObj S3 F M3.v φ ℓ = eExp P3 (fun ω => ((-(ℓ ω : ℝ) : ℝ) : EReal) - φ (ℓ ω) ω) := by
  unfold agentObj
  simp only [ind_belief]
  rfl

lemma payVal_eq (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl) :
    payVal M3 F M3.v ℓ = ∫ ω, -(ℓ ω : ℝ) ∂P3 := by
  unfold payVal
  simp only [ind_belief]
  rfl

/-! ### The mechanism with an infinite subsidy at level 2 -/

noncomputable def φs : L3.Lvl → Ω → EReal := fun l _ => by
  classical exact if (l : ℝ) = 2 then ⊥ else 0

lemma ui_zero {ι : Type*} :
    UniformIntegrable (fun (_ : ι) (_ : Ω) => (0 : ℝ)) 1 P3 := by
  refine ⟨fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro ε _
    refine ⟨1, one_pos, fun _ _ _ _ => ?_⟩
    simp
  · refine ⟨0, fun _ => ?_⟩
    simp

lemma inPhi_φs : InPhi S3 φs := by
  refine ⟨fun _ => measurable_const, fun _ => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  have htr : (fun ℓ : {ℓ : Ω → L3.Lvl // IsStopLevel S3.G ℓ} =>
      fun ω : Ω => (φs (ℓ.1 ω) ω).toReal) = fun _ _ => (0 : ℝ) := by
    ext ℓ ω; simp only [φs]; split_ifs <;> simp
  rw [htr]
  exact ui_zero

lemma obj_ℓB_top (F : Learning S3) (B : Set Ω) (hB : MeasurableSet B) (hPB : P3 B ≠ 0) :
    agentObj S3 F M3.v φs (ℓB B) = ⊤ := by
  classical
  rw [agentObj_eq]
  refine eExp_top _ (-3) (fun ω => ?_) B hB hPB (fun ω hω => ?_)
  · simp only [ℓB, φs]
    split_ifs with h1 h2 h2
    · simp
    · simp at h2
    · simp at h2
    · simp only [a3_val, sub_zero]; exact le_rfl
  · simp only [ℓB, φs, if_pos hω, a2_val, if_true]
    exact EReal.coe_sub_bot _

lemma no_lstar (F : Learning S3) : ¬ ∃ ℓ, IsLStar S3 F M3.v φs ℓ := by
  classical
  rintro ⟨ℓ, hopt, hlarge⟩
  have hA : MeasurableSet[F.F a2] A := F.finer a2 _ (A_meas_G _ measurableSet_Iio)
  have hAc : MeasurableSet[F.F a2] Aᶜ := by
    have : Aᶜ = {ω : Ω | ω.2 ∈ Set.Ici (1 / 2 : ℝ)} := by ext ω; simp [A]
    rw [this]; exact F.finer a2 _ (A_meas_G _ measurableSet_Ici)
  have hAm : MeasurableSet A := F.F.le a2 _ hA
  have hAcm : MeasurableSet Aᶜ := F.F.le a2 _ hAc
  have hoptB : ∀ B : Set Ω, MeasurableSet[F.F a2] B → MeasurableSet B → P3 B ≠ 0 →
      IsOpt S3 F M3.v φs (ℓB B) := fun B hB hBm hPB =>
    ⟨isStop_ℓB F.F B hB, fun _ _ => by rw [obj_ℓB_top F B hBm hPB]; exact le_top⟩
  have h1 := hlarge _ (hoptB A hA hAm P3_A)
  have h2 := hlarge _ (hoptB Aᶜ hAc hAcm P3_Ac)
  have h3 : ∀ᵐ ω ∂M3.P, ℓ ω = a3 := by
    filter_upwards [h1, h2] with ω hω1 hω2
    refine le_antisymm (le_a3 _) ?_
    by_cases hω : ω ∈ A
    · have : ℓB Aᶜ ω = a3 := by simp [ℓB, hω]
      rw [← this]; exact hω2
    · have : ℓB A ω = a3 := by simp [ℓB, hω]
      rw [← this]; exact hω1
  have hle : agentObj S3 F M3.v φs ℓ ≤ 0 := by
    rw [agentObj_eq]
    refine eExp_le_zero _ (h3.mono fun ω hω => ?_)
    rw [hω]
    simp only [φs, a3_val]
    norm_num
  have hge := hopt.2 _ (isStop_ℓB F.F A hA)
  rw [obj_ℓB_top F A hAm P3_A] at hge
  exact absurd (hge.trans hle) (by simp)

lemma worstL_φs : (0 : EReal) ≤ worstL S3 M3.v φs := by
  refine le_iInf fun F => ?_
  unfold outcome
  rw [if_neg (no_lstar F)]
  exact le_rfl

/-! ### The sandbox at level 1 -/

noncomputable def sbx : L3.Lvl → Ω → EReal := sandbox (fun _ : Ω => a1)

lemma inPhi_sbx : InPhi S3 sbx := by
  refine ⟨fun _ => measurable_const, fun _ => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  have htr : (fun ℓ : {ℓ : Ω → L3.Lvl // IsStopLevel S3.G ℓ} =>
      fun ω : Ω => (sbx (ℓ.1 ω) ω).toReal) = fun _ _ => (0 : ℝ) := by
    ext ℓ ω; simp only [sbx, sandbox]; split_ifs <;> simp
  rw [htr]
  exact ui_zero

lemma le_a1_iff (x : L3.Lvl) : x ≤ a1 ↔ x = a1 := by
  constructor
  · intro h; rw [le_iff_val] at h
    rcases lvl_cases x with rfl | rfl | rfl
    · rfl
    · norm_num at h
    · norm_num at h
  · rintro rfl; exact le_rfl

lemma measurable_le_a1 (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl)
    (hℓ : IsStopLevel F ℓ) : MeasurableSet {ω | ℓ ω ≤ a1} :=
  F.le a1 _ ((isStop_iff F ℓ).mp hℓ a1)

lemma obj_sbx_a1 (F : Learning S3) : agentObj S3 F M3.v sbx (fun _ => a1) = ((-1 : ℝ) : EReal) := by
  rw [agentObj_eq]
  have : (fun ω : Ω => ((-((fun _ : Ω => a1) ω : ℝ) : ℝ) : EReal) - sbx ((fun _ : Ω => a1) ω) ω) =
      fun _ => ((-1 : ℝ) : EReal) := by
    ext ω; simp [sbx, sandbox]
  rw [this, eExp_const]

lemma lstar_sbx_a1 (F : Learning S3) : IsLStar S3 F M3.v sbx (fun _ => a1) := by
  refine ⟨⟨isStop_const _ _, fun ℓ' hℓ' => ?_⟩, fun ℓ' hℓ' => ?_⟩
  · rw [obj_sbx_a1, agentObj_eq]
    calc eExp P3 (fun ω => ((-(ℓ' ω : ℝ) : ℝ) : EReal) - sbx (ℓ' ω) ω)
        ≤ eExp P3 (fun _ => ((-1 : ℝ) : EReal)) := eExp_mono _ _ fun ω => by
          by_cases h : ℓ' ω ≤ a1
          · rw [(le_a1_iff _).mp h]; simp [sbx, sandbox]
          · simp only [sbx, sandbox, if_neg h]
            rw [EReal.sub_top]; exact bot_le
      _ = _ := eExp_const _
  · rw [ae_iff]
    by_contra hne
    have hbot : agentObj S3 F M3.v sbx ℓ' = ⊥ := by
      rw [agentObj_eq]
      refine eExp_bot _ _ (measurable_le_a1 F.F ℓ' hℓ'.1).compl hne (fun ω hω => ?_)
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hω
      simp only [sbx, sandbox, if_neg hω]
      exact EReal.sub_top _
    have := hℓ'.2 _ (isStop_const F.F a1)
    rw [hbot, obj_sbx_a1] at this
    exact absurd this (not_le.mpr (EReal.bot_lt_coe _))

lemma outcome_sbx : outcome S3 ⟨G3, G3_rc, fun _ => le_rfl⟩ M3.v sbx = -1 := by
  set F : Learning S3 := ⟨G3, G3_rc, fun _ => le_rfl⟩
  have hex : ∃ ℓ, IsLStar S3 F M3.v sbx ℓ := ⟨_, lstar_sbx_a1 F⟩
  unfold outcome
  rw [if_pos hex]
  have hspec : IsLStar S3 F M3.v sbx (lstar S3 F M3.v sbx) := by
    unfold lstar; rw [dif_pos hex]; exact hex.choose_spec
  have hae : ∀ᵐ ω ∂P3, lstar S3 F M3.v sbx ω = a1 := by
    filter_upwards [(lstar_sbx_a1 F).2 _ hspec.1] with ω hω
    exact (le_a1_iff _).mp hω
  rw [payVal_eq, integral_congr_ae (hae.mono fun ω hω => by
    show -(lstar S3 F M3.v sbx ω : ℝ) = (fun _ => (-1 : ℝ)) ω; rw [hω]; simp)]
  simp

lemma worstL_sbx : worstL S3 M3.v sbx ≤ ((-1 : ℝ) : EReal) := by
  refine (iInf_le _ (⟨G3, G3_rc, fun _ => le_rfl⟩ : Learning S3)).trans ?_
  rw [outcome_sbx]

/-! ### `ℓ̄ ≡ 1` solves the direct experimentation problem -/

lemma val_meas (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl)
    (hℓ : IsStopLevel F ℓ) : Measurable fun ω => (ℓ ω : ℝ) := by
  classical
  have hs := (isStop_iff F ℓ).mp hℓ
  have h1 : MeasurableSet {ω | ℓ ω ≤ a1} := F.le a1 _ (hs a1)
  have h2 : MeasurableSet {ω | ℓ ω ≤ a2} := F.le a2 _ (hs a2)
  have heq : (fun ω => (ℓ ω : ℝ)) = fun ω =>
      3 - Set.indicator {ω | ℓ ω ≤ a2} (fun _ => (1 : ℝ)) ω -
        Set.indicator {ω | ℓ ω ≤ a1} (fun _ => (1 : ℝ)) ω := by
    ext ω
    rcases lvl_cases (ℓ ω) with h | h | h <;>
      simp [Set.indicator, h, le_iff_val] <;> norm_num
  rw [heq]
  exact (measurable_const.sub (measurable_const.indicator h2)).sub
    (measurable_const.indicator h1)

lemma val_int (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl)
    (hℓ : IsStopLevel F ℓ) : Integrable (fun ω => (ℓ ω : ℝ)) P3 := by
  refine Integrable.of_bound (val_meas F ℓ hℓ).aestronglyMeasurable 3 (ae_of_all _ fun ω => ?_)
  rcases lvl_cases (ℓ ω) with h | h | h <;> simp [h] <;> norm_num

lemma payVal_le (ℓ : Ω → L3.Lvl) (hℓ : IsStopLevel G3 ℓ) :
    payVal M3 G3 M3.v ℓ ≤ -1 := by
  rw [payVal_eq]
  calc ∫ ω, -(ℓ ω : ℝ) ∂P3 ≤ ∫ _, (-1 : ℝ) ∂P3 :=
        integral_mono (val_int G3 ℓ hℓ).neg (integrable_const _)
          (fun ω => neg_le_neg (val_ge_one _))
    _ = -1 := by simp

lemma payVal_a1 : payVal M3 G3 M3.v (fun _ => a1) = -1 := by
  rw [payVal_eq]; simp

lemma isLBar3 : IsLBar S3 (fun _ => a1) := by
  refine ⟨⟨isStop_const _ _, fun ℓ' hℓ' => ?_⟩, fun ℓ' hℓ' => ?_⟩
  · change payVal M3 G3 M3.v ℓ' ≤ payVal M3 G3 M3.v (fun _ => a1)
    rw [payVal_a1]; exact payVal_le ℓ' hℓ'
  · have hge : -1 ≤ payVal M3 G3 M3.v ℓ' := by
      rw [← payVal_a1]; exact hℓ'.2 _ (isStop_const _ _)
    rw [payVal_eq, integral_neg] at hge
    have hint := val_int G3 ℓ' hℓ'.1
    have hnn : 0 ≤ fun ω => (ℓ' ω : ℝ) - 1 := fun ω => sub_nonneg.mpr (val_ge_one _)
    have hzero : ∫ ω, ((ℓ' ω : ℝ) - 1) ∂P3 = 0 := by
      refine le_antisymm ?_ (integral_nonneg hnn)
      rw [integral_sub hint (integrable_const _)]
      simp only [integral_const, measure_univ, Measure.real, ENNReal.toReal_one, one_smul]
      linarith
    have := (integral_eq_zero_iff_of_nonneg hnn (hint.sub (integrable_const _))).mp hzero
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply, sub_eq_zero] at hω
    rw [le_iff_val, hω]; simp


/-! ### `φs` is dually robust in the (v1) sense of `SolvesD`: no largest solution for any `U` -/

lemma eExp_congr_ae (P : Measure Ω) {X Y : Ω → EReal} (h : X =ᵐ[P] Y) : eExp P X = eExp P Y := by
  unfold eExp
  have h1 : ∫⁻ ω, (-X ω).toENNReal ∂P = ∫⁻ ω, (-Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (X ω).toENNReal ∂P = ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [h1, h2]

lemma ind_belief_u (F : Filtration L3.Lvl (inferInstance : MeasurableSpace Ω)) (ℓ : Ω → L3.Lvl)
    (u : StatePayoff) (ω : Ω) (l : ℝ) : u.ind (belief M3 F ℓ ω) l = u.bad l := by
  rw [belief_zero]; simp [StatePayoff.ind]

lemma agentObj_eq_u (F : Learning S3) (u : StatePayoff) (φ : L3.Lvl → Ω → EReal) (ℓ : Ω → L3.Lvl) :
    agentObj S3 F u φ ℓ = eExp P3 (fun ω => ((u.bad (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω) := by
  unfold agentObj
  simp only [ind_belief_u]
  rfl

lemma bad_ge (g : ℝ → ℝ) (hg : StrictMono g) (x : L3.Lvl) : g (-3) ≤ (M3.v.comp g).bad x := by
  simp only [StatePayoff.comp, Function.comp, M3, v3]
  exact hg.monotone (by linarith [show (x : ℝ) ≤ 3 from (le_iff_val _ _).1 (le_a3 x), a3_val])

lemma obj_ℓB_top_u (F : Learning S3) (g : ℝ → ℝ) (hg : StrictMono g) (B : Set Ω)
    (hB : MeasurableSet B) (hPB : P3 B ≠ 0) :
    agentObj S3 F (M3.v.comp g) φs (ℓB B) = ⊤ := by
  classical
  rw [agentObj_eq_u]
  refine eExp_top _ (g (-3)) (fun ω => ?_) B hB hPB (fun ω hω => ?_)
  · have hb := bad_ge g hg (ℓB B ω)
    simp only [φs]
    split_ifs with h1
    · simp
    · rw [sub_zero]; exact EReal.coe_le_coe_iff.mpr hb
  · simp only [ℓB, φs, if_pos hω, a2_val, if_true]
    exact EReal.coe_sub_bot _

lemma no_lstar_u (F : Learning S3) (u : StatePayoff) (hu : u ∈ AgentPrefs M3.v) :
    ¬ ∃ ℓ, IsLStar S3 F u φs ℓ := by
  classical
  obtain ⟨g, hg, _, rfl⟩ := hu
  rintro ⟨ℓ, hopt, hlarge⟩
  have hA : MeasurableSet[F.F a2] A := F.finer a2 _ (A_meas_G _ measurableSet_Iio)
  have hAc : MeasurableSet[F.F a2] Aᶜ := by
    have : Aᶜ = {ω : Ω | ω.2 ∈ Set.Ici (1 / 2 : ℝ)} := by ext ω; simp [A]
    rw [this]; exact F.finer a2 _ (A_meas_G _ measurableSet_Ici)
  have hAm : MeasurableSet A := F.F.le a2 _ hA
  have hAcm : MeasurableSet Aᶜ := F.F.le a2 _ hAc
  have hoptB : ∀ B : Set Ω, MeasurableSet[F.F a2] B → MeasurableSet B → P3 B ≠ 0 →
      IsOpt S3 F (M3.v.comp g) φs (ℓB B) := fun B hB hBm hPB =>
    ⟨isStop_ℓB F.F B hB, fun _ _ => by rw [obj_ℓB_top_u F g hg B hBm hPB]; exact le_top⟩
  have h1 := hlarge _ (hoptB A hA hAm P3_A)
  have h2 := hlarge _ (hoptB Aᶜ hAc hAcm P3_Ac)
  have h3 : ∀ᵐ ω ∂M3.P, ℓ ω = a3 := by
    filter_upwards [h1, h2] with ω hω1 hω2
    refine le_antisymm (le_a3 _) ?_
    by_cases hω : ω ∈ A
    · have : ℓB Aᶜ ω = a3 := by simp [ℓB, hω]
      rw [← this]; exact hω2
    · have : ℓB A ω = a3 := by simp [ℓB, hω]
      rw [← this]; exact hω1
  have hle : agentObj S3 F (M3.v.comp g) φs ℓ = (((M3.v.comp g).bad a3 : ℝ) : EReal) := by
    rw [agentObj_eq_u]
    rw [eExp_congr_ae P3 (h3.mono fun ω hω => by
      show ((((M3.v.comp g).bad (ℓ ω) : ℝ) : EReal) - φs (ℓ ω) ω) =
        (fun _ => (((M3.v.comp g).bad a3 : ℝ) : EReal)) ω
      rw [hω]; simp only [φs, a3_val]; norm_num)]
    exact eExp_const _
  have hge := hopt.2 _ (isStop_ℓB F.F A hA)
  rw [obj_ℓB_top_u F g hg A hAm P3_A, hle] at hge
  exact absurd hge (by simp)

lemma outcome_φs (F : Learning S3) (u : StatePayoff) (hu : u ∈ AgentPrefs M3.v) :
    outcome S3 F u φs = 0 := by
  unfold outcome; rw [if_neg (no_lstar_u F u hu)]

lemma worstD_φs : (0 : EReal) ≤ worstD S3 φs :=
  le_iInf fun F => le_iInf₂ fun u hu => by rw [outcome_φs F u hu]; exact le_rfl

lemma worstD_le_zero (φ : L3.Lvl → Ω → EReal) : worstD S3 φ ≤ 0 := by
  have hv : M3.v ∈ AgentPrefs M3.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  refine (iInf_le _ (⟨G3, G3_rc, fun _ => le_rfl⟩ : Learning S3)).trans ((iInf₂_le M3.v hv).trans ?_)
  unfold outcome
  split_ifs with h
  · have hspec : IsLStar S3 ⟨G3, G3_rc, fun _ => le_rfl⟩ M3.v φ
        (lstar S3 ⟨G3, G3_rc, fun _ => le_rfl⟩ M3.v φ) := by
      unfold lstar; rw [dif_pos h]; exact h.choose_spec
    have := payVal_le _ hspec.1.1
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · exact le_rfl

lemma solvesD_φs : SolvesD S3 φs :=
  ⟨inPhi_φs, fun φ' _ => (worstD_le_zero φ').trans worstD_φs⟩

lemma uniq3 : UniquePrincipalOpt S3 := by
  have key : ∀ ℓ, IsPrincipalOpt S3 ℓ → ∀ᵐ ω ∂P3, ℓ ω = a1 := fun ℓ hℓ => by
    filter_upwards [isLBar3.2 ℓ hℓ] with ω hω
    exact le_antisymm hω ((le_iff_val _ _).2 (by rw [a1_val]; exact val_ge_one _))
  intro ℓ ℓ' h h'
  filter_upwards [key ℓ h, key ℓ' h'] with ω h1 h2 using h1.trans h2.symm

lemma P3_univ : (0 : ℝ≥0∞) < P3 Set.univ := by simp

lemma not_floorQuota : ¬ IsFloorQuota S3 φs (fun _ => a1) := by
  rintro ⟨α, _, hα⟩
  have h := hα (fun _ => a1) (isStop_const _ _)
  have : ∀ᵐ ω ∂P3, False := h.mono fun ω hω => by
    simp only [φs, floorQuota, a1_val, if_true] at hω
    norm_num at hω
  have hne : P3 Set.univ ≠ 0 := by simp
  exact hne (by simp [ae_iff] at this)

lemma not_equiv_sandbox : ¬ EquivMech S3 φs (sandbox (fun _ => a1)) := by
  rintro ⟨α, _, hα⟩
  have h := hα (fun _ => a2) (isStop_const _ _)
  have : ∀ᵐ ω ∂P3, False := h.mono fun ω hω => by
    have hnle : ¬ (a2 ≤ a1) := by rw [le_iff_val, a2_val, a1_val]; norm_num
    simp only [φs, sandbox, a2_val, if_true, if_neg hnle] at hω
    rw [EReal.top_add_coe] at hω
    exact absurd hω (by simp)
  have hne : P3 Set.univ ≠ 0 := by simp
  exact hne (by simp [ae_iff] at this)

lemma not_condExpTop : ¬ CondExpTopOn M3.P (stopSigma S3.G (fun _ => a1)) (fun ω => φs a3 ω)
    {ω | (fun _ : Ω => a1) ω < (fun _ : Ω => a3) ω} := by
  intro h
  have hlt : a1 < a3 := by rw [lt_iff_le_not_ge, le_iff_val, le_iff_val, a1_val, a3_val]; norm_num
  have := h Set.univ MeasurableSet.univ (fun ω _ => hlt) (by simp [M3])
  have e : (Set.univ.indicator (fun ω => φs a3 ω)) = fun _ => ((0 : ℝ) : EReal) := by
    ext ω; simp [φs, a3_val]
  rw [e] at this
  change eExp P3 _ = ⊤ at this
  rw [eExp_const] at this
  exact absurd this (by simp)

end T1Counter

open T1Counter

lemma T1Counter.pos_a2 : (0 : ℝ≥0∞) < M3.P {ω | φs ((fun _ : Ω => a2) ω) ω = ⊥} := by
  have : {ω | φs ((fun _ : Ω => a2) ω) ω = ⊥} = Set.univ := by
    ext ω; simp [φs, a2_val]
  rw [this]; simp [M3]

lemma T1Counter.ae_false {p : Prop} (h : ∀ᵐ _ω ∂M3.P, p) (hp : ¬ p) : False := by
  have : ∀ᵐ _ω ∂M3.P, False := h.mono fun _ h' => hp h'
  have hne : M3.P Set.univ ≠ 0 := by simp [M3]
  exact hne (by simp [ae_iff] at this; simp [this])

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ)
    (hdec : ∀ ℓ₁ ℓ₂, IsStopLevel S.G ℓ₁ → IsStopLevel S.G ℓ₂ →
      (∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ₂ ω ∧ ℓ₂ ω ≤ ℓbar ω) → ∀ᵐ ω ∂M.P, φ (ℓ₂ ω) ω ≤ φ (ℓ₁ ω) ω)
    (hne : ¬ EquivMech S φ (sandbox ℓbar)),
    Dominates S (sandbox ℓbar) φ) := by
  intro h
  have hdec : ∀ ℓ₁ ℓ₂ : T1Counter.Ω → L3.Lvl, IsStopLevel S3.G ℓ₁ → IsStopLevel S3.G ℓ₂ →
      (∀ᵐ ω ∂M3.P, ℓ₁ ω ≤ ℓ₂ ω ∧ ℓ₂ ω ≤ (fun _ => a1) ω) →
      ∀ᵐ ω ∂M3.P, φs (ℓ₂ ω) ω ≤ φs (ℓ₁ ω) ω := by
    intro ℓ₁ ℓ₂ _ _ hle
    filter_upwards [hle] with ω hω
    have h2 : ℓ₂ ω = a1 := (le_a1_iff _).1 hω.2
    have h1 : ℓ₁ ω = a1 := (le_a1_iff _).1 (hω.1.trans hω.2)
    rw [h1, h2]
  have hD := @h T1Counter.Ω _ M3 L3 S3 (fun _ => a1) isLBar3 uniq3 φs solvesD_φs hdec
    not_equiv_sandbox
  have hv : M3.v ∈ AgentPrefs M3.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have := hD.1 ⟨G3, G3_rc, fun _ => le_rfl⟩ M3.v hv
  rw [outcome_φs _ _ hv] at this
  have e := outcome_sbx
  unfold sbx at e
  rw [e] at this
  norm_num at this
