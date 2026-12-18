-- Prove2me | solution 1 for RobustTechReg.theorem_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:39.359009+00:00
-- url     : https://prove2.me/submissions/9554d1cc-c8aa-46c1-bc50-33602be90787

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

namespace T2Counter

/-- the singleton technology space `{0}` -/
def L0 : TechSpace where
  carrier := {0}
  isCompact := isCompact_singleton
  nonempty := ⟨0, rfl⟩
  nonneg := by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_Ici.mpr le_rfl
  discrete_or_continuous := Or.inl (Set.finite_singleton 0)

lemma L0_val (x : L0.Lvl) : (x : ℝ) = 0 := x.2

def v0 : StatePayoff where
  good := id
  bad := fun l => -l

lemma hv0 : IsPrincipalPayoff v0 where
  good_strictMono := fun _ _ _ _ h => h
  bad_strictAnti := fun _ _ _ _ h => by dsimp [v0]; linarith
  good_C1 := contDiffOn_id
  bad_C1 := contDiffOn_id.neg
  good_zero := rfl
  bad_zero := by simp [v0]

noncomputable def P0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProb_P0 : IsProbabilityMeasure P0 := by
  constructor
  rw [P0, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

noncomputable def M0 : Model ℝ where
  P := P0
  isProb := isProb_P0
  θ := fun _ => 0
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inl rfl
  v := v0
  hv := hv0

def G0 : Filtration L0.Lvl (inferInstance : MeasurableSpace ℝ) where
  seq := fun _ => ⊥
  mono' := fun _ _ _ => le_rfl
  le' := fun _ => bot_le

lemma M0_prior : M0.prior = 0 := by simp [Model.prior, M0]

noncomputable def S0 : Setting M0 L0 where
  G := G0
  G_rc := by
    intro l
    refine iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)
    exact iSup₂_le fun _ _ => le_rfl
  signal := by
    refine ⟨1, fun _ _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, fun l => ?_⟩
    change (⊥ : MeasurableSpace ℝ) = _
    symm
    refine le_antisymm (iSup₂_le fun l' _ => ?_) bot_le
    rw [MeasurableSpace.comap_const]
  absCont := by intro h; rw [M0_prior] at h; exact absurd h (lt_irrefl 0)
  adverse := by intro h; rw [M0_prior] at h; exact absurd h (lt_irrefl 0)
  rich := by
    refine ⟨id, measurable_id, by simp [M0, P0], ?_⟩
    have h1 : MeasurableSpace.comap M0.θ (inferInstance : MeasurableSpace ℝ) = ⊥ :=
      MeasurableSpace.comap_const _
    have h2 : Filtration.top' G0 = ⊥ := by
      change (⨆ _ : L0.Lvl, (⊥ : MeasurableSpace ℝ)) = ⊥
      exact iSup_const
    change Indep _ (MeasurableSpace.comap M0.θ inferInstance ⊔ Filtration.top' G0) M0.P
    rw [h1, h2, sup_bot_eq]
    haveI : IsProbabilityMeasure M0.P := isProb_P0
    exact indep_bot_right _

/-- On `{0}` every principal payoff vanishes. -/
lemma ind_zero (μ : ℝ) (l : L0.Lvl) : v0.ind μ l = 0 := by
  simp [StatePayoff.ind, v0, L0_val l]

lemma outcome_zero (F : Learning S0) (u : StatePayoff) (φ : L0.Lvl → ℝ → EReal) :
    outcome S0 F u φ = 0 := by
  unfold outcome
  split_ifs
  · simp only [payVal]
    have : ∀ ω, M0.v.ind (belief M0 F.F (lstar S0 F u φ) ω) (lstar S0 F u φ ω) = 0 :=
      fun ω => ind_zero _ _
    simp [this]
  · rfl

lemma worstD_eq (φ φ' : L0.Lvl → ℝ → EReal) : worstD S0 φ = worstD S0 φ' := by
  simp only [worstD, outcome_zero]

lemma lvl_eq (a b : L0.Lvl) : a = b := Subtype.ext ((L0_val a).trans (L0_val b).symm)

def lvl0 : L0.Lvl := ⟨0, rfl⟩

lemma isStop_const (F : Filtration L0.Lvl (inferInstance : MeasurableSpace ℝ)) :
    IsStopLevel F (fun _ => lvl0) := by
  intro i
  have : {ω : ℝ | ((lvl0 : L0.Lvl) : WithTop L0.Lvl) ≤ i} = Set.univ := by
    ext ω; simp [lvl_eq lvl0 i]
  rw [this]; exact @MeasurableSet.univ _ (F i)

lemma isLBar0 : IsLBar S0 (fun _ => lvl0) := by
  refine ⟨⟨isStop_const _, fun ℓ' _ => ?_⟩, fun ℓ' _ => ae_of_all _ fun ω => le_of_eq (lvl_eq _ _)⟩
  have : ℓ' = fun _ => lvl0 := funext fun _ => lvl_eq _ _
  rw [this]

lemma uniq0 : UniquePrincipalOpt S0 := fun ℓ ℓ' _ _ =>
  ae_of_all _ fun _ => lvl_eq _ _

lemma ui_zero {ι : Type*} :
    UniformIntegrable (fun (_ : ι) (_ : ℝ) => (0 : ℝ)) 1 P0 := by
  refine ⟨fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro ε _
    refine ⟨1, one_pos, fun _ _ _ _ => ?_⟩
    simp
  · refine ⟨0, fun _ => ?_⟩
    simp

lemma inPhi_top : InPhi S0 (fun _ _ => (⊤ : EReal)) := by
  refine ⟨fun _ => measurable_const, fun _ => lowerSemicontinuous_const, ?_⟩
  have htr : (fun ℓ : {ℓ : ℝ → L0.Lvl // IsStopLevel S0.G ℓ} =>
      fun _ : ℝ => ((⊤ : EReal)).toReal) = fun _ _ => (0 : ℝ) := by
    ext _ _; exact EReal.toReal_top
  rw [htr]
  exact ui_zero

lemma solvesD_top : SolvesD S0 (fun _ _ => (⊤ : EReal)) :=
  ⟨inPhi_top, fun φ' _ => le_of_eq (worstD_eq _ _)⟩

lemma regular_top : IsRegular S0 (fun _ _ => (⊤ : EReal)) :=
  ae_of_all _ fun _ => Or.inl ⟨lvl0, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

lemma not_equiv_top : ¬ EquivMech S0 (fun _ _ => (⊤ : EReal)) (sandbox (fun _ => lvl0)) := by
  rintro ⟨α, _, h⟩
  have h1 := h (fun _ => lvl0) (isStop_const _)
  have hne : ∀ ω : ℝ, ¬ ((⊤ : EReal) = sandbox (fun _ => lvl0) lvl0 ω + ((α ω : ℝ) : EReal)) := by
    intro ω heq
    simp only [sandbox, le_refl, if_true, zero_add] at heq
    exact EReal.coe_ne_top _ heq.symm
  have : ∀ᵐ ω ∂M0.P, False := h1.mono fun ω hω => hne ω hω
  rw [ae_iff] at this
  simp only [not_false_eq_true, Set.setOf_true] at this
  change P0 Set.univ = 0 at this
  rw [measure_univ] at this
  exact one_ne_zero this

lemma not_dom_top : ¬ Dominates S0 (sandbox (fun _ => lvl0)) (fun _ _ => (⊤ : EReal)) := by
  rintro ⟨_, F, u, _, hlt⟩
  rw [outcome_zero, outcome_zero] at hlt
  exact lt_irrefl _ hlt

lemma princRV_zero (F : Filtration L0.Lvl (inferInstance : MeasurableSpace ℝ)) (ℓ : ℝ → L0.Lvl) :
    princRV M0 F ℓ = fun _ => 0 := funext fun _ => ind_zero _ _

lemma tc_top : TimeConsistent S0 (fun _ _ => (⊤ : EReal)) := by
  intro h _
  refine ⟨?_, ?_⟩ <;>
  · rintro ⟨φ', _, _, F, u, _, A, _, hlt⟩
    rw [princRV_zero, princRV_zero] at hlt
    simp at hlt

lemma finite0 : L0.carrier.Finite := Set.finite_singleton 0

end T2Counter

open T2Counter in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S),
    TimeConsistent S (sandbox ℓbar) ∧
      (L.carrier.Finite → ∀ φ, SolvesD S φ → TimeConsistent S φ → EquivMech S φ (sandbox ℓbar))) := by
  intro h
  exact not_equiv_top ((@h ℝ inferInstance M0 L0 S0 (fun _ => lvl0) isLBar0 uniq0).2 finite0
    (fun _ _ => ⊤) solvesD_top tc_top)
