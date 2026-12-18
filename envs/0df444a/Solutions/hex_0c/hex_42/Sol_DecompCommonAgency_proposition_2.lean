-- Prove2me | solution 1 for DecompCommonAgency.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:40:30.307255+00:00
-- url     : https://prove2.me/submissions/9b0c6d7c-00bc-4f01-ba20-8d7a2cc1ccd6

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open MeasureTheory Set Function Filter Topology
open DecompCommonAgency

universe uι uT uO

theorem countable_of_injective_attains_max {X : Type*} (f : X → ℝ) (hf : Injective f)
    (hmax : ∀ A : Set X, A.Nonempty → ∃ a ∈ A, ∀ x ∈ A, f x ≤ f a) : Countable X := by
  classical
  let S : X → Set X := fun x => {y | f y < f x}
  have hp : ∀ x (h : (S x).Nonempty), ∃ p ∈ S x, ∀ y ∈ S x, f y ≤ f p := fun x h => hmax _ h
  have hq : ∀ x (h : (S x).Nonempty), ∃ q : ℚ, f (hp x h).choose < q ∧ (q : ℝ) < f x :=
    fun x h => exists_rat_btwn (hp x h).choose_spec.1
  let g : X → Option ℚ := fun x => if h : (S x).Nonempty then some (hq x h).choose else none
  have key : ∀ x x', f x < f x' → ∃ h : (S x').Nonempty, f x < (hq x' h).choose := by
    intro x x' hlt
    have hS : (S x').Nonempty := ⟨x, hlt⟩
    refine ⟨hS, ?_⟩
    have h1 := (hp x' hS).choose_spec.2 x hlt
    have h2 := (hq x' hS).choose_spec.1
    linarith
  have hlow : ∀ x (h : (S x).Nonempty), ((hq x h).choose : ℝ) < f x :=
    fun x h => (hq x h).choose_spec.2
  apply Function.Injective.countable (f := g)
  intro x x' hg
  by_contra hne
  have hfne : f x ≠ f x' := fun e => hne (hf e)
  have main : ∀ a b, g a = g b → f a < f b → False := by
    intro a b hgab hab
    obtain ⟨hS, hlt⟩ := key a b hab
    simp only [g, dif_pos hS] at hgab
    split_ifs at hgab with ha
    · have := hlow a ha
      have e : (hq a ha).choose = (hq b hS).choose := Option.some_injective _ hgab
      rw [e] at this
      linarith
  rcases lt_or_gt_of_ne hfne with h | h
  · exact main x x' hg h
  · exact main x' x hg.symm h

/-- A point always lies in the support of its own Dirac mass. -/
theorem mem_support_dirac_self {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (o : X) :
    o ∈ (Measure.dirac o).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- Integral of an integrable function against a Dirac mass, with no measurability assumption on
the space. -/
theorem integral_dirac_of_integrable {X : Type*} [MeasurableSpace X] (o : X) (f : X → ℝ)
    (hf : Integrable f (Measure.dirac o)) : ∫ x, f x ∂Measure.dirac o = f o := by
  have hae := hf.aestronglyMeasurable
  rw [integral_congr_ae hae.ae_eq_mk, integral_dirac' _ _ hae.stronglyMeasurable_mk]
  have h0 : Measure.dirac o {x | ¬ f x = hae.mk f x} = 0 := ae_iff.mp hae.ae_eq_mk
  by_contra hne
  have : o ∈ {x | ¬ f x = hae.mk f x} := fun h => hne h.symm
  rw [Measure.dirac_apply_of_mem this] at h0
  exact one_ne_zero h0

/-- A probability measure on a countable space whose support is `{o}` is the Dirac mass at `o`. -/
theorem eq_dirac_of_support_subset {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Countable X] (μ : Measure X) (huniv : μ univ = 1) (o : X) (hs : μ.support ⊆ {o}) :
    μ = Measure.dirac o := by
  have hnull : μ μ.supportᶜ = 0 := by
    have := Measure.support_mem_ae_of_isLindelof (μ := μ) (Set.to_countable _).isLindelof
    exact this
  ext s hs'
  rw [Measure.dirac_apply' _ hs']
  by_cases ho : o ∈ s
  · rw [indicator_of_mem ho]
    have hc : μ sᶜ = 0 := measure_mono_null (fun x hx => fun hx' => hx (by
      have := hs hx'; rw [mem_singleton_iff] at this; exact this ▸ ho)) hnull
    have : IsProbabilityMeasure μ := ⟨huniv⟩
    simp only [Pi.one_apply]
    exact (prob_compl_eq_zero_iff hs').mp hc
  · rw [indicator_of_notMem ho]
    refine measure_mono_null ?_ hnull
    intro x hx hx'
    have := hs hx'
    rw [mem_singleton_iff] at this
    exact ho (this ▸ hx)

@[simp] theorem menu_mem_iff {X : Type*} (M : Menu X) (x : X) : x ∈ M ↔ x ∈ M.carrier := Iff.rfl

theorem menu_ext {X : Type*} {A B : Menu X} (h : A.carrier = B.carrier) : A = B := by
  cases A; cases B; cases h; rfl

set_option linter.unusedSectionVars false

section Prop2
variable {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    {m : Model ι T O} {σ : AgentStrategy ι T O}

theorem outcome_countable (hA : AgentOptimal m σ) (hni : NonIndifference m) (i : ι) :
    Countable (O i) := by
  classical
  obtain ⟨t0⟩ := m.type_nonempty
  let b : (j : ι) → O j := fun j => Classical.choice (m.outcome_nonempty j)
  apply countable_of_injective_attains_max (fun x => m.agentUtility (Function.update b i x) t0)
  · intro x y hxy
    by_contra hne
    refine hni t0 _ _ (fun h => hne ?_) hxy
    have := congrFun h i
    simpa using this
  · intro A hA'
    let base : MenuProfile ι O := fun j => ⟨{b j}, singleton_nonempty _⟩
    let MA : MenuProfile ι O := replaceMenu base i ⟨A, hA'⟩
    obtain ⟨-, ⟨o, ho⟩, hmax⟩ := hA MA t0
    obtain ⟨hin, hbest⟩ := hmax o ho
    have hoi : o i ∈ A := by
      have := hin i; simpa [MA, replaceMenu] using this
    have hoj : ∀ j, j ≠ i → o j = b j := by
      intro j hj; have := hin j; simpa [MA, replaceMenu, base, hj] using this
    have ho_eq : o = Function.update b i (o i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hoj j hj]
    refine ⟨o i, hoi, fun x hx => ?_⟩
    rw [← ho_eq]
    apply hbest
    intro j
    by_cases hj : j = i
    · subst hj; simpa [MA, replaceMenu] using hx
    · simp [MA, replaceMenu, base, hj]

theorem profile_countable (hA : AgentOptimal m σ) (hni : NonIndifference m) :
    Countable ((i : ι) → O i) := by
  have : ∀ i, Countable (O i) := fun i => outcome_countable hA hni i
  infer_instance

theorem unique_max (hni : NonIndifference m) {S : Set ((i : ι) → O i)} {o o' : (i : ι) → O i}
    {t : T} (ho : o ∈ S) (ho' : o' ∈ S) (h1 : ∀ x ∈ S, m.agentUtility x t ≤ m.agentUtility o t)
    (h2 : ∀ x ∈ S, m.agentUtility x t ≤ m.agentUtility o' t) : o = o' := by
  by_contra hne
  exact hni t o o' hne (le_antisymm (h2 o ho) (h1 o' ho'))

theorem agent_dirac (hA : AgentOptimal m σ) (hni : NonIndifference m) (M : MenuProfile ι O)
    (t : T) : ∃ o, σ M t = Measure.dirac o ∧ InMenuProfile M o ∧
      ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t := by
  obtain ⟨huniv, ⟨o, ho⟩, hmax⟩ := hA M t
  obtain ⟨hin, hbest⟩ := hmax o ho
  have := profile_countable hA hni
  refine ⟨o, eq_dirac_of_support_subset _ huniv o ?_, hin, hbest⟩
  intro x hx
  obtain ⟨hinx, hbestx⟩ := hmax x hx
  exact unique_max (S := {y | InMenuProfile M y}) hni hinx hin hbestx hbest

theorem of_eq_dirac (hA : AgentOptimal m σ) {M : MenuProfile ι O} {t : T} {o : (i : ι) → O i}
    (h : σ M t = Measure.dirac o) : InMenuProfile M o ∧
      ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t := by
  have := mem_support_dirac_self o
  rw [← h] at this
  exact (hA M t).2.2 o this

theorem indirect_unique {M : MenuProfile ι O} {i : ι} {oi : O i} {t : T} {v v' : ℝ}
    (h : IsIndirectValue m M i oi t v) (h' : IsIndirectValue m M i oi t v') : v = v' := by
  obtain ⟨o, ho, hv, hb⟩ := h
  obtain ⟨o', ho', hv', hb'⟩ := h'
  have := hb' o ho
  have := hb o' ho'
  linarith

theorem rc_iff (M : MenuProfile ι O) (i : ι) (oi : O i) (x : (j : ι) → O j) :
    RivalCompletion M i oi x ↔
      InMenuProfile (replaceMenu M i ⟨{oi}, singleton_nonempty _⟩) x := by
  constructor
  · rintro ⟨hxi, hxj⟩ j
    by_cases hj : j = i
    · subst hj; simp [replaceMenu, hxi]
    · have := hxj j hj; simpa [replaceMenu, hj] using this
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · have := h i; simpa [replaceMenu] using this
    · have := h j; simpa [replaceMenu, hj] using this

theorem indirect_exists (hA : AgentOptimal m σ) (M : MenuProfile ι O) (i : ι) (oi : O i)
    (t : T) : ∃ v, IsIndirectValue m M i oi t v := by
  obtain ⟨-, ⟨o, ho⟩, hmax⟩ := hA (replaceMenu M i ⟨{oi}, singleton_nonempty _⟩) t
  obtain ⟨hin, hbest⟩ := hmax o ho
  exact ⟨_, o, (rc_iff M i oi o).mpr hin, rfl,
    fun o' h => hbest o' ((rc_iff M i oi o').mp h)⟩

/-- Under agent optimality, the payoff of principal `i` at a Dirac choice is the utility of the
chosen coordinate. -/
theorem payoffAt_of_dirac {M : MenuProfile ι O} {i : ι} {t : T} {o : (j : ι) → O j}
    (h : σ M t = Measure.dirac o)
    (hint : Integrable (fun o => m.principalUtility i (o i) t) (σ M t)) :
    payoffAt m σ M i t = m.principalUtility i (o i) t := by
  unfold payoffAt
  rw [h] at hint ⊢
  exact integral_dirac_of_integrable o _ hint

end Prop2

theorem solution {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hni : NonIndifference m) (hpbe : IsPBE m M σ) :
    IsInducedPBE m M σ ↔ EveryItemChosen M σ := by
  classical
  have hA := hpbe.1
  constructor
  · -- only if
    rintro ⟨-, φ, hopt, -, hM⟩
    intro i oi hoi
    have hoi' : oi ∈ (M i).carrier := hoi
    rw [hM] at hoi'
    obtain ⟨t0, rfl⟩ := hoi'
    obtain ⟨vT, -, ⟨o, ho, hv, hb⟩, -, -⟩ := (hopt i).1 t0 t0
    rw [← hM] at ho hb
    -- `o` maximizes over the whole product menu
    have hoM : InMenuProfile M o := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [ho.1, hM]; exact ⟨t0, rfl⟩
      · exact ho.2 j hj
    have hobest : ∀ o', InMenuProfile M o' → m.agentUtility o' t0 ≤ m.agentUtility o t0 := by
      intro o' ho'
      have hi : o' i ∈ (M i).carrier := ho' i
      rw [hM] at hi
      obtain ⟨t', ht'⟩ := hi
      obtain ⟨vT', vD', hT', ⟨od, hod, hvd, hbd⟩, hle⟩ := (hopt i).1 t0 t'
      rw [← hM] at hT' hod hbd
      have heq : vT' = vT := indirect_unique hT' ⟨o, ho, hv, hb⟩
      have : m.agentUtility o' t0 ≤ vD' :=
        hbd o' ⟨ht'.symm, fun j hj => ho' j⟩
      linarith
    obtain ⟨o', hσ, hin', hbest'⟩ := agent_dirac hA hni M t0
    have : o' = o := unique_max (S := {y | InMenuProfile M y}) hni hin' hoM hbest' hobest
    subst this
    exact ⟨t0, o', hσ, ho.1⟩
  · -- if
    intro hchosen
    refine ⟨hpbe, ?_⟩
    choose c hc hcin hcbest using agent_dirac hA hni M
    let φ : (i : ι) → T → O i := fun i t => c t i
    have hrange : rangeProfile m.type_nonempty φ = M := by
      funext i
      apply menu_ext
      show Set.range (fun t => c t i) = (M i).carrier
      apply Subset.antisymm
      · rintro _ ⟨t, rfl⟩; exact hcin t i
      · intro oi hoi
        obtain ⟨t, o, hσ, hoi⟩ := hchosen i oi hoi
        obtain ⟨hin, hbest⟩ := of_eq_dirac hA hσ
        have : o = c t := unique_max (S := {y | InMenuProfile M y}) hni hin (hcin t) hbest
          (hcbest t)
        exact ⟨t, by rw [← hoi, this]⟩
    refine ⟨φ, ?_, ?_, hrange.symm⟩
    · intro i
      rw [hrange]
      refine ⟨?_, ?_, ?_⟩
      · -- incentive compatibility
        intro t t'
        obtain ⟨vT, hT⟩ := indirect_exists hA M i (φ i t) t
        obtain ⟨vD, hD⟩ := indirect_exists hA M i (φ i t') t
        refine ⟨vT, vD, hT, hD, ?_⟩
        obtain ⟨od, hod, hvd, -⟩ := hD
        obtain ⟨-, -, -, hbT⟩ := hT
        have hodM : InMenuProfile M od := by
          intro j
          by_cases hj : j = i
          · subst hj; rw [hod.1]; exact hcin t' j
          · exact hod.2 j hj
        have h1 := hcbest t od hodM
        have h2 := hbT (c t) ⟨rfl, fun j _ => hcin t j⟩
        linarith
      · -- integrability
        obtain ⟨hint, -, -⟩ := hpbe.2 i (M i)
        have : (fun t => m.principalUtility i (φ i t) t) = fun t => payoffAt m σ M i t := by
          funext t; rw [payoffAt_of_dirac (hc t) (hint.1 t)]
        rw [this]; exact hint.2
      · -- optimality
        intro ψ hψ hψint
        let M' := replaceMenu M i (rangeMenu m.type_nonempty ψ)
        obtain ⟨hint, hint', hle⟩ := hpbe.2 i (rangeMenu m.type_nonempty ψ)
        have hval : principalValue m σ M i = directValue m i (φ i) := by
          unfold principalValue directValue
          congr 1; funext t; rw [payoffAt_of_dirac (hc t) (hint.1 t)]
        have hval' : principalValue m σ M' i = directValue m i ψ := by
          unfold principalValue directValue
          congr 1; funext t
          obtain ⟨o', hσ', hin', hbest'⟩ := agent_dirac hA hni M' t
          rw [payoffAt_of_dirac hσ' (hint'.1 t)]
          -- the agent's choice gives principal `i` exactly `ψ t`
          obtain ⟨vT, -, ⟨oT, hoT, hvT, hbT⟩, -, -⟩ := hψ t t
          have hoTM : InMenuProfile M' oT := by
            intro j
            by_cases hj : j = i
            · subst hj
              simp only [M', replaceMenu, Function.update_self]
              rw [hoT.1]; exact ⟨t, rfl⟩
            · have := hoT.2 j hj
              simpa [M', replaceMenu, hj] using this
          have hoTbest : ∀ x, InMenuProfile M' x →
              m.agentUtility x t ≤ m.agentUtility oT t := by
            intro x hx
            have hxi : x i ∈ Set.range ψ := by
              have := hx i; simpa [M', replaceMenu, rangeMenu] using this
            obtain ⟨t', ht'⟩ := hxi
            obtain ⟨vT', vD', hT', ⟨od, hod, hvd, hbd⟩, hle'⟩ := hψ t t'
            have heq : vT' = vT := indirect_unique hT' ⟨oT, hoT, hvT, hbT⟩
            have : m.agentUtility x t ≤ vD' := by
              apply hbd x
              refine ⟨ht'.symm, fun j hj => ?_⟩
              have := hx j; simpa [M', replaceMenu, hj] using this
            linarith
          have : o' = oT := unique_max (S := {y | InMenuProfile M' y}) hni hin' hoTM hbest'
            hoTbest
          rw [this, hoT.1]
        rw [← hval, ← hval']
        exact hle
    · -- UPR
      intro t
      refine ⟨c t, fun i => ⟨t, rfl⟩, ?_, fun i => rfl⟩
      intro o' ho'
      apply hcbest t
      intro i
      have := ho' i
      have hr := congrArg (fun N => (N i).carrier) hrange
      show o' i ∈ (M i).carrier
      rw [← hr]; exact this
