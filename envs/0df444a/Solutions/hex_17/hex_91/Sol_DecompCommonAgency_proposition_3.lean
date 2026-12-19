-- Prove2me | solution 1 for DecompCommonAgency.proposition_3
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:50:57.699436+00:00
-- url     : https://prove2.me/submissions/7ccc4bf9-d180-4f0b-b8c9-2c190c49655a

import Mathlib
import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem implementFinite {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO} [Finite T] [TopologicalSpace T] [MeasurableSpace T]
    [MeasurableSingletonClass T] [∀ i, Finite (O i)] [∀ i, TopologicalSpace (O i)]
    [∀ i, MeasurableSpace (O i)] [∀ i, T1Space (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hmax : ∀ t (o : OutcomeProfile ι O), (∀ j, o j ∈ Set.range (φ j)) →
      m.agentUtility o t ≤ m.agentUtility (fun j => φ j t) t)
    (hbest : ∀ i (ψ : T → O i), P1Feasible m i (rangeProfile m.type_nonempty φ) ψ →
      directValue m i ψ ≤ directValue m i (φ i)) :
    ∃ e : Equilibrium m, IsInducedMenuProfile m e.menus ∧
      ∀ i, principalValue m e.agent e.menus i = directValue m i (φ i) := by
  classical
  letI := m.prior_probability
  let R := rangeProfile m.type_nonempty φ
  have select (M : MenuProfile ι O) (t : T) : ∃ o, InMenuProfile M o ∧
      (∀ p, InMenuProfile M p → m.agentUtility p t ≤ m.agentUtility o t) ∧
      (M = R → ∀ j, o j = φ j t) := by
    by_cases he : M = R
    · subst M
      exact ⟨fun j => φ j t, fun _ => ⟨t, rfl⟩, hmax t, fun _ _ => rfl⟩
    choose a ha using fun i => (M i).nonempty
    obtain ⟨o, ho, hm⟩ := Set.exists_max_image {p | InMenuProfile M p}
      (fun p => m.agentUtility p t) (Set.toFinite _) ⟨a, ha⟩
    exact ⟨o, ho, hm, fun h => (he h).elim⟩
  choose c hc using select
  let σ : AgentStrategy ι T O := fun M t => Measure.dirac (c M t)
  have hpay (M : MenuProfile ι O) (i : ι) : principalValue m σ M i =
      directValue m i (fun t => c M t i) := by simp [principalValue, payoffAt, σ, directValue]
  have heq (i : ι) : principalValue m σ R i = directValue m i (φ i) := by
    rw [hpay, show (fun t => c R t i) = φ i from funext fun t => (hc R t).2.2 rfl i]
  have inside (i : ι) (A : Menu (O i)) (o : OutcomeProfile ι O) :
      InMenuProfile (replaceMenu R i A) o ↔ o i ∈ A ∧ ∀ j, j ≠ i → o j ∈ R j := by
    constructor
    · intro h
      exact ⟨by simpa [replaceMenu] using h i, fun j hj => by simpa [replaceMenu, hj] using h j⟩
    · rintro ⟨h, hr⟩ j
      by_cases he : j = i
      · subst j; simpa [replaceMenu] using h
      · simpa [replaceMenu, he] using hr j he
  have ic (i : ι) (A : Menu (O i)) : P1Feasible m i R (fun t => c (replaceMenu R i A) t i) := by
    intro t s
    let M := replaceMenu R i A
    let N := replaceMenu R i ⟨{c M s i}, singleton_nonempty _⟩
    have hm := (inside i A _).mp (hc M t).1
    have hn := (inside i _ _).mp (hc N t).1
    have hni : c N t i = c M s i := hn.1
    refine ⟨m.agentUtility (c M t) t, m.agentUtility (c N t) t,
      ⟨c M t, ⟨rfl, hm.2⟩, rfl, ?_⟩, ⟨c N t, ⟨hni, hn.2⟩, rfl, ?_⟩, ?_⟩
    · exact fun p hp => (hc M t).2.1 p ((inside i A p).mpr ⟨hp.1.symm ▸ hm.1, hp.2⟩)
    · exact fun p hp => (hc N t).2.1 p ((inside i _ p).mpr hp)
    · apply (hc M t).2.1
      apply (inside i A _).mpr
      rw [hni]
      exact ⟨((inside i A _).mp (hc M s).1).1, hn.2⟩
  have hpbe : IsPBE m R σ := by
    constructor
    · intro M t
      refine ⟨measure_univ, ⟨c M t, ?_⟩, ?_⟩
      · refine (Measure.mem_support_iff_forall _).2 ?_
        intro U hU
        simp [σ, mem_of_mem_nhds hU]
      · intro o ho
        have he : o = c M t := Measure.support_subset_of_isClosed
          (isClosed_singleton (x := c M t)) (by simp [σ, ae_dirac_eq]) ho
        subst o
        exact ⟨(hc M t).1, (hc M t).2.1⟩
    · intro i A
      refine ⟨⟨fun _ => integrable_dirac (by simp), Integrable.of_finite⟩,
        ⟨fun _ => integrable_dirac (by simp), Integrable.of_finite⟩, ?_⟩
      rw [heq, hpay]
      exact hbest i _ (ic i A)
  refine ⟨⟨R, σ, hpbe⟩, ⟨φ, ?_, ?_, rfl⟩, heq⟩
  · intro i
    refine ⟨?_, Integrable.of_finite, fun ψ hf _ => hbest i ψ hf⟩
    have h := ic i (R i)
    rw [show replaceMenu R i (R i) = R from Function.update_eq_self _ _,
      show (fun t => c R t i) = φ i from funext fun t => (hc R t).2.2 rfl i] at h
    exact h
  · exact fun t => ⟨fun i => φ i t, fun _ => ⟨t, rfl⟩, hmax t, fun _ => rfl⟩

private def score (t : Fin 3) (a b : Bool) : ℕ :=
  if t = 0 then (if a then (if b then 3 else 0) else (if b then 1 else 2))
  else if t = 1 then (if a then (if b then 1 else 0) else (if b then 3 else 2))
  else (if a then (if b then 2 else 3) else (if b then 0 else 1))

private theorem uniformCounterexample : ¬ (∀ {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O),
    (∀ e : Equilibrium m,
      Cardinal.mk T = 1 → ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
    (Cardinal.mk ι = 2 →
      (∃ i ideal, HasTypeIndependentUniqueIdeal m i ideal) →
      (∀ e : Equilibrium m, ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
      (NonIndifference m → ∀ e : Equilibrium m,
        IsInducedMenuProfile m e.menus → ParetoOptimal e))) := by
  classical
  intro h
  let I := ULift.{uι} Bool
  let X := ULift.{uT} (Fin 3)
  let A := ULift.{uO} Bool
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let O : I → Type uO := fun _ => A
  let i : I := ⟨false⟩
  let j : I := ⟨true⟩
  let x : X := ⟨0⟩
  let y : X := ⟨1⟩
  let z : X := ⟨2⟩
  let a : A := ⟨false⟩
  let b : A := ⟨true⟩
  let μ : Measure X := (2 : ENNReal)⁻¹ • Measure.dirac x + (2 : ENNReal)⁻¹ • Measure.dirac y
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let m : Model I X O := {
    prior := μ
    prior_probability := hμ
    type_nonempty := ⟨x⟩
    type_compact := isCompact_univ
    outcome_nonempty := fun _ => ⟨a⟩
    outcome_compact := fun _ => isCompact_univ
    agentUtility := fun o t => score t.down (o i).down (o j).down
    principalUtility := fun k c t => if c.down then (if k.down ∧ t.down = 1 then 1 else -1) else 0 }
  let φ : (k : I) → X → O k := fun k t => ⟨!k.down && decide (t.down = 2)⟩
  let ψ : (k : I) → X → O k := fun k t => ⟨k.down && decide (t.down = 1)⟩
  have hi (k : I) : k = i ∨ k = j := by rcases k with ⟨_|_⟩ <;> simp [i, j]
  have avg (k : I) (f : X → O k) : directValue m k f =
      (m.principalUtility k (f x) x + m.principalUtility k (f y) y) / 2 := by
    change (∫ t, m.principalUtility k (f t) t ∂μ) = _
    unfold μ
    rw [integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
    ring
  have pφ (k : I) : directValue m k (φ k) = 0 := by
    rw [avg]
    norm_num [m, φ, x, y, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  have pψ : directValue m j (ψ j) = 1 / 2 := by
    rw [avg]
    norm_num [m, ψ, j, x, y]
  have pψi : directValue m i (ψ i) = 0 := by
    rw [avg]
    norm_num [m, ψ, i, x, y]
  have bound (f : X → O i) : directValue m i f ≤ 0 := by
    rw [avg]
    cases hx : (f x).down <;> cases hy : (f y).down <;> norm_num [m, i, hx, hy]
  have maxφ (t : X) (o : OutcomeProfile I O) (ho : ∀ k, o k ∈ Set.range (φ k)) :
      m.agentUtility o t ≤ m.agentUtility (fun k => φ k t) t := by
    obtain ⟨s, hs⟩ := ho j
    have hz : (o j).down = false := by rw [← hs]; rfl
    have table : ∀ u : Fin 3, ∀ c : Bool, score u c false ≤ score u (decide (u = 2)) false := by decide
    apply Nat.cast_le.mpr
    exact (show score t.down (o i).down (o j).down ≤
        score t.down (φ i t).down (φ j t).down from by
      rw [hz]; simpa [φ, i, j] using table t.down (o i).down)
  have maxψ (t : X) (o : OutcomeProfile I O) (ho : ∀ k, o k ∈ Set.range (ψ k)) :
      m.agentUtility o t ≤ m.agentUtility (fun k => ψ k t) t := by
    obtain ⟨s, hs⟩ := ho i
    have hz : (o i).down = false := by rw [← hs]; rfl
    have table : ∀ u : Fin 3, ∀ c : Bool, score u false c ≤ score u false (decide (u = 1)) := by decide
    apply Nat.cast_le.mpr
    exact (show score t.down (o i).down (o j).down ≤
        score t.down (ψ i t).down (ψ j t).down from by
      rw [hz]; simpa [ψ, i, j] using table t.down (o j).down)
  have bad (k : I) (f : X → O k)
      (hf : P1Feasible m k (rangeProfile m.type_nonempty φ) f) :
      directValue m k f ≤ directValue m k (φ k) := by
    rw [pφ]
    rcases hi k with rfl | rfl
    · exact bound f
    have no : (f x).down = false → (f y).down = true → False := by
      intro hx hy
      obtain ⟨u, v, ⟨o, ho, rfl, _⟩, ⟨_, _, _, hv⟩, hle⟩ := hf x y
      have hb : b = f y := ULift.ext _ _ hy.symm
      have hcomp : RivalCompletion (rangeProfile m.type_nonempty φ) j (f y) (fun _ => b) := by
        refine ⟨hb, ?_⟩
        intro k hk
        rcases hi k with rfl | rfl
        · exact ⟨z, rfl⟩
        · exact (hk rfl).elim
      have h₁ := (hv _ hcomp).trans hle
      change (score 0 true true : ℝ) ≤ (score 0 (o i).down (o j).down : ℝ) at h₁
      rw [ho.1, hx] at h₁
      cases hc : (o i).down <;> norm_num [score, hc] at h₁
    rw [avg]
    cases hx : (f x).down <;> cases hy : (f y).down <;> norm_num [m, j, hx, hy, show x.down ≠ 1 by decide, show y.down = 1 from rfl]
    exact no hx hy
  have good (k : I) (f : X → O k) (_ : P1Feasible m k (rangeProfile m.type_nonempty ψ) f) :
      directValue m k f ≤ directValue m k (ψ k) := by
    rcases hi k with rfl | rfl
    · rw [pψi]; exact bound f
    · rw [pψ, avg]
      cases hx : (f x).down <;> cases hy : (f y).down <;> norm_num [m, j, hx, hy, show x.down ≠ 1 by decide, show y.down = 1 from rfl]
  obtain ⟨e, he, hval⟩ := implementFinite m φ maxφ bad
  obtain ⟨e', _, hval'⟩ := implementFinite m ψ maxψ good
  have hcard : Cardinal.mk I = 2 := by simp [I]
  have hideal : HasTypeIndependentUniqueIdeal m i a := by
    rintro t ⟨_|_⟩ <;> norm_num [m, i, a]
  have hni : NonIndifference m := by
    intro t o p hne he
    have table : ∀ u : Fin 3, ∀ c d e f : Bool, score u c d = score u e f → c = e ∧ d = f := by decide
    change (score t.down (o i).down (o j).down : ℝ) = (score t.down (p i).down (p j).down : ℝ) at he
    have hh := table t.down (o i).down (o j).down (p i).down (p j).down (by exact_mod_cast he)
    apply hne
    funext k
    rcases hi k with rfl | rfl
    · exact ULift.ext _ _ hh.1
    · exact ULift.ext _ _ hh.2
  apply ((h m).2 hcard ⟨i, a, hideal⟩).2 hni e he
  refine ⟨e', ?_, j, ?_⟩
  · intro k
    rw [hval, pφ, hval']
    rcases hi k with rfl | rfl
    · exact pψi.ge
    · rw [pψ]; norm_num
  · rw [hval, pφ, hval', pψ]; norm_num

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O),
    (∀ e : Equilibrium m,
      Cardinal.mk T = 1 → ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
    (Cardinal.mk ι = 2 →
      (∃ i ideal, HasTypeIndependentUniqueIdeal m i ideal) →
      (∀ e : Equilibrium m, ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
      (NonIndifference m → ∀ e : Equilibrium m,
        IsInducedMenuProfile m e.menus → ParetoOptimal e))) :=
  uniformCounterexample.{0, 0, 0}
