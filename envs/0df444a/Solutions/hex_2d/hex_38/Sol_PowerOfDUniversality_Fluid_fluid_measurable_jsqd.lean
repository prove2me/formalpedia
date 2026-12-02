-- Prove2me | solution 1 for PowerOfDUniversality.Fluid.fluid_measurable_jsqd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:43:38.995982+00:00
-- url     : https://prove2.me/submissions/05bf51c2-385a-4f89-85a2-3dee65b16c7f

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.MeasAux

open PowerOfDUniversality.Fluid

instance : MeasurableSpace Ensemble := ⊤

instance : MeasurableSingletonClass Ensemble := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : Countable Ensemble := by
  have : Function.Injective (fun e : Ensemble => (e.Q, e.L)) := by
    intro e e' h
    cases e; cases e'
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  exact this.countable

lemma measurable_of_ensemble {α : Type*} [MeasurableSpace α] (f : Ensemble → α) :
    Measurable f := fun _ _ => MeasurableSpace.measurableSet_top

/-- `sInf` of a measurably-defined set of naturals. -/
lemma measurable_sInf_nat {X : Type*} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ c, MeasurableSet {x | p x c}) : Measurable (fun x => sInf {c | p x c}) := by
  classical
  apply measurable_to_countable'
  intro m
  have : (fun x => sInf {c | p x c}) ⁻¹' {m} =
      ({x | p x m} ∩ ⋂ c ∈ Finset.range m, {x | ¬ p x c}) ∪
        ((⋂ c, {x | ¬ p x c}) ∩ {_x | m = 0}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq,
      mem_iInter, Finset.mem_range]
    constructor
    · intro h
      rcases Set.eq_empty_or_nonempty {c | p x c} with he | hne
      · right
        refine ⟨fun c hc => ?_, ?_⟩
        · have : c ∈ ({c | p x c} : Set ℕ) := hc
          rw [he] at this; exact this
        · rw [he, Nat.sInf_empty] at h; exact h.symm
      · left
        subst h
        exact ⟨Nat.sInf_mem hne, fun c hc => Nat.notMem_of_lt_sInf hc⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply le_antisymm (Nat.sInf_le h1)
        by_contra hlt
        push Not at hlt
        exact h2 _ hlt (Nat.sInf_mem ⟨m, h1⟩)
      · have : {c | p x c} = ∅ := by
          ext c; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact h1 c
        rw [this, Nat.sInf_empty, h2]
  rw [this]
  refine MeasurableSet.union ((hp m).inter ?_) ((MeasurableSet.iInter fun c => (hp c).compl).inter ?_)
  · exact Finset.measurableSet_biInter _ fun c _ => (hp c).compl
  · by_cases h : m = 0
    · simp [h]
    · simp [h]

lemma measurable_labelRank (N c : ℕ) : Measurable (fun u : ℕ → ℝ => labelRank N u c) := by
  classical
  have : (fun u : ℕ → ℝ => labelRank N u c) = fun u =>
      ∑ c' ∈ Finset.Icc 1 N, (if u (c' + 3) < u (c + 3) ∨ (u (c' + 3) = u (c + 3) ∧ c' < c)
        then (1 : ℕ) else 0) := by
    funext u; simp only [labelRank, Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum (M := ℕ) _ fun c' _ => Measurable.ite ?_ measurable_const
    measurable_const
  refine MeasurableSet.union (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)) ?_
  exact MeasurableSet.inter (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
    (MeasurableSet.const (c' < c))

lemma measurable_sampledMin (N d : ℕ) : Measurable (fun u : ℕ → ℝ => sampledMin N d u) := by
  unfold sampledMin
  apply measurable_sInf_nat
  intro c
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter (MeasurableSet.const _) ?_)
  exact measurableSet_lt (measurable_labelRank N c) measurable_const

lemma measurable_uniformPos (N : ℕ) : Measurable (fun u : ℕ → ℝ => uniformPos N (u 2)) := by
  unfold uniformPos
  refine Measurable.min ?_ measurable_const
  exact (Nat.measurable_floor.comp (measurable_const.mul (measurable_pi_apply 2))).add_const _

lemma measurableSet_isArrival' (N : ℕ) (lam : ℝ) :
    MeasurableSet {u : ℕ → ℝ | IsArrival N lam u} :=
  measurableSet_lt (measurable_const.mul (measurable_pi_apply 1)) measurable_const

lemma measurable_step (N : ℕ) (b : ℕ∞) (lam : ℝ) (d j : ℕ) :
    Measurable (fun p : (ℕ → ℝ) × Ensemble => step N b lam (jsqd N d) j p.1 p.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro e
  dsimp only
  unfold step
  refine Measurable.ite (measurableSet_isArrival' N lam) ?_ ?_
  · exact (measurable_from_nat (f := fun c => addItem N b c e)).comp (measurable_sampledMin N d)
  · exact (measurable_from_nat (f := fun c => removeItem N c e)).comp (measurable_uniformPos N)

lemma measurable_Q0_finsupp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) :
    ∀ Q : ℕ →₀ ℕ, MeasurableSet {ω | sys.Q0 ω = Q} := by
  intro Q
  have : {ω | sys.Q0 ω = Q} = ⋂ i, {ω | sys.Q0 ω i = Q i} := by
    ext ω; simp [Finsupp.ext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (sys.measurable_Q0 i) measurable_const

lemma measurable_stateSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) (d n : ℕ) :
    Measurable (fun ω => sys.stateSeq (jsqd N d) ω n) := by
  induction n with
  | zero =>
    apply measurable_to_countable'
    intro e
    have : (fun ω => sys.stateSeq (jsqd N d) ω 0) ⁻¹' {e} = {ω | sys.Q0 ω = e.Q} ∩ {_ω | 0 = e.L} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, System.stateSeq,
        eventState]
      cases e
      simp
    rw [this]
    refine (measurable_Q0_finsupp sys e.Q).inter ?_
    by_cases h : 0 = e.L <;> simp [h]
  | succ n ih =>
    have hm : Measurable (fun ω => sys.marks ω (n + 1)) :=
      measurable_pi_lambda _ fun r => sys.measurable_ξ (n + 1) r
    have : (fun ω => sys.stateSeq (jsqd N d) ω (n + 1)) =
        (fun p : (ℕ → ℝ) × Ensemble => step N b lam (jsqd N d) (n + 1) p.1 p.2) ∘
          (fun ω => (sys.marks ω (n + 1), sys.stateSeq (jsqd N d) ω n)) := by
      funext ω; rfl
    rw [this]
    exact (measurable_step N b lam d (n + 1)).comp (hm.prodMk ih)

lemma sSup_eq_iSup_ite (p : ℕ → Prop) [DecidablePred p] :
    sSup {i | p i} = ⨆ i, (if p i then i else 0) := by
  set f : ℕ → ℕ := fun i => if p i then i else 0 with hf
  by_cases hb : BddAbove {i | p i}
  · obtain ⟨B, hB⟩ := hb
    have hbf : BddAbove (Set.range f) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp only [hf]; split_ifs with h
      · exact hB h
      · exact Nat.zero_le _
    apply le_antisymm
    · apply csSup_le'
      intro i hi
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact le_ciSup hbf i
    · apply ciSup_le
      intro i
      simp only [hf]
      split_ifs with h
      · exact le_csSup ⟨B, hB⟩ h
      · exact Nat.zero_le _
  · have hbf : ¬ BddAbove (Set.range f) := by
      intro ⟨B, hB⟩
      apply hb
      refine ⟨B, fun i hi => ?_⟩
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact hB ⟨i, rfl⟩
    rw [csSup_of_not_bddAbove hb, iSup, csSup_of_not_bddAbove hbf]

lemma measurable_sSup_nat {X : Type*} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ i, MeasurableSet {x | p x i}) : Measurable (fun x => sSup {i | p x i}) := by
  classical
  have : (fun x => sSup {i | p x i}) = fun x => ⨆ i, (if p x i then i else 0) := by
    funext x; exact sSup_eq_iSup_ite (p x)
  rw [this]
  exact Measurable.iSup fun i => Measurable.ite (hp i) measurable_const measurable_const

lemma renewalCount_toNat (X : ℕ → ℝ) (t : ℝ) :
    (BellWilliams2001.ThresholdPolicy.renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold BellWilliams2001.ThresholdPolicy.renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma measurable_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) (t : ℝ) : Measurable (fun ω => sys.count ω t) := by
  have : (fun ω => sys.count ω t) = fun ω =>
      sSup {n | BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) n ≤ t} := by
    funext ω; unfold System.count eventCount; exact renewalCount_toNat _ _
  rw [this]
  apply measurable_sSup_nat
  intro n
  refine measurableSet_le ?_ measurable_const
  unfold BellWilliams2001.ThresholdPolicy.partialSum
  exact Finset.measurable_sum _ (fun i _ => sys.measurable_ξ i 0)

end PowerOfDUniversality.Fluid.MeasAux

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.MeasAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) (d : ℕ) :
    Measurable (fun ω (t : ℝ≥0) => sys.fluid (jsqd N d) ω t) := by
  refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun i => ?_
  have h : Measurable (fun ω => ((sys.stateSeq (jsqd N d) ω (sys.count ω t)).Q i : ℕ)) := by
    have : (fun ω => ((sys.stateSeq (jsqd N d) ω (sys.count ω t)).Q i : ℕ)) =
        (fun p : Ω × ℕ => (sys.stateSeq (jsqd N d) p.1 p.2).Q i) ∘
          (fun ω => (ω, sys.count ω t)) := rfl
    rw [this]
    refine Measurable.comp ?_ (measurable_id.prodMk (measurable_count sys t))
    apply measurable_from_prod_countable_left
    intro n
    exact (measurable_of_ensemble (fun e : Ensemble => e.Q i)).comp (measurable_stateSeq sys d n)
  exact (measurable_from_top.comp h).div_const _
