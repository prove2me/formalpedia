-- Prove2me | solution 1 for SellSuppInfo.three_type_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:21:22.839748+00:00
-- url     : https://prove2.me/submissions/74ae8a8f-68e1-4791-8788-e88e3bdce805

import Theorems.hex_42.hex_bb.Thm_SellSuppInfo_unitInterval_section_split
import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
open SellSuppInfo MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
variable {Ω A : Type*} [Fintype Ω] [Fintype A]
private theorem volume_partition {K : Type*} [Fintype K] (cells : K → Set unitInterval)
    (hm : ∀ k, MeasurableSet (cells k)) (hd : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (s : Set unitInterval) (hs : MeasurableSet s) (ht : ∀ x ∈ s, ∃ k, x ∈ cells k) :
    ∑ k, volume.real (s ∩ cells k) = volume.real s := by
  have hu : ⋃ k ∈ (Finset.univ : Finset K), s ∩ cells k = s := by
    ext x
    rw [Set.mem_iUnion₂]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => by obtain ⟨k,hk⟩ := ht x h; exact ⟨k,Finset.mem_univ _,h,hk⟩⟩
  rw [← measureReal_biUnion_finset,hu]
  · intro j _ k _ hjk
    exact (hd hjk).mono inter_subset_right inter_subset_right
  · exact fun k _ => hs.inter (hm k)

private def labelCell {J : Type*} (L : Ω × unitInterval → J) (j : J) :
    Set (Ω × unitInterval) := {x | L x = j}

private theorem signal_of_labels {J : Type*} [Fintype J] (L : Ω × unitInterval → J)
    (hm : ∀ j, SectionsMeasurable (labelCell L j)) :
    ∃ σ : Signal Ω, ∀ (g : Set (Ω × unitInterval) → ℝ), g ∅ = 0 →
      ∑ s ∈ σ.msgs, g s = ∑ j, g (labelCell L j) := by
  classical
  let K := Finset.univ.filter (fun j => (labelCell L j).Nonempty)
  let P := K.image (labelCell L)
  have inj : Set.InjOn (labelCell L) (K : Set _) := by
    intro i hi j _ he
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
    have hx' : x ∈ labelCell L j := he ▸ hx
    exact hx.symm.trans hx'
  refine ⟨⟨P,?_⟩,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(Finset.mem_filter.mp hj).2,hm j⟩
    · intro p hp q hq hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact disjoint_left.mpr fun x hx hy => hn (congrArg _ (hx.symm.trans hy))
    · apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨L x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩,rfl⟩,rfl⟩
  · intro g hg
    change ∑ s ∈ K.image _, g s = _
    rw [Finset.sum_image inj]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hj'
    have hem : labelCell L j = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hj' (Finset.mem_filter.mpr ⟨hj,h⟩))
    rw [hem,hg]

private theorem sum_inter (π : Signal Ω) (s : Set (Ω × unitInterval))
    (hs : SectionsMeasurable s) (ω : Ω) :
    ∑ p ∈ π.msgs, condProb (s ∩ p) ω = condProb s ω := by
  let f := fun p : Set (Ω × unitInterval) => sec (s ∩ p) ω
  have dis : (π.msgs : Set _).PairwiseDisjoint f := by
    intro p hp q hq hn
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (π.isPartition.2.1 hp hq hn) hx.2 hy.2
  have eqn : ⋃ p ∈ π.msgs, f p = sec s ω := by
    ext x
    have hall := Set.eq_univ_iff_forall.mp π.isPartition.2.2 (ω,x)
    simp only [Set.mem_iUnion,exists_prop] at hall ⊢
    obtain ⟨p,hp,hx⟩ := hall
    exact ⟨fun ⟨_,_,h⟩ => h.1,fun h => ⟨p,hp,h,hx⟩⟩
  change (∑ p ∈ π.msgs, volume.real (f p)) = volume.real (sec s ω)
  rw [← eqn,measureReal_biUnion_finset dis (fun p hp => (hs ω).inter ((π.isPartition.1 p hp).2 ω))]

private theorem total (π : Signal Ω) (ω : Ω) : ∑ p ∈ π.msgs, condProb p ω = 1 := by
  have h := sum_inter π Set.univ (fun _ => MeasurableSet.univ) ω
  simpa [condProb,sec] using h

private theorem best_le (D : DecisionProblem Ω A) (ω : Ω) (b : A) :
    D.u b ω ≤ D.u (D.aStar ω) ω := by
  by_cases h : b = D.aStar ω
  · rw [h]
  · exact (D.aStar_unique _ _ h).le

private structure Experiment (Ω K : Type*) [Fintype Ω] where
  label : Ω × unitInterval → K
  state : K → Ω
  pure : ∀ p, state (label p) = p.1
  meas : ∀ k, SectionsMeasurable (labelCell label k)

private def mass {K : Type*} (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (p : Set (Ω × unitInterval)) (k : K) : ℝ :=
  D.μ0 (E.state k) * condProb (labelCell E.label k ∩ p) (E.state k)

private def baseMass {K : Type*} (D : DecisionProblem Ω A) (E : Experiment Ω K) (k : K) :=
  mass D E univ k

private theorem mass_sum {K : Type*} (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (σ : Signal Ω) (k : K) : ∑ p ∈ σ.msgs, mass D E p k = baseMass D E k := by
  simp only [mass, baseMass, inter_univ,← Finset.mul_sum,sum_inter σ _ (E.meas k)]

private theorem cell_mass {K : Type*} (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (p : Set (Ω × unitInterval)) (k : K) (u : Ω → ℝ) :
    (∑ ω, D.μ0 ω * condProb (labelCell E.label k ∩ p) ω * u ω) =
    mass D E p k * u (E.state k) := by
  rw [Finset.sum_eq_single (E.state k)]
  · rfl
  · intro ω _ hne
    have emp : sec (labelCell E.label k ∩ p) ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => hne ((E.pure (ω,x)).symm.trans (congrArg E.state hx.1))
    simp [condProb,emp]
  · simp

private theorem split_eval {K J : Type*} [Fintype K] [DecidableEq J]
    (D : DecisionProblem Ω A) (E : Experiment Ω K) (g : K → J) (j : J)
    (p : Set (Ω × unitInterval)) (hp : SectionsMeasurable p) (u : Ω → ℝ) :
    (∑ ω, D.μ0 ω * condProb (p ∩ labelCell (g ∘ E.label) j) ω * u ω) =
    ∑ k, if g k = j then mass D E p k * u (E.state k) else 0 := by
  classical
  have slices (ω : Ω) : condProb (p ∩ labelCell (g ∘ E.label) j) ω =
      ∑ k, if g k = j then condProb (labelCell E.label k ∩ p) ω else 0 := by
    let s := sec (p ∩ labelCell (g ∘ E.label) j) ω
    have union : sec (labelCell (g ∘ E.label) j) ω = ⋃ k ∈ Finset.univ.filter (fun k => g k = j),
        sec (labelCell E.label k) ω := by
      ext x
      simp only [Set.mem_iUnion,exists_prop,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨k,h,hx⟩ => (congrArg g hx).trans h⟩
    have hs : MeasurableSet s := (hp ω).inter (show MeasurableSet (sec (labelCell (g ∘ E.label) j) ω) by rw [union]; exact Finset.measurableSet_biUnion _ (fun k _ => E.meas k ω))
    have h := volume_partition (fun k => sec (labelCell E.label k) ω) (fun k => E.meas k ω)
      (fun i t hit => disjoint_left.mpr fun x hx hy => hit (hx.symm.trans hy)) s hs
      (fun x _ => ⟨E.label (ω,x),rfl⟩)
    apply h.symm.trans
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : g k = j
    · rw [if_pos he]
      change volume.real _ = volume.real _
      congr 1
      ext x
      exact ⟨fun ⟨⟨hx,_⟩,hy⟩ => ⟨hy,hx⟩,fun ⟨hy,hx⟩ => ⟨⟨hx,(congrArg g hy).trans he⟩,hy⟩⟩
    · rw [if_neg he]
      have emp : s ∩ sec (labelCell E.label k) ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x hx => he ((congrArg g hx.2).symm.trans hx.1.2)
      simp [emp]
  simp_rw [slices,← Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => cell_mass D E p k u

private theorem label_meas {K J : Type*} [Fintype K] (E : Experiment Ω K) (g : K → J)
    (j) : SectionsMeasurable (labelCell (g ∘ E.label) j) := by
  classical
  intro ω
  have eqn : sec (labelCell (g ∘ E.label) j) ω = ⋃ k ∈ Finset.univ.filter (fun k => g k = j),
        sec (labelCell E.label k) ω := by
    ext x
    simp only [Set.mem_iUnion,exists_prop,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨k,h,hx⟩ => (congrArg g hx).trans h⟩
  rw [eqn]
  exact Finset.measurableSet_biUnion _ fun k _ => E.meas k ω

private def eval {K J : Type*} [Fintype K] (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (g : K → J) (p : Set (Ω × unitInterval)) (r : J → A) :=
  ∑ k, mass D E p k * D.u (r (g k)) (E.state k)

private def score {K J : Type*} [Fintype K] (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (g : K → J) (p : Set (Ω × unitInterval)) (j : J) (a : A) : ℝ :=
  ∑ k, if g k = j then mass D E p k * D.u a (E.state k) else 0

private theorem group_value {K J : Type*} [Fintype K] [Fintype J] [Nonempty A]
    (D : DecisionProblem Ω A) (E : Experiment Ω K) (g : K → J) (r : J → A)
    (hr : ∀ j a, score D E g univ j a ≤ score D E g univ j (r j)) :
    ∃ π : Signal Ω, U D π = eval D E g univ r ∧
      (∀ (σ : Signal Ω) (b : Set (Ω × unitInterval) → J → A),
        (∑ p ∈ σ.msgs, eval D E g p (b p)) ≤ Ujoin D σ π) ∧
      ∀ σ : Signal Ω, ∃ b : Set (Ω × unitInterval) → J → A,
        (∑ p ∈ σ.msgs, eval D E g p (b p)) = Ujoin D σ π := by
  classical
  obtain ⟨π,hπ⟩ := signal_of_labels (g ∘ E.label) (label_meas E g)
  have split (p) (hp : SectionsMeasurable p) (j a) :
      score D E g p j a = payoffAt D (p ∩ labelCell (g ∘ E.label) j) a :=
    (split_eval D E g j p hp (D.u a)).symm
  have seqn (p) (b : J → A) : eval D E g p b = ∑ j, score D E g p j (b j) := by
    unfold eval score; rw [Finset.sum_comm]; simp
  have eqn (p) : ∑ s ∈ π.msgs, msgValue D (p ∩ s) = ∑ j, msgValue D (p ∩ labelCell (g ∘ E.label) j) :=
    hπ _ (by simp [msgValue,payoffAt,condProb,sec])
  have attained (p) (hp : SectionsMeasurable p) (b : J → A)
      (hr : ∀ j a, score D E g p j a ≤ score D E g p j (b j)) :
      eval D E g p b = ∑ s ∈ π.msgs, msgValue D (p ∩ s) := by
    rw [seqn,eqn]
    apply Finset.sum_congr rfl
    intro j _
    rw [split p hp]
    apply le_antisymm (le_ciSup (Set.finite_range _).bddAbove _)
    apply ciSup_le
    intro a
    simpa only [split p hp] using hr j a
  refine ⟨π,by simpa [U] using (attained univ (fun _ => MeasurableSet.univ) r hr).symm,?_,?_⟩
  · intro σ b
    apply Finset.sum_le_sum
    intro p hp
    rw [eqn,seqn]
    apply Finset.sum_le_sum
    intro j _
    rw [split p (σ.isPartition.1 p hp).2]
    exact le_ciSup (Set.finite_range _).bddAbove _
  · intro σ
    have opt (p : Set (Ω × unitInterval)) (j : J) : ∃ a, ∀ c, score D E g p j c ≤ score D E g p j a := by
      obtain ⟨a,_,h⟩ := Finset.univ.exists_max_image (score D E g p j) Finset.univ_nonempty
      exact ⟨a,fun c => h c (Finset.mem_univ _)⟩
    choose b hb using opt
    exact ⟨b,Finset.sum_congr rfl fun p hp => attained p (σ.isPartition.1 p hp).2 (b p) (hb p)⟩

private theorem full_eq {K : Type*} [Fintype K] (D : DecisionProblem Ω A) (E : Experiment Ω K) :
    Ubar D = ∑ k, baseMass D E k * D.u (D.aStar (E.state k)) (E.state k) := by
  have h := split_eval D E (fun _ => ()) () univ (fun _ => MeasurableSet.univ)
    (fun ω => D.u (D.aStar ω) ω)
  simpa [Ubar,baseMass,labelCell,condProb,sec] using h

private theorem purity {K J : Type*} [Fintype K] (D : DecisionProblem Ω A) (E : Experiment Ω K)
    (g : K → J) (σ : Signal Ω) (b : Set (Ω × unitInterval) → J → A)
    (h : ∑ p ∈ σ.msgs, eval D E g p (b p) = Ubar D) :
    ∀ p ∈ σ.msgs, ∀ k, 0 < mass D E p k → b p (g k) = D.aStar (E.state k) := by
  let loss := fun p k => mass D E p k * (D.u (D.aStar (E.state k)) (E.state k) - D.u (b p (g k)) (E.state k))
  have nn (p k) : 0 ≤ loss p k := mul_nonneg (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
    (sub_nonneg.mpr (best_le ..))
  have zero : ∑ p ∈ σ.msgs, ∑ k, loss p k = 0 := by
    simp only [loss,mul_sub,Finset.sum_sub_distrib]
    rw [sub_eq_zero,Finset.sum_comm]
    simp_rw [← Finset.sum_mul,mass_sum,← full_eq]
    exact h.symm
  intro p hp k hk
  have hz := Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Finset.sum_nonneg (fun k _ => nn p k)) |>.mp zero p hp
  have hz' := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn p k) |>.mp hz k (Finset.mem_univ _)
  by_contra hn
  exact (mul_pos hk (sub_pos.mpr (D.aStar_unique _ _ hn))).ne' hz'

private theorem split_parts {J : Type*} (ids : Finset J) (hids : ids.Nonempty)
    (s : Set unitInterval) (hs : MeasurableSet s) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∑ j ∈ ids, w j = volume.real s) :
    ∃ t : J → Set unitInterval,
      (∀ j ∈ ids, MeasurableSet (t j) ∧ volume.real (t j) = w j) ∧
      (ids : Set J).PairwiseDisjoint t ∧ (⋃ j ∈ ids, t j) = s := by
  classical
  induction ids using Finset.induction_on generalizing s with
  | empty => simp at hids
  | @insert i ids hi ih =>
    by_cases he : ids.Nonempty
    · rw [Finset.sum_insert hi] at hm
      have hle : w i ≤ volume.real s := by linarith [Finset.sum_nonneg (s := ids) (fun j _ => hw j)]
      obtain ⟨e,hes,hem,hew⟩ := unitInterval_section_split s hs (w i) (hw i) hle
      have hrest : ∑ j ∈ ids, w j = volume.real (s \ e) := by rw [measureReal_sdiff hes hem,hew]; linarith
      obtain ⟨t,ht,hd,hu⟩ := ih he (s \ e) (hs.diff hem) hrest
      let t' := Function.update t i e
      have hsub {j} (hj : j ∈ ids) : t j ⊆ s \ e := hu ▸ subset_biUnion_of_mem hj
      refine ⟨t',?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa [t'] using And.intro hem hew
        · simpa [t',Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using ht j hj
      · intro j hj k hk hne
        change Disjoint (t' j) (t' k)
        rcases Finset.mem_insert.mp hj with rfl|hj
        · have hk' := (Finset.mem_insert.mp hk).resolve_left hne.symm
          simp only [t',Function.update_self,Function.update_of_ne hne.symm]
          exact disjoint_left.mpr fun x hx hy => (hsub hk' hy).2 hx
        · rcases Finset.mem_insert.mp hk with rfl|hk
          · simp only [t',Function.update_self,Function.update_of_ne hne]
            exact disjoint_left.mpr fun x hx hy => (hsub ((Finset.mem_insert.mp hj).resolve_left hne) hx).2 hy
          · simpa [t',Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
              Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] using (show Disjoint (t j) (t k) from hd hj hk hne)
      · have htu : ⋃ j ∈ ids, t' j = s \ e := by
          rw [← hu]
          exact iUnion₂_congr fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
        rw [Finset.set_biUnion_insert,htu,show t' i = e from Function.update_self ..,union_diff_cancel hes]
    · have h := Finset.not_nonempty_iff_eq_empty.mp he
      subst ids
      refine ⟨fun _ => s,?_,?_,?_⟩ <;> simp_all

private theorem realize_finite {K : Type*} [Fintype K] (D : DecisionProblem Ω A)
    (w : K → Ω) (onto : Function.Surjective w) (m : K → ℝ) (hm : ∀ k, 0 ≤ m k)
    (hs : ∀ ω, ∑ k ∈ Finset.univ.filter (fun k => w k = ω), m k = D.μ0 ω) :
    ∃ E : Experiment Ω K, E.state = w ∧ ∀ k, baseMass D E k = m k := by
  classical
  let Kω := fun ω => Finset.univ.filter (fun k => w k = ω)
  have ne (ω) : (Kω ω).Nonempty := by
    obtain ⟨k,hk⟩ := onto ω
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have ex (ω) := split_parts (Kω ω) (ne ω) univ MeasurableSet.univ
    (fun k => m k / D.μ0 ω) (fun k => div_nonneg (hm k) (D.μ0_pos _).le)
    (by rw [← Finset.sum_div,hs,div_self (D.μ0_pos _).ne']; simp)
  choose t ht hd hu using ex
  have cover (p : Ω × unitInterval) : ∃ k ∈ Kω p.1, p.2 ∈ t p.1 k := by
    simpa only [Set.mem_iUnion,exists_prop] using (show p.2 ∈ ⋃ k ∈ Kω p.1, t p.1 k by rw [hu]; trivial)
  let L := fun p => (cover p).choose
  have hK (p) : L p ∈ Kω p.1 := (cover p).choose_spec.1
  have pure (p) : w (L p) = p.1 := (Finset.mem_filter.mp (hK p)).2
  have eqn (ω k) : sec (labelCell L k) ω = if w k = ω then t ω k else ∅ := by
    ext x
    by_cases h : w k = ω
    · rw [if_pos h]
      change L (ω,x) = k ↔ _
      constructor
      · intro hk; exact hk ▸ (cover (ω,x)).choose_spec.2
      · intro hx
        by_contra hk
        exact disjoint_left.mp (hd ω (hK _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hk)
          (cover (ω,x)).choose_spec.2 hx
    · rw [if_neg h]
      exact ⟨fun hk => h ((congrArg w hk).symm.trans (pure _)),False.elim⟩
  refine ⟨⟨L,w,pure,fun k ω => ?_⟩,rfl,?_⟩
  · rw [eqn]; split_ifs with h
    · exact (ht ω k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).1
    · exact MeasurableSet.empty
  · intro k
    change D.μ0 (w k) * condProb (labelCell L k ∩ univ) (w k) = m k
    rw [inter_univ]
    change D.μ0 (w k) * volume.real (sec (labelCell L k) (w k)) = m k
    rw [eqn,if_pos rfl,(ht _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)).2]
    field_simp [(D.μ0_pos (w k)).ne']

private abbrev Kinds (Ω : Type*) := Fin 4 ⊕ Ω
private abbrev Reports (Ω : Type*) := Bool ⊕ Ω
private def group (v : Fin 4 → Bool) : Kinds Ω → Reports Ω := Sum.map v id
private def rule (D : DecisionProblem Ω A) (a b : A) : Reports Ω → A :=
  Sum.elim (fun flag => if flag then b else a) D.aStar

private theorem extend_masses (D : DecisionProblem Ω A) (w : Fin 4 → Ω) (m : Fin 4 → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hcap : ∀ ω, ∑ i, (if w i = ω then m i else 0) ≤ D.μ0 ω) :
    ∃ E : Experiment Ω (Kinds Ω), (∀ i, E.state (.inl i) = w i) ∧
      (∀ ω, E.state (.inr ω) = ω) ∧ ∀ i, baseMass D E (.inl i) = m i := by
  classical
  let rem := fun ω => D.μ0 ω - ∑ i, if w i = ω then m i else 0
  let st : Kinds Ω → Ω := Sum.elim w id
  let ms : Kinds Ω → ℝ := Sum.elim m rem
  have marg (ω) : ∑ k ∈ Finset.univ.filter (fun k => st k = ω), ms k = D.μ0 ω := by
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    change (∑ k, if w k = ω then m k else 0) + (∑ v : Ω, if v = ω then rem v else 0) = _
    rw [Finset.sum_eq_single ω (f := fun v : Ω => if v = ω then rem v else 0)]
    · simp [rem]
    · intro v _ hv; simp [hv]
    · simp
  obtain ⟨E,he,hv⟩ := realize_finite D st (fun ω => ⟨.inr ω,rfl⟩) ms
    (fun k => by cases k with | inl i => exact hm i | inr ω => exact sub_nonneg.mpr (hcap ω)) marg
  exact ⟨E,fun i => he ▸ rfl,fun ω => he ▸ rfl,fun i => hv (.inl i)⟩

private theorem stable {A : Type*} [Fintype A] (F : A → ℝ → ℝ)
    (b : A) (hc : ∀ a, ContinuousAt (F a) 0)
    (hu : ∀ a, a ≠ b → F a 0 < F b 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, F a t ≤ F b t := by
  apply Filter.eventually_all.mpr
  intro a
  by_cases h : a = b
  · simp [h]
  · exact (((hc a).eventually_lt (hc b) (hu a h)).mono fun _ h' => h'.le).filter_mono nhdsWithin_le_nhds

private def v1 : Fin 4 → Bool := ![false,true,true,true]
private def v2 : Fin 4 → Bool := ![false,false,true,true]
private def v3 : Fin 4 → Bool := ![false,true,true,false]

private theorem finite_types (D : DecisionProblem Ω A) (w₁ w₂ w₃ : Ω) :
    ∃ (E : Experiment Ω (Kinds Ω)),
      (∀ k : Fin 4, E.state (.inl k) = ![w₁,w₂,w₂,w₃] k) ∧
      (∀ ω, E.state (.inr ω) = ω) ∧
      (0 < baseMass D E (.inl 3)) ∧
      (∀ j a, score D E (group v1) univ j a ≤ score D E (group v1) univ j (rule D (D.aStar w₁) (D.aStar w₂) j)) ∧
      (∀ j a, score D E (group v2) univ j a ≤ score D E (group v2) univ j (rule D (D.aStar w₂) (D.aStar w₂) j)) ∧
      (∀ j a, score D E (group v3) univ j a ≤ score D E (group v3) univ j (rule D (D.aStar w₁) (D.aStar w₂) j)) := by
  classical
  let f1 := fun a (t : ℝ) => t * D.u a w₁ + D.u a w₂
  let f2 := fun a (t : ℝ) => D.u a w₂ + t^2 * D.u a w₃
  let f3 := fun a (t : ℝ) => 2 * D.u a w₂ + t^2 * D.u a w₃
  let f4 := fun a (t : ℝ) => D.u a w₁ + t * D.u a w₃
  have e1 := stable f1 (D.aStar w₂) (fun a => by dsimp [f1]; fun_prop)
    (fun a h => by simpa [f1] using D.aStar_unique w₂ a h)
  have e2 := stable f2 (D.aStar w₂) (fun a => by dsimp [f2]; fun_prop)
    (fun a h => by simpa [f2] using D.aStar_unique w₂ a h)
  have e3 := stable f3 (D.aStar w₂) (fun a => by dsimp [f3]; fun_prop)
    (fun a h => by simpa [f3] using (mul_lt_mul_of_pos_left (D.aStar_unique w₂ a h) (by norm_num : (0:ℝ)<2)))
  have e4 := stable f4 (D.aStar w₁) (fun a => by dsimp [f4]; fun_prop)
    (fun a h => by simpa [f4] using D.aStar_unique w₁ a h)
  obtain ⟨t,ht,ht',h1,h2,h3,h4⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧
    (∀ a, f1 a t ≤ f1 (D.aStar w₂) t) ∧ (∀ a, f2 a t ≤ f2 (D.aStar w₂) t) ∧
    (∀ a, f3 a t ≤ f3 (D.aStar w₂) t) ∧ (∀ a, f4 a t ≤ f4 (D.aStar w₁) t) by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),e1,e2,e3,e4]
        with x hx hx' g1 g2 g3 g4
      exact ⟨hx,hx',g1,g2,g3,g4⟩).exists
  haveI : Nonempty Ω := ⟨w₁⟩
  obtain ⟨wmin,_,hmin⟩ := Finset.univ.exists_min_image D.μ0 Finset.univ_nonempty
  let r := D.μ0 wmin / 4
  have hr : 0 < r := div_pos (D.μ0_pos _) (by norm_num)
  let m : Fin 4 → ℝ := ![r*t,r,r,r*t^2]
  let w : Fin 4 → Ω := ![w₁,w₂,w₂,w₃]
  have mpos (i) : 0 ≤ m i := by fin_cases i <;> simp [m] <;> positivity
  have mbound (ω : Ω) : ∑ i, (if w i = ω then m i else 0) ≤ D.μ0 ω := by
    calc
      _ ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by split <;> simp [mpos]
      _ ≤ 4*r := by
        simp [Fin.sum_univ_four,m]
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ht'.le),mul_nonneg hr.le
          (show 0 ≤ 1-t^2 by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht'.le)])]
      _ ≤ _ := by dsimp [r]; linarith only [hmin ω (Finset.mem_univ _)]
  obtain ⟨E,hs,hs',hm⟩ := extend_masses D w m mpos mbound
  have hmass (k) : mass D E univ (.inl k) = m k := hm k
  refine ⟨E,hs,hs',?_,?_,?_,?_⟩
  · rw [hm]; change 0 < r*t^2; positivity
  all_goals
    intro j a
    cases j with
    | inr ω =>
      unfold score
      apply Finset.sum_le_sum
      rintro (i|v) _
      · simp [group]
      · by_cases eq : v = ω
        · subst v
          simp [group,rule,hs']
          exact mul_le_mul_of_nonneg_left (best_le D ω a) (mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg)
        · simp [group,eq]
    | inl flag =>
      cases flag
      all_goals
        simp only [score,Fintype.sum_sum_type,Fin.sum_univ_four,group,Sum.map_inl,Sum.map_inr,
          Sum.inl.injEq,Sum.inr_ne_inl,if_false,Finset.sum_const_zero,add_zero,rule,Sum.elim_inl]
        simp [v1,v2,v3,hmass,hs,w,m]
      all_goals
        first
        | exact mul_le_mul_of_nonneg_left (best_le ..) (by positivity)
        | apply add_le_add <;> exact mul_le_mul_of_nonneg_left (best_le ..) (by positivity)
        | have h := mul_le_mul_of_nonneg_left (h1 a) hr.le; dsimp [f1] at h; linarith only [h]
        | have h := mul_le_mul_of_nonneg_left (h2 a) hr.le; dsimp [f2] at h; linarith only [h]
        | have h := mul_le_mul_of_nonneg_left (h3 a) hr.le; dsimp [f3] at h; linarith only [h]
        | have h := mul_le_mul_of_nonneg_left (h4 a) (mul_pos hr ht).le; dsimp [f4] at h; linarith only [h]

private theorem sum_eval {K J : Type*} [Fintype K] (D : DecisionProblem Ω A)
    (E : Experiment Ω K) (σ : Signal Ω) (g : K → J) (r : J → A) :
    ∑ p ∈ σ.msgs, eval D E g p r = eval D E g univ r := by
  unfold eval
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,mass_sum,baseMass]

private theorem obstruction (D : DecisionProblem Ω A) (x y z : Ω)
    (h12 : D.u (D.aStar x) z < D.u (D.aStar y) z)
    (h23 : D.u (D.aStar y) z < D.u (D.aStar z) z) :
    ∃ π₁ π₂ π₃ : Signal Ω, ∀ σ : Signal Ω, Ujoin D σ π₁ = Ubar D →
      Ubar D - U D π₁ < V D σ π₂ ∨ Ubar D - U D π₁ < V D σ π₃ := by
  classical
  haveI : Nonempty A := ⟨D.aStar x⟩
  obtain ⟨E,hs,hr,hm,ho1,ho2,ho3⟩ := finite_types D x y z
  let a := D.aStar x
  let b := D.aStar y
  let c := D.aStar z
  let r₁ := rule D a b
  let r₂ := rule D b b
  let r₃ := rule D a b
  obtain ⟨π₁,hu1,_,opt⟩ := group_value D E (group v1) r₁ ho1
  obtain ⟨π₂,hu2,lb2,_⟩ := group_value D E (group v2) r₂ ho2
  obtain ⟨π₃,hu3,lb3,_⟩ := group_value D E (group v3) r₃ ho3
  have wtp : Ubar D - U D π₁ = baseMass D E (.inl 3) * (D.u c z - D.u b z) := by
    rw [hu1,full_eq D E]
    simp [eval,Fintype.sum_sum_type,Fin.sum_univ_four,group,rule,r₁,a,b,c,v1,hs,hr,baseMass]
    ring
  refine ⟨π₁,π₂,π₃,?_⟩
  intro σ he
  obtain ⟨act,hact⟩ := opt σ
  have pur := purity D E (group v1) σ act (hact.trans he)
  let m := fun p (i : Fin 4) => mass D E p (.inl i)
  have nn (p i) : 0 ≤ m p i := mul_nonneg (D.μ0_pos _).le ENNReal.toReal_nonneg
  have sep (p) (hp : p ∈ σ.msgs) (red : 0 < m p 3) : m p 1 = 0 ∧ m p 2 = 0 := by
    have hred := pur p hp (.inl 3) red
    have hb : b ≠ c := fun h => h23.ne (congrArg (fun a => D.u a z) h)
    constructor <;> apply le_antisymm _ (nn ..) <;> by_contra! hn
    all_goals
      first | have hh := pur p hp (.inl 1) hn | have hh := pur p hp (.inl 2) hn
      simp [hs,group,v1] at hred hh
      exact hb (hh.symm.trans hred)
  have ab : a ≠ b := fun h => h12.ne (congrArg (fun a => D.u a z) h)
  have gain1 : 0 < D.u a x - D.u b x := sub_pos.mpr (D.aStar_unique x b ab.symm)
  have total3 : ∑ p ∈ σ.msgs, m p 3 = baseMass D E (.inl 3) := mass_sum .. 
  by_cases hboth : ∃ p ∈ σ.msgs, 0 < m p 3 ∧ 0 < m p 0
  · left
    let r := fun p => if 0 < m p 3 then rule D a c else r₂
    let extra := fun p => if 0 < m p 3 then m p 0 * (D.u a x - D.u b x) else 0
    have localGain (p) (hp : p ∈ σ.msgs) :
        eval D E (group v2) p (r p) - eval D E (group v2) p r₂ =
        m p 3 * (D.u c z - D.u b z) + extra p := by
      by_cases red : 0 < m p 3
      · obtain ⟨hm1,hm2⟩ := sep p hp red
        change mass D E p (.inl 1) = 0 at hm1
        change mass D E p (.inl 2) = 0 at hm2
        simp [r,extra,red,eval,Fintype.sum_sum_type,Fin.sum_univ_four,group,v2,rule,r₂,hs,hr,m,hm1,hm2]
        ring
      · simp [r,extra,red,show m p 3 = 0 from le_antisymm (le_of_not_gt red) (nn ..)]
    have pos : 0 < ∑ p ∈ σ.msgs, extra p := by
      obtain ⟨p,hp,red,h0⟩ := hboth
      have en (q) : 0 ≤ extra q := by
        dsimp [extra]
        split
        · exact mul_nonneg (nn q 0) gain1.le
        · exact le_rfl
      exact Finset.sum_pos' (fun q _ => en q) ⟨p,hp,by simpa [extra,red] using mul_pos h0 gain1⟩
    have h := Finset.sum_congr rfl localGain
    rw [Finset.sum_sub_distrib,sum_eval,Finset.sum_add_distrib,← Finset.sum_mul,total3] at h
    rw [wtp,V,hu2]
    linarith only [h,lb2 σ r,pos]
  · right
    let r := fun p => if 0 < m p 3 then rule D c b else r₃
    have localGain (p) (hp : p ∈ σ.msgs) :
        eval D E (group v3) p (r p) - eval D E (group v3) p r₃ =
        m p 3 * (D.u c z - D.u a z) := by
      by_cases red : 0 < m p 3
      · have h0 : m p 0 = 0 := le_antisymm (le_of_not_gt (fun h0 => hboth ⟨p,hp,red,h0⟩)) (nn ..)
        change mass D E p (.inl 0) = 0 at h0
        simp [r,red,eval,Fintype.sum_sum_type,Fin.sum_univ_four,group,v3,rule,r₃,hs,hr,m,h0]
        ring
      · simp [r,red,show m p 3 = 0 from le_antisymm (le_of_not_gt red) (nn ..)]
    have h := Finset.sum_congr rfl localGain
    rw [Finset.sum_sub_distrib,sum_eval,← Finset.sum_mul,total3] at h
    rw [wtp,V,hu3]
    have hg := mul_lt_mul_of_pos_left (sub_lt_sub_left h12 (D.u c z)) hm
    linarith only [h,lb3 σ r,hg]

theorem solution (D : DecisionProblem Ω A) (hs : Function.Surjective D.aStar) (hn : ¬ MatchingUtility D) :
    ∃ π₁ π₂ π₃ : Signal Ω, ∀ σ : Signal Ω, Ujoin D σ π₁ = Ubar D →
      Ubar D - U D π₁ < V D σ π₂ ∨ Ubar D - U D π₁ < V D σ π₃ := by
  classical
  unfold MatchingUtility at hn
  push_neg at hn
  obtain ⟨z,a,b,ha,hb,hne⟩ := hn
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  rcases lt_or_gt_of_ne hne with h|h
  · exact obstruction D x y z h (D.aStar_unique z _ hb)
  · exact obstruction D y x z h (D.aStar_unique z _ ha)
