-- Prove2me | solution 1 for MixedEFM.corollary_footnote_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:35.971069+00:00
-- url     : https://prove2.me/submissions/6f4b947d-31d7-4bd3-85fe-640707c001e4

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

open MixedEFM
noncomputable section

open MeasureTheory Set Filter Topology

variable {Agent : Type} [Fintype Agent] [Nonempty Agent]

private theorem compress {ι : Type} [Fintype ι] (v : ι → Agent → ℝ)
    (w : ι → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    ∃ u : ι → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∑ j, u j * v j i = ∑ j, w j * v j i) ∧
      (Finset.univ.filter fun j => 0 < u j ∧ u j < 1).card ≤ Fintype.card Agent := by
  classical
  let L := fun u : ι → ℝ => ∑ j, u j • v j
  let K := Icc (0 : ι → ℝ) 1 ∩ {u | L u = L w}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (show Continuous L by unfold L; fun_prop) continuous_const)
  have hwK : w ∈ K := ⟨⟨fun j => (hw j).1,fun j => (hw j).2⟩,rfl⟩
  obtain ⟨u,hu⟩ := hK.extremePoints_nonempty ⟨w,hwK⟩
  have hb (j : ι) : u j ∈ Icc (0 : ℝ) 1 := ⟨hu.1.1.1 j,hu.1.1.2 j⟩
  have he : L u = L w := hu.1.2
  refine ⟨u,hb,fun i => ?_,?_⟩
  · simpa [L,Finset.sum_apply] using congrFun he i
  let J := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  suffices LinearIndependent ℝ (fun j : J => v j.val) by
    simpa only [Module.finrank_pi,Fintype.card_coe] using this.fintype_card_le_finrank
  by_contra hlin
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hlin
  let d := fun a => if h : a ∈ J then c ⟨a,h⟩ else 0
  have hd : L d = 0 := by
    calc
      L d = ∑ a ∈ J, d a • v a := (Finset.sum_subset (Finset.subset_univ _)
        (fun a _ ha => by simp [d,ha])).symm
      _ = ∑ a : J, c a • v a.val := by
        rw [← Finset.sum_finset_coe (fun a => d a • v a) J]
        apply Finset.sum_congr rfl
        intro a _; simp [d]
      _ = 0 := hc
  let x := fun t : ℝ => fun a => u a + t * d a
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), x t ∈ K := by
    have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, x t a ∈ Icc (0:ℝ) 1 := by
      apply eventually_all.mpr
      intro a
      by_cases ha : a ∈ J
      · have hai := (Finset.mem_filter.mp ha).2
        have cont : ContinuousAt (fun t => x t a) 0 := by unfold x; fun_prop
        apply cont.eventually
        exact Icc_mem_nhds (by simpa [x] using hai.1) (by simpa [x] using hai.2)
      · exact Eventually.of_forall fun t => by simpa [x,d,ha] using hb a
    filter_upwards [h] with t ht
    refine ⟨⟨fun a => (ht a).1,fun a => (ht a).2⟩,?_⟩
    change L (x t) = L w
    calc
      L (x t) = L u + t • L d := by
        simp only [L,x,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
      _ = L w := by rw [hd,smul_zero,add_zero,he]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), x (-t) ∈ K := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    exact hneg.eventually hx
  obtain ⟨t,ht,htx,htn⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hx.and hn).filter_mono nhdsWithin_le_nhds)).exists
  have eq : x t = u := by
    apply hu.2 htx htn
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext a; simp [x]; ring
  have hz := congrFun eq j.val
  simp [x,d,j.property,ht.ne',hj] at hz

private abbrev cake := Icc (0:ℝ) 1

private def total (C : Cake Agent) (S : Set ℝ) : ℝ := ∑ i, C.utility i S

private theorem valueNN {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) (i : Agent) : 0 ≤ C.utility i S :=
  setIntegral_nonneg hs fun x hx => (hC i).2.2 _ (hsub hx)

private theorem bisect {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) :
    ∃ R : Bool → Set ℝ, (∀ b, MeasurableSet (R b) ∧ R b ⊆ S ∧ total C (R b) = total C S / 2) ∧
      Disjoint (R false) (R true) ∧ ∀ i, C.utility i (R false) + C.utility i (R true) = C.utility i S := by
  let f := fun x => total C (Icc 0 x ∩ S)
  have cont : ContinuousOn f cake := by
    unfold f total
    apply continuousOn_finsetSum
    intro i _
    have hi : IntegrableOn (S.indicator (C.density i)) cake := (hC i).2.1.indicator hs
    simpa only [Cake.utility, setIntegral_indicator hs] using
      intervalIntegral.continuousOn_primitive_Icc hi
  have nn : 0 ≤ total C S := Finset.sum_nonneg fun i _ => valueNN hC hs hsub i
  have h0 : f 0 = 0 := by
    unfold f total
    apply Finset.sum_eq_zero
    intro i _
    apply setIntegral_measure_zero
    exact measure_mono_null inter_subset_left (by simp)
  have h1 : f 1 = total C S := by simp only [f,inter_eq_self_of_subset_right hsub]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont
    (show total C S / 2 ∈ Icc (f 0) (f 1) by rw [h0,h1]; constructor <;> linarith)
  let A := Icc 0 x ∩ S
  have hm : MeasurableSet A := measurableSet_Icc.inter hs
  have ha : A ⊆ S := inter_subset_right
  have he (i : Agent) : C.utility i (S \ A) = C.utility i S - C.utility i A :=
    setIntegral_sdiff hm ((hC i).2.1.mono_set hsub) ha
  change total C A = total C S / 2 at hx
  refine ⟨fun b => if b then S \ A else A,?_,?_,?_⟩
  · rintro (_ | _)
    · exact ⟨hm,ha,hx⟩
    · refine ⟨hs.diff hm,sdiff_subset,?_⟩
      change total C (S \ A) = _
      unfold total at *
      simp_rw [he,Finset.sum_sub_distrib]; linarith
  · exact disjoint_sdiff_right
  · intro i; simp [he]

private def Ready (C : Cake Agent) (S : Set ℝ) (goal : Agent → ℝ) (e : ℝ) (Y : Set ℝ) : Prop :=
  MeasurableSet Y ∧ Y ⊆ S ∧
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set ℝ) (w : ι → ℝ),
    Fintype.card ι ≤ Fintype.card Agent ∧
    (∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e) ∧
    (∀ a b, a ≠ b → Disjoint (R a) (R b)) ∧
    (∀ j, w j ∈ Icc (0:ℝ) 1) ∧
    ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i

private theorem compressCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : MeasurableSet Y) (hys : Y ⊆ S)
    {ι : Type} [Fintype ι] (R : ι → Set ℝ) (w : ι → ℝ)
    (hR : ∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e)
    (hd : ∀ a b, a ≠ b → Disjoint (R a) (R b)) (hw : ∀ j, w j ∈ Icc (0:ℝ) 1)
    (heq : ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal e Z := by
  classical
  obtain ⟨u,hu,he,hcard⟩ := compress (fun j i => C.utility i (R j)) w hw
  let A := Finset.univ.filter fun j => u j = 1
  let B := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  let T := ⋃ j : A, R j.val
  have ht : MeasurableSet T := MeasurableSet.iUnion fun j => (hR _).1
  have hts : T ⊆ S := iUnion_subset fun j => (hR _).2.1
  have hyt : Disjoint Y T := disjoint_iUnion_right.mpr fun j => (hR _).2.2.1
  refine ⟨Y ∪ T, subset_union_left, hy.union ht, union_subset hys hts,
    B, inferInstance, fun j => R j.val, fun j => u j.val, ?_,?_,?_,fun j => hu _,?_⟩
  · rw [Fintype.card_coe]; exact hcard
  · intro j
    refine ⟨(hR _).1,(hR _).2.1, disjoint_union_left.mpr ⟨(hR _).2.2.1,?_⟩,(hR _).2.2.2⟩
    apply disjoint_iUnion_left.mpr
    intro a
    apply hd
    intro h
    have h1 : u a.val = 1 := (Finset.mem_filter.mp a.property).2
    have h2 : u j.val < 1 := (Finset.mem_filter.mp j.property).2.2
    exact h2.ne (h ▸ h1)
  · exact fun a b ne => hd _ _ (fun h => ne (Subtype.ext h))
  · intro i
    have add : C.utility i (Y ∪ T) = C.utility i Y + C.utility i T :=
      setIntegral_union hyt ht ((hC i).2.1.mono_set (hys.trans hs))
        ((hC i).2.1.mono_set (hts.trans hs))
    have exactT : C.utility i T = ∑ j ∈ A, C.utility i (R j) := by
      rw [← Finset.sum_finset_coe (fun j => C.utility i (R j)) A]
      apply integral_iUnion_fintype (fun j => (hR j.val).1)
        (fun a b ne => hd _ _ (fun h => ne (Subtype.ext h)))
        (fun j => (hC i).2.1.mono_set ((hR j.val).2.1.trans hs))
    have split : (∑ j ∈ A, C.utility i (R j)) + (∑ j ∈ B, u j * C.utility i (R j)) =
        ∑ j, u j * C.utility i (R j) := by
      unfold A B
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨h0,h1⟩ := hu j
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      rcases h1.eq_or_lt with h' | h'
      · simp [h']
      · simp [h,h',h'.ne]
    rw [add,exactT,add_assoc,← heq i,← he i,← split]
    exact congrArg (fun x => C.utility i Y + ((∑ j ∈ A, C.utility i (R j)) + x))
      (Finset.sum_finset_coe (fun j => u j * C.utility i (R j)) B)

private theorem refineCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : Ready C S goal e Y) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal (e / 2) Z := by
  obtain ⟨hy,hys,ι,inst,R,w,_,hR,hd,hw,he⟩ := hy
  have h (j : ι) := bisect hC (hR j).1 ((hR j).2.1.trans hs)
  choose T hT using h
  refine compressCells hC hs hy hys (fun a : ι × Bool => T a.1 a.2) (fun a => w a.1)
    ?_ ?_ (fun a => hw a.1) ?_
  · rintro ⟨j,b⟩
    obtain ⟨hm,hsub,hval⟩ := (hT j).1 b
    exact ⟨hm,hsub.trans (hR j).2.1,(hR j).2.2.1.mono_right hsub,
      hval.trans_le (by linarith [(hR j).2.2.2])⟩
  · rintro ⟨j,b⟩ ⟨k,c⟩ ne
    by_cases h : j = k
    · subst k
      cases b <;> cases c
      · exact (ne rfl).elim
      · exact (hT j).2.1
      · exact (hT j).2.1.symm
      · exact (ne rfl).elim
    · exact (hd j k h).mono ((hT j).1 b).2.1 ((hT k).1 c).2.1
  · intro i
    rw [← he i, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    dsimp only
    rw [add_comm,← mul_add,(hT j).2.2 i]

private theorem readyBound {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hn : 0 ≤ e) (hy : Ready C S goal e Y) (i : Agent) :
    goal i - Fintype.card Agent * e ≤ C.utility i Y ∧ C.utility i Y ≤ goal i := by
  obtain ⟨_,_,ι,inst,R,w,hcard,hR,_,hw,he⟩ := hy
  have hnn (j : ι) (a : Agent) : 0 ≤ C.utility a (R j) :=
    valueNN hC (hR j).1 ((hR j).2.1.trans hs) a
  have bound (j : ι) : C.utility i (R j) ≤ e :=
    (Finset.single_le_sum (fun a _ => hnn j a) (Finset.mem_univ i)).trans (hR j).2.2.2
  have up : (∑ j, w j * C.utility i (R j)) ≤ Fintype.card Agent * e := by
    calc
      _ ≤ ∑ _ : ι, e := Finset.sum_le_sum fun j _ =>
        (mul_le_of_le_one_left (hnn j i) (hw j).2).trans (bound j)
      _ = (Fintype.card ι : ℝ) * e := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hn
  have low : 0 ≤ ∑ j, w j * C.utility i (R j) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).1 (hnn j i)
  constructor <;> linarith [he i]

private theorem proportional {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hm : MeasurableSet S) (hs : S ⊆ cake) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ Y ⊆ S ∧ ∀ i, C.utility i Y = p * C.utility i S := by
  classical
  let goal := fun i => p * C.utility i S
  let e := fun n : ℕ => total C S * (1/2:ℝ)^n
  let P := fun (n : ℕ) (Y : Set ℝ) => Ready C S goal (e n) Y
  have start : P 0 ∅ := by
    refine ⟨MeasurableSet.empty,empty_subset _,Unit,inferInstance,fun _ => S,fun _ => p,
      ?_,?_,?_,fun _ => hp,?_⟩
    · rw [Fintype.card_unit]; exact Fintype.card_pos
    · exact fun _ => ⟨hm,Subset.rfl,by simp,by simp [e]⟩
    · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
    · intro i; simp [Cake.utility,goal]
  have step (n : ℕ) (y : {Y // P n Y}) : ∃ z : {Z // P (n+1) Z}, y.val ⊆ z.val := by
    obtain ⟨Z,hz,h⟩ := refineCells hC hs y.property
    exact ⟨⟨Z,by simpa only [P,e,pow_succ,div_eq_mul_inv,one_mul,mul_assoc] using h⟩,hz⟩
  choose next hnext using step
  let seq : (n : ℕ) → {Y // P n Y} := Nat.rec ⟨∅,start⟩ next
  let Y := fun n => (seq n).val
  have hy (n : ℕ) : Ready C S goal (e n) (Y n) := (seq n).property
  have mono : Monotone Y := monotone_nat_of_le_succ fun n => hnext n (seq n)
  have sub : (⋃ n, Y n) ⊆ S := iUnion_subset fun n => (hy n).2.1
  refine ⟨⋃ n, Y n,MeasurableSet.iUnion fun n => (hy n).1,sub,?_⟩
  intro i
  have ht := tendsto_setIntegral_of_monotone (fun n => (hy n).1) mono
    ((hC i).2.1.mono_set (sub.trans hs))
  have nonneg : 0 ≤ total C S := Finset.sum_nonneg fun j _ => valueNN hC hm hs j
  have b (n : ℕ) := readyBound hC hs (show 0 ≤ e n by unfold e; positivity) (hy n) i
  have te : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (total C S)
  have tl : Tendsto (fun n => goal i - Fintype.card Agent * e n) atTop (𝓝 (goal i)) := by
    simpa using (tendsto_const_nhds (x := goal i)).sub (te.const_mul (Fintype.card Agent : ℝ))
  exact tendsto_nhds_unique ht (tendsto_of_tendsto_of_tendsto_of_le_of_le tl tendsto_const_nhds
    (fun n => (b n).1) (fun n => (b n).2))

variable [DecidableEq Agent]

private theorem partition {C : Cake Agent} (hC : C.Valid) (p : Agent → ℝ) (A : Finset Agent)
    (hne : A.Nonempty) (hp : ∀ j ∈ A, 0 ≤ p j) (R : Set ℝ) (hm : MeasurableSet R) (hs : R ⊆ cake)
    (he : ∀ i, C.utility i R = (∑ j ∈ A, p j) * C.utility i cake) :
    ∃ Y : Agent → Set ℝ, (∀ i, MeasurableSet (Y i)) ∧ (∀ i, Y i ⊆ R) ∧
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧ (⋃ i, Y i) = R ∧
      (∀ i, i ∉ A → Y i = ∅) ∧ ∀ i j, j ∈ A → C.utility i (Y j) = p j * C.utility i cake := by
  classical
  induction A using Finset.induction_on generalizing R with
  | empty => simp at hne
  | @insert a A ha ih =>
    have pa := hp a (Finset.mem_insert_self _ _)
    have hpa : ∀ j ∈ A, 0 ≤ p j := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha] at he
    by_cases hn : A.Nonempty
    · let d := p a + ∑ j ∈ A, p j
      have hd : p a ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg hpa)
      have hd0 := pa.trans hd
      have hr : p a / d ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg pa hd0,div_le_one_of_le₀ hd hd0⟩
      obtain ⟨Z,hzm,hzs,hz⟩ := proportional hC hm hs _ hr
      have hzval (i : Agent) : C.utility i Z = p a * C.utility i cake := by
        rw [hz,he]
        change p a / d * (d * _) = _
        rw [← mul_assoc]
        by_cases hd' : d = 0
        · have hpa' : p a = 0 := by linarith
          simp [hpa']
        · rw [div_mul_cancel₀ _ hd']
      have hrem (i : Agent) : C.utility i (R \ Z) = (∑ j ∈ A, p j) * C.utility i cake := by
        rw [show C.utility i (R \ Z) = C.utility i R - C.utility i Z from
          setIntegral_sdiff hzm ((hC i).2.1.mono_set hs) hzs,he,hzval]
        ring
      obtain ⟨Y,hY,hsub,hdis,hcov,hout,hval⟩ := ih hn hpa (R \ Z) (hm.diff hzm)
        (sdiff_subset.trans hs) hrem
      refine ⟨Function.update Y a Z,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a
        · subst i; simpa using hzm
        · simpa [h] using hY i
      · intro i; by_cases h : i = a
        · subst i; simpa using hzs
        · simpa [h] using (hsub i).trans sdiff_subset
      · intro i j ne
        by_cases hi : i = a
        · subst i; rw [Function.update_self,Function.update_of_ne ne.symm]
          exact disjoint_sdiff_right.mono_right (hsub j)
        by_cases hj : j = a
        · subst j; rw [Function.update_of_ne hi,Function.update_self]
          exact disjoint_sdiff_right.symm.mono_left (hsub i)
        · simpa [hi,hj] using hdis i j ne
      · ext x
        rw [mem_iUnion]
        constructor
        · rintro ⟨i,hx⟩
          by_cases hi : i = a
          · subst i; rw [Function.update_self] at hx; exact hzs hx
          · rw [Function.update_of_ne hi] at hx; exact (hsub i hx).1
        · intro hx
          by_cases h : x ∈ Z
          · exact ⟨a,by simpa using h⟩
          · have hx' : x ∈ ⋃ i, Y i := hcov.symm ▸ (show x ∈ R \ Z from ⟨hx,h⟩)
            obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
            have hne : i ≠ a := by intro e; subst i; simp [hout a ha] at hi
            exact ⟨i,by simpa [hne] using hi⟩
      · intro i hi
        simp only [Finset.mem_insert,not_or] at hi
        simp [hi.1,hout i hi.2]
      · intro i j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hzval i
        · have h : j ≠ a := fun e => ha (e ▸ hj)
          simpa [h] using hval i j hj
    · have heA := Finset.not_nonempty_iff_eq_empty.mp hn
      subst A
      refine ⟨fun i => if i = a then R else ∅,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a <;> simp [h,hm]
      · intro i; by_cases h : i = a <;> simp [h]
      · intro i j hij; dsimp only; split_ifs <;> simp <;> grind
      · ext x; simp
      · intro i hi; simp at hi; simp [hi]
      · intro i j hj; simp at hj; subst j; simpa using he i

variable {Item : Type} [Fintype Item] [DecidableEq Item]

private theorem clip (B : Finset Agent) (hne : B.Nonempty) (p : Agent → ℝ)
    (hp : ∀ i, 0 ≤ p i) : ∃ t : ℝ, ∑ i ∈ B, max (p i - t) 0 = 1 := by
  let f := fun t : ℝ => ∑ i ∈ B, max (p i - t) 0
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B p hne
  have cont : Continuous f := by unfold f; fun_prop
  have lo : 1 ≤ f (-1) := by
    have h : max (p b - -1) 0 ≤ f (-1) := Finset.single_le_sum
      (f := fun i => max (p i - -1) 0) (fun _ _ => le_max_right _ _) hb
    exact le_trans ((show 1 ≤ p b - -1 by linarith [hp b]).trans (le_max_left _ _)) h
  have hi : f (p b) = 0 := Finset.sum_eq_zero fun i hi =>
    max_eq_right (sub_nonpos.mpr (hmax i hi))
  obtain ⟨t,_,h⟩ := intermediate_value_Icc' (show -1 ≤ p b by linarith [hp b]) cont.continuousOn
    (show 1 ∈ Icc (f (p b)) (f (-1)) from ⟨by rw [hi];norm_num,lo⟩)
  exact ⟨t,h⟩

private theorem extendItems (I : Model Agent Item) (C : Cake Agent) (A : Allocation Agent Item)
    (hC : C.Valid) (hEF1 : Fairness.EF1 I A) (p : Agent → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hfree : ∀ i j, 0 < C.utility i cake →
      I.utility i (A.bundle i) + C.utility i cake * p i ≥
      I.utility i (A.bundle j) + C.utility i cake * p j) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧ Fairness.EFM I C X := by
  let P := Finset.univ.filter fun i => 0 < C.utility i cake
  let B := if P.Nonempty then P else Finset.univ
  have hne : B.Nonempty := by unfold B; split; assumption; exact Finset.univ_nonempty
  obtain ⟨t,ht⟩ := clip B hne p hp
  let q := fun i => max (p i - t) 0
  obtain ⟨Y,hm,hs,hd,hcov,hout,hval⟩ := partition hC q B hne
    (fun _ _ => le_max_right _ _) cake measurableSet_Icc Subset.rfl
    (fun i => by change _ = (∑ j ∈ B, max (p j - t) 0) * _; rw [ht,one_mul])
  refine ⟨⟨A,Y,hm,hs,hd,hcov⟩,rfl,?_⟩
  intro i j
  by_cases hz : C.utility i (Y j) = 0
  · rcases hEF1 i j with h | h
    · left
      change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
      linarith [valueNN hC (hm i) (hs i) i]
    · exact Or.inr ⟨hz,h⟩
  have hj : j ∈ B := by
    by_contra nh; exact hz (by simp [hout j nh,Cake.utility])
  have cn : 0 ≤ C.utility i cake := valueNN hC measurableSet_Icc Subset.rfl i
  have cp : 0 < C.utility i cake := cn.lt_of_ne fun h => hz (by rw [hval i j hj,← h,mul_zero])
  have hi : i ∈ B := by
    have h : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, cp⟩
    simpa [B,show P.Nonempty from ⟨i,h⟩] using h
  have hq : q j = p j - t := by
    unfold q
    apply max_eq_left
    by_contra! h
    exact hz (by rw [hval i j hj,show q j = 0 from max_eq_right h.le,zero_mul])
  left
  change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
  rw [hval i i hi,hval i j hj,hq]
  linarith [hfree i j cp,mul_le_mul_of_nonneg_right (show p i - t ≤ q i from le_max_left _ _) cn]

private def gain (d : Agent → Agent → ℝ) (i : Agent) : List Agent → ℝ
  | [] => 0
  | j :: l => d i j + gain d j l

private theorem gainSplit (d : Agent → Agent → ℝ) (i j : Agent) (l t : List Agent) :
    gain d i (l ++ j :: t) = gain d i (l ++ [j]) + gain d j t := by
  induction l generalizing i with
  | nil => simp [gain]
  | cons a l ih => simp [gain,ih,add_assoc]

private theorem gainCycle (d : Agent → Agent → ℝ) (hz : ∀ i, d i i = 0)
    (i : Agent) (l : List Agent) (hl : (i :: l).Nodup) :
    ∃ σ : Equiv.Perm Agent, σ i = l.headD i ∧ (∀ a, a ∉ i :: l → σ a = a) ∧
      ∑ a, d a (σ a) = gain d i (l ++ [i]) := by
  induction l with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl,by simp [gain,hz]⟩
  | cons j l ih =>
    have h := List.nodup_cons.mp hl
    have hij : i ≠ j := fun e => h.1 (e ▸ List.mem_cons_self)
    have ht := List.nodup_cons.mp h.2
    obtain ⟨σ,hσ,hfix,hsum⟩ := ih (List.nodup_cons.mpr
      ⟨fun e => h.1 (List.mem_cons_of_mem _ e), ht.2⟩)
    have hj : σ j = j := hfix j (by simp [hij.symm,ht.1])
    let τ := (Equiv.swap i j).trans σ
    refine ⟨τ,by simp [τ,hj],?_,?_⟩
    · intro a ha
      simp at ha
      rw [show τ a = σ a by simp [τ,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2.1]]
      exact hfix a (by simp [ha])
    · have hd : (∑ a, d a (τ a)) - (∑ a, d a (σ a)) =
          d i j - d i (l.headD i) + d j (l.headD i) := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ({i,j} : Finset Agent) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · simp [hij,τ,hσ,hj,hz]; ring
        · intro a _ ha
          simp at ha
          simp [τ,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
      rw [hsum] at hd
      cases l <;> simp [gain] at hd ⊢ <;> linarith

private theorem prices (u : Agent → Agent → ℝ)
    (hopt : ∀ σ : Equiv.Perm Agent, ∑ i, u i (σ i) ≤ ∑ i, u i i) :
    ∃ p : Agent → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ i j, u i i + p i ≥ u i j + p j := by
  classical
  let d := fun i j => u i j - u i i
  have cycle (i : Agent) (l : List Agent) (h : (i :: l).Nodup) : gain d i (l ++ [i]) ≤ 0 := by
    obtain ⟨σ,_,_,he⟩ := gainCycle d (by simp [d]) i l h
    rw [← he]
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (hopt σ)
  have best (i : Agent) : ∃ l : List Agent, (i :: l).Nodup ∧
      ∀ t : List Agent, (i :: t).Nodup → gain d i t ≤ gain d i l := by
    let L := Finset.univ.filter fun l : {l : List Agent // l.Nodup} => i ∉ l.val
    obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image L (fun t => gain d i t.val)
      ⟨⟨[],by simp⟩,by simp [L]⟩
    refine ⟨l.val,List.nodup_cons.mpr ⟨(Finset.mem_filter.mp hl).2,l.property⟩,?_⟩
    intro t ht
    exact hmax ⟨t, (List.nodup_cons.mp ht).2⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.nodup_cons.mp ht).1⟩)
  choose l hl hbest using best
  refine ⟨fun i => gain d i (l i), fun i => hbest i [] (by simp), ?_⟩
  intro i j
  have h : gain d i (j :: l j) ≤ gain d i (l i) := by
    by_cases hmem : i ∈ j :: l j
    · obtain ⟨s,t,he⟩ := List.append_of_mem hmem
      have hn := hl j
      rw [he,List.nodup_append] at hn
      have hi : i ∉ s := fun h => hn.2.2 i h i List.mem_cons_self rfl
      rw [he,gainSplit]
      exact add_le_of_nonpos_of_le (cycle i s (List.nodup_cons.mpr ⟨hi,hn.1⟩)) (hbest i t hn.2.1)
    · exact hbest i _ (List.nodup_cons.mpr ⟨hmem,hl j⟩)
  simp only [gain,d] at h ⊢
  linarith

private def region (Z : Finset Item) (P : Finset (Finset Item)) := Z ∪ P.biUnion id

private def Plain (P : Finset (Finset Item)) (Z : Finset Item) : Prop :=
  (∀ g : Item, ∀ S ∈ P, g ∈ S → ∀ T ∈ P, g ∈ T → S = T) ∧
  (∀ g ∈ Z, ∀ S ∈ P, g ∉ S)

private def Obj (Z : Finset Item) (P : Finset (Finset Item)) (T : Finset Item) : Prop :=
  ∃ c ∈ Z, ∃ U ⊆ P, T = insert c (U.biUnion id)

private def Parts (R : Finset Item) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i ⊆ R) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ g ∈ R, ∃ i, g ∈ X i

private def Efficient (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ σ : Equiv.Perm Agent, ∑ i, I.utility i (X (σ i)) ≤ ∑ i, I.utility i (X i)

private def Accept (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ i j, I.utility i (X j) ≤ I.utility i (X i) ∨
    ∃ g ∈ X i ∪ X j, I.utility i ((X j).erase g) ≤ I.utility i ((X i).erase g)

private theorem finish (I : Model Agent Item) (X : Agent → Finset Item)
    (hX : Parts Finset.univ X) (he : Efficient I X) (ha : Accept I X) :
    ∃ A, Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A := by
  choose f hf using fun g => hX.2.2 g (Finset.mem_univ g)
  let A : Allocation Agent Item := ⟨f⟩
  have h (i : Agent) : A.bundle i = X i := by
    ext g
    simp only [Allocation.bundle,Finset.mem_filter,Finset.mem_univ,true_and,A]
    exact ⟨fun e => e ▸ hf g, fun hg => by
      by_contra hn
      exact Finset.disjoint_left.mp (hX.2.1 _ _ hn) (hf g) hg⟩
  refine ⟨A,?_,?_⟩
  · intro i j; unfold Fairness.EF1Toward; rw [h,h]; exact ha i j
  · unfold Fairness.EnvyFreeable
    simp_rw [h]
    exact prices (fun i j => I.utility i (X j)) he

private theorem scaleFinish (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid)
    (existence : ∀ J : Model Agent Item,
      (∀ i g, I.value i g < 0 → J.value i g < 0) →
      ∃ A, Fairness.EF1 J A ∧ Fairness.EnvyFreeable J A) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by
  let d := fun i => if 0 < C.utility i cake then C.utility i cake else 1
  have hd (i : Agent) : 0 < d i := by unfold d; split <;> linarith
  let J : Model Agent Item := ⟨fun i g => I.value i g / d i⟩
  have he (i : Agent) (S : Finset Item) : J.utility i S = I.utility i S / d i := by
    simp [Model.utility,J,Finset.sum_div]
  obtain ⟨A,hA,p,hp,hfree⟩ := existence J (fun i g h => div_neg_of_neg_of_pos h (hd i))
  have hef : Fairness.EF1 I A := by
    intro i j
    specialize hA i j
    unfold Fairness.EF1Toward at *
    simpa only [he,ge_iff_le,div_le_div_iff_of_pos_right (hd i)] using hA
  obtain ⟨X,_,hX⟩ := extendItems I C A hC hef p hp (by
    intro i j hi
    have e : d i = C.utility i cake := if_pos hi
    have hw := mul_le_mul_of_nonneg_right (hfree i j) (hd i).le
    rw [he,he,add_mul,add_mul,div_mul_cancel₀ _ (hd i).ne',div_mul_cancel₀ _ (hd i).ne',e] at hw
    linarith)
  exact ⟨X,hX⟩

private def Legal (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item)) : Prop :=
  Plain P Z ∧ (∀ S ∈ P, Bundles.IsMetaGood I S) ∧ (∀ T, Obj Z P T → ∀ i, I.utility i T < 0)

private theorem objSub {Z : Finset Item} {P : Finset (Finset Item)} {T : Finset Item}
    (h : Obj Z P T) : T ⊆ region Z P := by
  obtain ⟨c,hc,U,hU,rfl⟩ := h
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | h
  · exact Finset.mem_union_left _ hc
  · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,hU hS,hg⟩)

private def Row (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i = ∅ ∨ Obj Z P (X i)) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
    (Finset.univ.filter fun i => X i ≠ ∅).card = q

private theorem rowExists (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ)
    (hq : q ≤ Fintype.card Agent) (hz : q ≤ Z.card) :
    ∃ X : Agent → Finset Item, Row Z P q X := by
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
    (show q ≤ (Finset.univ : Finset Agent).card by simpa using hq)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card Z by simpa [hA] using hz)
  let X := fun i => if h : i ∈ A then ({(f ⟨i,h⟩).val} : Finset Item) else ∅
  refine ⟨X,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ A
    · exact Or.inr ⟨_,(f ⟨i,hi⟩).property,∅,Finset.empty_subset _,by simp [X,hi]⟩
    · exact Or.inl (by simp [X,hi])
  · intro i j ne
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [X,hi,hj]
    exact ne
  · have he : (Finset.univ.filter fun i => X i ≠ ∅) = A := by
      ext i; by_cases h : i ∈ A <;> simp [X,h]
    rw [he,hA]

private def BestRow (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (q : ℕ) (X : Agent → Finset Item) : Prop :=
  Row Z P q X ∧ ∀ Y, Row Z P q Y →
    (∑ i, I.utility i (Y i)) ≤ ∑ i, I.utility i (X i) ∧
    ((∑ i, I.utility i (Y i)) = ∑ i, I.utility i (X i) → (∑ i, (Y i).card) ≤ ∑ i, (X i).card)

private theorem bestExists (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (q : ℕ) (hq : q ≤ Fintype.card Agent) (hz : q ≤ Z.card) :
    ∃ X, BestRow I Z P q X := by
  classical
  let R := Finset.univ.filter (Row (Agent := Agent) Z P q)
  obtain ⟨X,hX⟩ := rowExists Z P q hq hz
  let u := fun Y : Agent → Finset Item => ∑ i, I.utility i (Y i)
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image R u
    ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩⟩
  obtain ⟨W,hW,hcard⟩ := Finset.exists_max_image (R.filter fun Y => u Y = u M)
    (fun Y => ∑ i, (Y i).card) ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨hW,he⟩ := Finset.mem_filter.mp hW
  refine ⟨W,(Finset.mem_filter.mp hW).2,fun Y hy => ?_⟩
  have hm : Y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  exact ⟨(hmax Y hm).trans_eq he.symm, fun h => hcard Y (Finset.mem_filter.mpr ⟨hm,h.trans he⟩)⟩

variable {I : Model Agent Item} {Z : Finset Item} {P : Finset (Finset Item)}
  {q : ℕ} {X : Agent → Finset Item}

private theorem efficientRow (h : BestRow I Z P q X) : Efficient I X := by
  intro σ
  refine (h.2 (fun i => X (σ i)) ⟨fun i => h.1.1 _,
    fun i j ne => h.1.2.1 _ _ (σ.injective.ne ne),?_⟩).1
  rw [← h.1.2.2]
  apply Finset.card_bij (fun i _ => σ i)
  · simp
  · exact fun _ _ _ _ e => σ.injective e
  · intro j hj; exact ⟨σ.symm j,by simpa using hj,σ.apply_symm_apply _⟩

private theorem betterRow (h : BestRow I Z P q X) (i : Agent) (hi : X i ≠ ∅)
    (Y : Finset Item) (hy : Obj Z P Y) (hd : ∀ j, i ≠ j → Disjoint Y (X j)) :
    I.utility i Y ≤ I.utility i (X i) ∧ (I.utility i Y = I.utility i (X i) → Y.card ≤ (X i).card) := by
  let W := Function.update X i Y
  have hn : Y ≠ ∅ := by obtain ⟨c,_,B,_,rfl⟩ := hy; simp
  have hw : Row Z P q W := by
    refine ⟨?_,?_,?_⟩
    · intro j; by_cases hj : j = i
      · subst j; right; simpa [W] using hy
      · simpa [W,hj] using h.1.1 j
    · intro j k ne
      by_cases hj : j = i
      · subst j; simpa [W,ne.symm] using hd k ne
      by_cases hk : k = i
      · subst k; simpa [W,hj] using (hd j ne.symm).symm
      · simpa [W,hj,hk] using h.1.2.1 j k ne
    · rw [← h.1.2.2]; congr 1; ext j
      by_cases hj : j = i <;> simp [W,hj,hi,hn]
  have eq (α : Type) [AddCommMonoid α] (f : Agent → Finset Item → α) :
      (∑ j, f j (W j)) = f i Y + ∑ j ∈ Finset.univ.erase i, f j (X j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [W,Function.update_self]
    congr 1; apply Finset.sum_congr rfl
    intro j hj; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  obtain ⟨hu,hc⟩ := h.2 W hw
  rw [eq ℝ I.utility, ← Finset.add_sum_erase _ (fun j => I.utility j (X j)) (Finset.mem_univ i)] at hu hc
  refine ⟨le_of_add_le_add_right hu,fun he => ?_⟩
  specialize hc (by rw [he])
  rw [eq ℕ (fun _ S => S.card),← Finset.add_sum_erase _ (fun j => (X j).card) (Finset.mem_univ i)] at hc
  exact le_of_add_le_add_right hc

private def leftZ (Z : Finset Item) (X : Agent → Finset Item) := Z.filter fun c => ∀ i, c ∉ X i
private def leftP (P : Finset (Finset Item)) (X : Agent → Finset Item) :=
  P.filter fun S => ∀ i, Disjoint S (X i)

private theorem legalSub (h : Legal I Z P) {Z' : Finset Item} {P' : Finset (Finset Item)}
    (hz : Z' ⊆ Z) (hp : P' ⊆ P) : Legal I Z' P' := by
  refine ⟨⟨fun g S hs hg T ht hg' => h.1.1 g S (hp hs) hg T (hp ht) hg',
    fun g hg S hs => h.1.2 g (hz hg) S (hp hs)⟩,fun S hs => h.2.1 S (hp hs),?_⟩
  rintro _ ⟨c,hc,U,hU,rfl⟩
  exact h.2.2 _ ⟨c,hz hc,U,hU.trans hp,rfl⟩

private theorem rowCard (h : Row Z P q X) (hp : Plain P Z) : (leftZ Z X).card = Z.card - q := by
  classical
  let A := Finset.univ.filter fun i => X i ≠ ∅
  have pick (a : A) : ∃ c ∈ Z, c ∈ X a.val ∧ ∀ d ∈ Z, d ∈ X a.val → d = c := by
    obtain ⟨c,hc,U,hU,he⟩ := (h.1 a.val).resolve_left (Finset.mem_filter.mp a.property).2
    rw [he]
    refine ⟨c,hc,Finset.mem_insert_self _ _,?_⟩
    intro d hd hm
    rcases Finset.mem_insert.mp hm with eq | hu
    · exact eq
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hu
      exact (hp.2 d hd S (hU hS) hg).elim
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b he; by_contra hn
    exact Finset.disjoint_left.mp (h.2.1 _ _ (fun e => hn (Subtype.ext e)))
      (hf a).2.1 (by rw [he]; exact (hf b).2.1)
  have sub : Finset.univ.image f ⊆ Z := Finset.image_subset_iff.mpr fun a _ => (hf a).1
  have eq : leftZ Z X = Z \ Finset.univ.image f := by
    ext d
    simp only [leftZ,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hd,hx⟩
      refine ⟨hd,?_⟩
      rintro ⟨a,rfl⟩; exact hx _ (hf a).2.1
    · rintro ⟨hd,hx⟩
      refine ⟨hd,fun i hi => ?_⟩
      let a : A := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.nonempty_iff_ne_empty.mp ⟨d,hi⟩⟩⟩
      exact hx ⟨a,((hf a).2.2 d hd hi).symm⟩
  rw [eq,Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_coe]
  exact congrArg (Z.card - ·) h.2.2

private theorem rowRegion (h : Row Z P q X) (hp : Plain P Z) :
    (∀ i, X i ⊆ region Z P) ∧ (∀ i, Disjoint (region (leftZ Z X) (leftP P X)) (X i)) ∧
    (region (leftZ Z X) (leftP P X) ⊆ region Z P) ∧
    ∀ g ∈ region Z P, g ∈ region (leftZ Z X) (leftP P X) ∨ ∃ i, g ∈ X i := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rcases h.1 i with he | ho
    · rw [he]; exact Finset.empty_subset _
    · exact objSub ho
  · intro i
    apply Finset.disjoint_left.mpr
    intro g hg hx
    rcases Finset.mem_union.mp hg with hz | hb
    · exact (Finset.mem_filter.mp hz).2 i hx
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
      exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hS).2 i) hg hx
  · intro g hg
    rcases Finset.mem_union.mp hg with hz | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hz).1
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,(Finset.mem_filter.mp hS).1,hg⟩)
  · intro g hg
    by_cases hex : ∃ i, g ∈ X i
    · exact Or.inr hex
    left
    rcases Finset.mem_union.mp hg with hz | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,not_exists.mp hex⟩)
    obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,?_⟩,hg⟩)
    intro i
    apply Finset.disjoint_left.mpr
    intro x hx hm
    rcases h.1 i with he | ⟨c,hc,U,hU,he⟩
    · simp [he] at hm
    rw [he] at hm
    rcases Finset.mem_insert.mp hm with e | hu
    · subst x; exact hp.2 c hc S hS hx
    obtain ⟨T,hT,hx'⟩ := Finset.mem_biUnion.mp hu
    have e := hp.1 x S hS hx T (hU hT) hx'
    subst T
    exact hex ⟨i,by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,hT,hg⟩)⟩

private theorem allReal (h : Row Z P (Fintype.card Agent) X) (i : Agent) : X i ≠ ∅ :=
  (Finset.card_filter_eq_iff.mp (h.2.2.trans Finset.card_univ.symm)) i (Finset.mem_univ _)

private theorem rowLast (h : BestRow I Z P q X) (hp : Legal I Z P)
    (hq : q = Fintype.card Agent ∨ P = ∅) : leftP P X = ∅ := by
  classical
  rcases hq with rfl | rfl
  · by_contra hn
    obtain ⟨S,hS⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hS,hdis⟩ := Finset.mem_filter.mp hS
    obtain ⟨hne,i,hi⟩ := hp.2.1 S hS
    have hx := allReal h.1 i
    have hy : Obj Z P (X i ∪ S) := by
      obtain ⟨c,hc,U,hU,he⟩ := (h.1.1 i).resolve_left hx
      refine ⟨c,hc,insert S U,Finset.insert_subset hS hU,?_⟩
      rw [he,Finset.biUnion_insert]
      ext g; simp [or_assoc,or_comm,or_left_comm]
    have hb := betterRow h i hx _ hy fun j ne => Finset.disjoint_union_left.mpr
      ⟨h.1.2.1 _ _ ne,hdis j⟩
    have hu : I.utility i (X i ∪ S) = I.utility i (X i) + I.utility i S :=
      Finset.sum_union (hdis i).symm
    have eq : I.utility i (X i ∪ S) = I.utility i (X i) := by linarith [hb.1]
    have hc := hb.2 eq
    rw [Finset.card_union_of_disjoint (hdis i).symm] at hc
    have := Finset.card_pos.mpr hne
    omega
  · simp [leftP]

private theorem rowRemove (h : BestRow I Z P q X) (hp : Legal I Z P) (i : Agent) (hi : X i ≠ ∅) :
    ∃ c ∈ X i, 0 ≤ I.utility i ((X i).erase c) := by
  obtain ⟨c,hc,U,hU,he⟩ := (h.1.1 i).resolve_left hi
  have hci : c ∈ X i := by rw [he]; simp
  have b := (betterRow h i hi {c} ⟨c,hc,∅,Finset.empty_subset _,by simp⟩
    (fun j ne => (h.1.2.1 i j ne).mono_left (Finset.singleton_subset_iff.mpr hci))).1
  simp only [Model.utility,Finset.sum_singleton] at b
  exact ⟨c,hci,by unfold Model.utility; linarith [Finset.sum_erase_add (X i) (I.value i) hci]⟩

private def Shift (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (A : Agent → Finset Item) : Prop := ∀ i j, ∃ g ∈ A i, ∃ T, Obj Z P T ∧
      I.utility i (A j) ≤ I.utility i ((A i).erase g) + I.utility i T

private theorem combineRows (h : BestRow I Z P q X) (hp : Legal I Z P)
    {Y : Agent → Finset Item} (hy : Parts (region (leftZ Z X) (leftP P X)) Y)
    (he : Efficient I Y) (hs : Shift I (leftZ Z X) (leftP P X) Y) :
    let A := fun i => X i ∪ Y i
    Parts (region Z P) A ∧ Efficient I A ∧ Accept I A ∧
      (q = Fintype.card Agent → Shift I Z P A) := by
  classical
  obtain ⟨hx,hdis,hsub,hcov⟩ := rowRegion h.1 hp.1
  let A := fun i => X i ∪ Y i
  have hd (i j : Agent) : Disjoint (X i) (Y j) := (hdis i).symm.mono_right (hy.1 j)
  have part : Parts (region Z P) A := by
    refine ⟨fun i => Finset.union_subset (hx i) ((hy.1 i).trans hsub),?_,?_⟩
    · intro i j ne
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨h.1.2.1 _ _ ne,hd _ _⟩,Finset.disjoint_union_right.mpr ⟨(hd _ _).symm,hy.2.1 _ _ ne⟩⟩
    · intro g hg
      rcases hcov g hg with hr | ⟨i,hi⟩
      · obtain ⟨i,hi⟩ := hy.2.2 g hr
        exact ⟨i,Finset.mem_union_right _ hi⟩
      · exact ⟨i,Finset.mem_union_left _ hi⟩
  have val (i j : Agent) : I.utility i (A j) = I.utility i (X j) + I.utility i (Y j) :=
    Finset.sum_union (hd j j)
  have eff : Efficient I A := by
    intro σ
    simp only [val,Finset.sum_add_distrib]
    exact add_le_add (efficientRow h σ) (he σ)
  have cmp (i j : Agent) : ∃ g ∈ A i, I.utility i (A j) ≤ I.utility i ((A i).erase g) + I.utility i (X j) := by
    obtain ⟨g,hg,T,hT,hle⟩ := hs i j
    have hb : I.utility i T ≤ I.utility i (X i) := by
      have hleg : Legal I (leftZ Z X) (leftP P X) :=
        legalSub hp (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      by_cases hi : X i = ∅
      · simpa [hi,Model.utility] using (hleg.2.2 _ hT i).le
      · have ho : Obj Z P T := by
          obtain ⟨c,hc,U,hU,eq⟩ := hT
          exact ⟨c,(Finset.mem_filter.mp hc).1,U,hU.trans (Finset.filter_subset _ _),eq⟩
        exact (betterRow h i hi T ho (fun k _ => (hdis k).mono_left (objSub hT))).1
    have ha : g ∈ A i := Finset.mem_union_right _ hg
    have sub : I.utility i ((A i).erase g) = I.utility i (X i) + I.utility i ((Y i).erase g) := by
      have e := val i i
      unfold Model.utility at *
      linarith [Finset.sum_erase_add (A i) (I.value i) ha,Finset.sum_erase_add (Y i) (I.value i) hg]
    exact ⟨g,ha,by rw [val,sub];linarith⟩
  refine ⟨part,eff,?_,?_⟩
  · intro i j
    by_cases ne : i = j
    · left; rw [ne]
    obtain ⟨g,hg,hg'⟩ := cmp i j
    refine Or.inr ⟨g,Finset.mem_union_left _ hg,?_⟩
    rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (part.2.1 i j ne) hg)]
    have hneg : I.utility i (X j) ≤ 0 := by
      rcases h.1.1 j with eq | ho
      · simp [eq,Model.utility]
      · exact (hp.2.2 _ ho i).le
    linarith
  · intro eq i j
    obtain ⟨g,hg,hle⟩ := cmp i j
    exact ⟨g,hg,X j,(h.1.1 j).resolve_left (allReal (eq ▸ h.1) j),hle⟩

private theorem packRows (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (hp : Legal I Z P) (hlarge : Fintype.card Agent ≤ Z.card ∨ P = ∅) :
    ∃ X : Agent → Finset Item, Parts (region Z P) X ∧ Efficient I X ∧ Accept I X ∧
      (Fintype.card Agent ≤ Z.card → Fintype.card Agent ∣ Z.card → Shift I Z P X) := by
  classical
  let n := Fintype.card Agent
  have hn : 0 < n := Fintype.card_pos
  by_cases hsmall : Z.card ≤ n
  · obtain ⟨X,h⟩ := bestExists I Z P Z.card hsmall le_rfl
    have hz : leftZ Z X = ∅ := Finset.card_eq_zero.mp (by rw [rowCard h.1 hp.1,Nat.sub_self])
    have hb : leftP P X = ∅ := rowLast h hp (hlarge.imp_left (fun he => le_antisymm hsmall he))
    obtain ⟨hsub,_,_,hcov⟩ := rowRegion h.1 hp.1
    have part : Parts (region Z P) X := by
      refine ⟨hsub,h.1.2.1,?_⟩
      intro g hg
      simpa [hz,hb,region] using hcov g hg
    refine ⟨X,part,efficientRow h,?_,?_⟩
    · intro i j
      by_cases eq : i = j
      · left; rw [eq]
      have hneg : I.utility i (X j) ≤ 0 := by
        rcases h.1.1 j with he | ho
        · simp [he,Model.utility]
        · exact (hp.2.2 _ ho i).le
      by_cases hi : X i = ∅
      · left; simpa [hi,Model.utility] using hneg
      obtain ⟨c,hc,hv⟩ := rowRemove h hp i hi
      refine Or.inr ⟨c,Finset.mem_union_left _ hc,?_⟩
      rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (part.2.1 i j eq) hc)]
      exact hneg.trans hv
    · intro hl _ i j
      have hfull : Row Z P n X := (le_antisymm hsmall hl) ▸ h.1
      obtain ⟨c,hc,hv⟩ := rowRemove h hp i (allReal hfull i)
      exact ⟨c,hc,X j,(h.1.1 j).resolve_left (allReal hfull j),le_add_of_nonneg_left hv⟩
  · let q := if n ∣ Z.card then n else Z.card % n
    have hq : 0 < q ∧ q ≤ n ∧ n ≤ Z.card - q ∧ n ∣ Z.card - q := by
      unfold q
      split
      next hd =>
        have h := Nat.dvd_sub hd (dvd_refl n)
        have hp' : 0 < Z.card - n := by omega
        exact ⟨hn,le_rfl,Nat.le_of_dvd hp' h,h⟩
      next hd =>
        have h1 := Nat.mod_lt Z.card hn
        have h2 : Z.card % n ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
        have h3 : Z.card - Z.card % n = n * (Z.card / n) := by
          have := Nat.mod_add_div Z.card n; omega
        rw [h3]
        exact ⟨by omega,h1.le, Nat.le_of_dvd (by omega) (dvd_mul_right _ _),dvd_mul_right _ _⟩
    obtain ⟨X,h⟩ := bestExists I Z P q hq.2.1 (by omega)
    have hs : Legal I (leftZ Z X) (leftP P X) := legalSub hp (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq := rowCard h.1 hp.1
    have hl : Fintype.card Agent ≤ (leftZ Z X).card := by rw [heq]; exact hq.2.2.1
    have hdiv : Fintype.card Agent ∣ (leftZ Z X).card := by rw [heq]; exact hq.2.2.2
    obtain ⟨Y,hy,he,_,hshift⟩ := packRows I _ _ hs (Or.inl hl)
    obtain ⟨hpart,heff,hacc,hsh⟩ := combineRows h hp hy he (hshift hl hdiv)
    exact ⟨_,hpart,heff,hacc,fun _ hd => hsh (if_pos hd)⟩
termination_by Z.card
decreasing_by omega

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid)
    (hchores : ∀ i g, I.value i g < 0) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by
  apply scaleFinish I C hC
  intro J hJ
  have hleg : Legal J Finset.univ ∅ := by
    refine ⟨by simp [Plain],by simp,?_⟩
    rintro _ ⟨c,_,U,hU,rfl⟩ i
    have : U = ∅ := Finset.subset_empty.mp hU
    simpa [this,Model.utility] using hJ i c (hchores i c)
  obtain ⟨X,hX,he,ha,_⟩ := packRows J _ _ hleg (Or.inr rfl)
  exact finish J X (by simpa [region] using hX) he ha
