-- Prove2me | solution 1 for LaborFisherCE.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:01.584503+00:00
-- url     : https://prove2.me/submissions/87f4fced-e67c-44e0-a4ba-7d50c1014434

import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences

open LaborFisherCE Finset Filter Topology Set
private abbrev Bundle (k : ℕ) := Fin k → ℝ

private lemma utility_strict {k} {u : Bundle k → ℝ} (hc : ContinuousOn u (orthant k))
    (hn : LocallyNonSatiated u) (hs : IsStrictlyQuasiconcaveOn (orthant k) u)
    {x y : Bundle k} (hx : x ∈ orthant k) (hle : x ≤ y) (hne : x ≠ y) : u x < u y := by
  have mono {a b : Bundle k} (ha : a ∈ orthant k) (hab : a ≤ b) : u a ≤ u b := by
    let w (t : ℝ) := fun l => b l + t
    have H : Tendsto w (𝓝[>] 0) (𝓝 b) := by
      apply tendsto_pi_nhds.mpr
      intro l
      simpa [w] using (tendsto_const_nhds (x := b l)).add
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ((continuousAt_id : ContinuousAt id (0:ℝ)).tendsto))
    have H' : Tendsto w (𝓝[>] 0) (𝓝[orthant k] b) := tendsto_nhdsWithin_iff.mpr
      ⟨H, eventually_nhdsWithin_of_forall fun t ht l => add_nonneg ((ha l).trans (hab l)) ht.le⟩
    obtain ⟨l,hl⟩ := hn a ha
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hc _ (fun l => (ha l).trans (hab l))).tendsto.comp H')
    apply eventually_nhdsWithin_of_forall
    intro t ht
    have ht' : 0 < t := ht
    exact (hl (w t) (fun r => by dsimp [w]; linarith [hab r]) (by dsimp [w]; linarith [hab l])).le
  let z := (1/2 : ℝ) • x + (1-1/2 : ℝ) • y
  have hz (l) : z l = x l / 2 + y l / 2 := by simp [z]; ring
  have hxy := mono hx hle
  have h := hs x hx y (fun l => (hx l).trans (hle l)) hne (1/2) (by norm_num) (by norm_num)
  rw [min_eq_left hxy] at h
  exact h.trans_le (mono (a := z) (fun l => by rw [hz]; linarith [hx l,hle l])
    (fun l => by rw [hz]; linarith [hle l]))

private lemma cost_update_sum {n k} (x : Fin n → Bundle k) (i : Fin n) (z : Bundle k) (l) :
    ∑ j, Function.update x i z j l = (∑ j, x j l) + (z l - x i l) := by
  have H (j : Fin n) : Function.update x i z j l =
      x j l + if j = i then z l - x i l else 0 := by
    by_cases h : j = i <;> simp [h,Function.update]
  simp_rw [H,sum_add_distrib]
  simp

private lemma clear_po {n m k} {M : Market n m k} (hn : 0 < n) (ha : M.Assumption2)
    {x y} (ho : M.IsParetoOptimal x y) : ∀ l, ∑ i, x i l = ∑ j, y j l := by
  classical
  intro l
  by_contra hh
  have hpos := lt_of_le_of_ne (ho.1.2.2 l) hh
  let i : Fin n := ⟨0,hn⟩
  let z := fun t => x i t + if t = l then (∑ j, y j l) - ∑ j, x j l else 0
  have hle : x i ≤ z := by
    intro t
    dsimp [z]
    split_ifs <;> linarith
  have hn' : x i ≠ z := by
    intro e
    have := congrFun e l
    simp [z] at this
    linarith
  have hu := utility_strict (ha.1 i).1 (ha.1 i).2.1 (ha.1 i).2.2 (ho.1.1 i) hle hn'
  apply ho.2
  refine ⟨Function.update x i z,y,⟨?_,ho.1.2.1,?_⟩,?_,fun _ => le_rfl,Or.inl ⟨i,by simpa using hu⟩⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa using (show z ∈ orthant k from fun t => (ho.1.1 i t).trans (hle t))
    · simpa [Function.update_of_ne h] using ho.1.1 j
  · intro t
    rw [cost_update_sum]
    by_cases h : t = l
    · subst t
      simp [z]
    · simpa [z,h] using ho.1.2.2 t
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hu.le
    · simp [Function.update_of_ne h]

private lemma upper_mix {k} {u : Bundle k → ℝ} (hs : IsStrictlyQuasiconcaveOn (orthant k) u)
    {x y : Bundle k} (hx : x ∈ orthant k) (hy : y ∈ orthant k)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : c ≤ u x) (h₂ : c ≤ u y) : c ≤ u (a • x + b • y) := by
  rcases ha.eq_or_lt with h | hap
  · have h' : b = 1 := by linarith
    simpa [← h,h'] using h₂
  rcases hb.eq_or_lt with h | hbp
  · have h' : a = 1 := by linarith
    simpa [← h,h'] using h₁
  by_cases he : x = y
  · simpa [he,← add_smul,hab] using h₂
  · have hh := hs x hx y hy he a hap (by linarith)
    rw [show 1-a=b by linarith] at hh
    exact (le_min h₁ h₂).trans hh.le

private lemma supporting {n m k} (M : Market n m k) (hm : M.Standing) (ha : M.Assumption2)
    {x y} (ho : M.IsParetoOptimal x y) :
    ∃ f : StrongDual ℝ (Bundle k), 0 < f (fun _ => 1) ∧
      (∀ z ∈ orthant k, 0 ≤ f z) ∧
      (∀ i z, z ∈ orthant k → M.u i (x i) ≤ M.u i z → f (x i) ≤ f z) ∧
      (∀ j z, z ∈ orthant k → M.d j z ≤ M.d j (y j) → f z ≤ f (y j)) := by
  classical
  have hc := clear_po hm.1 ha ho
  let F : Set (Bundle k) := {z | ∃ (v : Fin n → Bundle k) (w : Fin m → Bundle k),
    (∀ i, v i ∈ orthant k ∧ M.u i (x i) ≤ M.u i (v i)) ∧
    (∀ j, w j ∈ orthant k ∧ M.d j (w j) ≤ M.d j (y j)) ∧
    ∀ l, (∑ i, v i l) - ∑ j, w j l ≤ z l}
  have hbase (z : Bundle k) (hz : z ∈ orthant k) : z ∈ F := by
    exact ⟨x,y,fun i => ⟨ho.1.1 i,le_rfl⟩,fun j => ⟨ho.1.2.1 j,le_rfl⟩,
      fun l => by simpa [hc] using hz l⟩
  have hF : Convex ℝ F := by
    rintro _ ⟨v,w,hv,hw,hz⟩ _ ⟨v',w',hv',hw',hz'⟩ a b ha' hb hab
    refine ⟨fun i => a • v i + b • v' i,fun j => a • w j + b • w' j,?_,?_,?_⟩
    · intro i
      exact ⟨fun l => add_nonneg (mul_nonneg ha' ((hv i).1 l)) (mul_nonneg hb ((hv' i).1 l)),
        upper_mix (ha.1 i).2.2 (hv i).1 (hv' i).1 ha' hb hab (hv i).2 (hv' i).2⟩
    · intro j
      refine ⟨fun l => add_nonneg (mul_nonneg ha' ((hw j).1 l)) (mul_nonneg hb ((hw' j).1 l)),?_⟩
      have hh := (ha.2 j).2.2 _ (hw j).1 _ (hw' j).1 a ha' (by linarith)
      rw [show 1-a=b by linarith] at hh
      exact hh.trans (max_le (hw j).2 (hw' j).2)
    · intro l
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (hz l) ha',mul_le_mul_of_nonneg_left (hz' l) hb]
  let N : Set (Bundle k) := {z | ∀ l, z l < 0}
  have hN : Convex ℝ N := by
    intro x hx y hy a b ha hb hab l
    change a*x l+b*y l<0
    rcases ha.eq_or_lt with h|hp
    · simp [← h,show b=1 by linarith,hy l]
    · linarith [mul_neg_of_pos_of_neg hp (hx l),mul_nonpos_of_nonneg_of_nonpos hb (hy l).le]
  have hopen : IsOpen N := by
    change IsOpen {z : Bundle k | ∀ l, z l < 0}
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt (continuous_apply l) continuous_const
  have dis : Disjoint N F := by
    rw [Set.disjoint_left]
    rintro z hn ⟨v,w,hv,hw,hz⟩
    have hlt l : ∑ i, v i l < ∑ j, w j l := by linarith [hz l,hn l]
    have hpo : M.IsParetoOptimal v w := by
      refine ⟨⟨fun i => (hv i).1,fun j => (hw j).1, fun l => (hlt l).le⟩,?_⟩
      rintro ⟨v',w',hf,hu,hd,hs⟩
      apply ho.2
      refine ⟨v',w',hf, fun i => (hv i).2.trans (hu i),fun j => (hd j).trans (hw j).2,?_⟩
      rcases hs with ⟨i,hi⟩|⟨j,hj⟩
      · exact Or.inl ⟨i,(hv i).2.trans_lt hi⟩
      · exact Or.inr ⟨j,hj.trans_le (hw j).2⟩
    let l : Fin k := ⟨0,hm.2.2.1⟩
    exact (hlt l).ne (clear_po hm.1 ha hpo l)
  obtain ⟨f,c,hneg,hpos⟩ := geometric_hahn_banach_open hN hopen hF dis
  have hc0 : c ≤ 0 := by simpa using hpos 0 (hbase 0 (fun _ => le_rfl))
  have hscale (t : ℝ) (ht : 0 < t) : f ((-t) • (fun _ => 1 : Bundle k)) < c := by
    apply hneg
    intro l
    simpa using neg_lt_zero.mpr ht
  have hc' : 0 ≤ c := by
    have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), -t * f (fun _ => 1) ≤ c :=
      eventually_nhdsWithin_of_forall fun t ht => by simpa using (hscale t ht).le
    have lim : Tendsto (fun t : ℝ => -t * f (fun _ => 1)) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have H : Continuous (fun t : ℝ => -t * f (fun _ => 1)) := by fun_prop
      simpa using H.continuousAt (x := (0:ℝ)) |>.tendsto
    exact le_of_tendsto lim hh
  have H (z) (hz : z ∈ F) := hc'.trans (hpos z hz)
  refine ⟨f,?_,fun z hz => H z (hbase z hz),?_,?_⟩
  · have hh := hscale 1 one_pos
    simp at hh
    linarith
  · intro i z hz hu
    have hh : z - x i ∈ F := by
      refine ⟨Function.update x i z,y,?_,fun j => ⟨ho.1.2.1 j,le_rfl⟩,?_⟩
      · intro j
        by_cases h : j = i
        · subst j
          simpa using And.intro hz hu
        · simp [Function.update_of_ne h,ho.1.1 j]
      · intro l
        rw [cost_update_sum,hc]
        simp
    simpa using H _ hh
  · intro j z hz hd
    have hh : y j - z ∈ F := by
      refine ⟨x,Function.update y j z,fun i => ⟨ho.1.1 i,le_rfl⟩,?_,?_⟩
      · intro i
        by_cases h : i = j
        · subst i
          simpa using And.intro hz hd
        · simp [Function.update_of_ne h,ho.1.2.1 i]
      · intro l
        rw [cost_update_sum,hc]
        simp
    simpa using H _ hh

private lemma near_mix {k} {u : Bundle k → ℝ} (hu : ContinuousOn u (orthant k))
    {z w : Bundle k} (hz : z ∈ orthant k) (hw : w ∈ orthant k) {c : ℝ} (hh : u z < c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t) • z + t • w ∈ orthant k ∧ u ((1-t) • z + t • w) < c := by
  let v (t : ℝ) := (1-t) • z + t • w
  have hcont : Continuous v := by dsimp [v]; fun_prop
  have H : Tendsto v (𝓝[>] 0) (𝓝 z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [v] using hcont.continuousAt (x := 0) |>.tendsto
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), v t ∈ orthant k := by
    filter_upwards [ht,ht'] with t h₁ h₂ l
    exact add_nonneg (mul_nonneg (by linarith) (hz l)) (mul_nonneg h₂.le (hw l))
  have hh' := ((hu z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨H,hv⟩)).eventually_lt
    (tendsto_const_nhds (x := c)) hh
  exact (ht'.and (ht.and (hv.and hh'))).exists

private lemma support_ce {n m k} (M : Market n m k) (hm : M.Standing) (ha : M.Assumption2)
    {x y} (ho : M.IsParetoOptimal x y) (hne : (x,y) ≠ (0,0)) :
    ∃ (f : StrongDual ℝ (Bundle k)), (∀ z ∈ orthant k, 0 ≤ f z) ∧
    0 < ∑ i, f (x i) ∧
    (∀ i z, z ∈ orthant k → f z ≤ f (x i) → M.u i z ≤ M.u i (x i)) ∧
    (∀ j z, z ∈ orthant k → f (y j) ≤ f z → M.d j (y j) ≤ M.d j z) := by
  classical
  obtain ⟨f,h1,hpos,hu,hd⟩ := supporting M hm ha ho
  let one : Bundle k := fun _ => 1
  have hone : one ∈ orthant k := fun _ => zero_le_one
  have h0 : (0 : Bundle k) ∈ orthant k := fun _ => le_rfl
  have hclear : ∑ i, x i = ∑ j, y j := by
    ext l
    simpa [Finset.sum_apply] using clear_po hm.1 ha ho l
  have hyne : ∃ j l, 0 < y j l := by
    by_contra! hz
    have hy0 : y = 0 := funext fun j => funext fun l => le_antisymm (hz j l) (ho.1.2.1 j l)
    have hx0 : x = 0 := by
      funext i l
      have hc := clear_po hm.1 ha ho l
      simp [hy0] at hc
      exact congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun t => ho.1.1 t l)).1 hc) i
    exact hne (by simp [hx0,hy0])
  obtain ⟨j,l,hl⟩ := hyne
  have hj := (ha.2 j).2.1 0 h0 (y j) (ho.1.2.1 j) ⟨l,hl⟩
  obtain ⟨t,ht,_,hv,hv'⟩ := near_mix (ha.2 j).1 h0 hone hj
  have hj' := hd j _ hv hv'.le
  simp only [smul_zero,zero_add,map_smul,smul_eq_mul] at hj'
  have Hys : 0 < ∑ j, f (y j) := sum_pos' (fun j _ => hpos _ (ho.1.2.1 j))
    ⟨j,mem_univ _,(mul_pos ht h1).trans_le hj'⟩
  have Hxs : 0 < ∑ i, f (x i) := by simpa [← map_sum,hclear] using Hys
  have user (i) (z : Bundle k) (hz : z ∈ orthant k) (h : M.u i (x i) < M.u i z)
      (hx : 0 < f z) : f (x i) < f z := by
    have cont : ContinuousOn (fun w => -M.u i w) (orthant k) := (ha.1 i).1.neg
    obtain ⟨t,ht,_,hw,hh⟩ := near_mix cont hz h0 (neg_lt_neg h)
    have H := hu i _ hw (le_of_lt (neg_lt_neg_iff.mp hh))
    simp only [smul_zero,add_zero,map_smul,smul_eq_mul] at H
    nlinarith [mul_pos ht hx]
  obtain ⟨i0,_,hi0⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hpos _ (ho.1.1 i))).1 Hxs
  have definite (w : Bundle k) (hw : w ∈ orthant k) (hw' : w ≠ 0) : 0 < f w := by
    have hle : x i0 ≤ x i0 + w := fun l => le_add_of_nonneg_right (hw l)
    have hne' : x i0 ≠ x i0 + w := by simpa using hw'
    have him := utility_strict (ha.1 i0).1 (ha.1 i0).2.1 (ha.1 i0).2.2 (ho.1.1 _) hle hne'
    have hcost : 0 < f (x i0 + w) := by rw [map_add]; linarith [hpos w hw]
    have H := user i0 _ (fun l => add_nonneg (ho.1.1 _ _) (hw l)) him hcost
    change f (x i0) < f (x i0 + w) at H
    rwa [map_add, lt_add_iff_pos_right] at H
  refine ⟨f,hpos,Hxs,?_,?_⟩
  · intro i z hz hc
    by_contra! hh
    by_cases hz' : z = 0
    · subst z
      by_cases hx : x i = 0
      · simp [hx] at hh
      · have H := utility_strict (ha.1 i).1 (ha.1 i).2.1 (ha.1 i).2.2 h0 (ho.1.1 i) (Ne.symm hx)
        linarith
    · exact (user i z hz hh (definite z hz hz')).not_ge hc
  · intro j z hz hc
    by_contra! hh
    obtain ⟨t,ht,_,hw,hw'⟩ := near_mix (ha.2 j).1 hz
      (show z + one ∈ orthant k from fun l => add_nonneg (hz l) (hone l)) hh
    have H := hd j _ hw hw'.le
    simp only [map_add,map_smul,smul_eq_mul] at H
    change 0 < f one at h1
    nlinarith [mul_pos ht h1]

theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (xh : Fin n → Fin k → ℝ) (yh : Fin m → Fin k → ℝ) (hPO : M.IsParetoOptimal xh yh)
    (hne : (xh, yh) ≠ (0, 0)) :
    ∃ (Bh : Fin n → ℝ) (Eh : Fin m → ℝ) (ph : Fin k → ℝ),
      ∑ i, Bh i = ∑ i, M.B i ∧ ∑ j, Eh j = ∑ i, M.B i ∧
        IsCE M.u M.d Bh Eh ph xh yh := by
  classical
  obtain ⟨f,hpos,hx,hu,hd⟩ := support_ce M hM hA2 hPO hne
  have hc := clear_po hM.1 hA2 hPO
  have hy : ∑ i, xh i = ∑ j, yh j := by ext l; simpa [Finset.sum_apply] using hc l
  have he : ∑ i, f (xh i) = ∑ j, f (yh j) := by simp_rw [← map_sum,hy]
  let a := (∑ i, M.B i) / ∑ i, f (xh i)
  have ha : 0 < a := div_pos (sum_pos' (fun i _ => (hM.2.2.2.1 i).le)
    ⟨⟨0,hM.1⟩,mem_univ _,hM.2.2.2.1 _⟩) hx
  let unit (l : Fin k) : Bundle k := fun t => if t = l then 1 else 0
  let p := fun l => a * f (unit l)
  have hval (z : Bundle k) : cost p z = a * f z := by
    have hz : (∑ l, z l • unit l) = z := by ext t; simp [Finset.sum_apply,unit,mul_ite]
    calc
      cost p z = a * ∑ l, f (z l • unit l) := by simp [cost,p,mul_sum,mul_left_comm,mul_comm,mul_assoc]
      _ = a * f z := by rw [← map_sum,hz]
  have H : a * (∑ i, f (xh i)) = ∑ i, M.B i := div_mul_cancel₀ _ hx.ne'
  refine ⟨fun i => a*f (xh i),fun j => a*f (yh j),p,by simpa [← mul_sum] using H,
    by simpa [← mul_sum,← he] using H,?_,?_,?_,hc⟩
  · intro l
    apply mul_nonneg ha.le (hpos _ ?_)
    intro t
    simp [unit]
    split <;> norm_num
  · intro i
    refine ⟨⟨hPO.1.1 i,(hval _).le⟩,?_⟩
    intro z hz
    apply hu i z hz.1
    have H := hz.2
    rw [hval] at H
    exact le_of_mul_le_mul_left H ha
  · intro j
    refine ⟨⟨hPO.1.2.1 j,(hval _).ge⟩,?_⟩
    intro z hz
    apply hd j z hz.1
    have H := hz.2
    rw [hval] at H
    exact le_of_mul_le_mul_left H ha
