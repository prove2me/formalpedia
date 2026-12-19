-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:43.147208+00:00
-- url     : https://prove2.me/submissions/b34a4696-9e99-4fff-8e2e-ab1a36a4465c

import Mathlib
import Definitions.hex_6e.hex_96.Def_SingleSampleCombPI_XOS_Supplement_Continuous

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)

private lemma sum_get {α : Type} (L : List α) (f : α → ℝ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  calc
    _ = (List.map f (List.ofFn L.get)).sum := by rw [List.map_ofFn, List.sum_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

private lemma mass_nonneg {m : ℕ} (H : FrozenHistory m) (j : Fin m) (w : ℝ) :
    0 ≤ layerMass H j w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (e.amount.2 j).1 (by split <;> norm_num)

private lemma mass_append {m : ℕ} (H K : FrozenHistory m) (j : Fin m) (w : ℝ) :
    layerMass (H ++ K) j w = layerMass H j w + layerMass K j w := by
  simp [layerMass]

private lemma mass_integrable {m : ℕ} (H : FrozenHistory m) (j : Fin m) (F : ℝ → ℝ)
    (h0 : F 0 = 0) : IntegrableOn (fun w => F (layerMass H j w)) (Set.Ioi 0) := by
  induction H generalizing F with
  | nil => simp [layerMass, h0]
  | cons a H ih =>
    let I := Set.Iic (a.price j)
    have hi : MeasurableSet I := measurableSet_Iic
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    have hμ : μ I ≠ ⊤ := by
      unfold μ I
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
      simp [Real.volume_Ioc]
    have hf : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w)) I μ := by
      have h := (ih (fun t => F (a.amount.1 j + t) - F (a.amount.1 j)) (by simp))
      have h' : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w) - F (a.amount.1 j)) I μ :=
        Integrable.integrableOn h
      simpa [Pi.add_def] using h'.add (integrableOn_const (C := F (a.amount.1 j)) hμ)
    have hg : IntegrableOn (fun w => F (layerMass H j w)) Iᶜ μ :=
      Integrable.integrableOn (ih F h0)
    have hfun : (fun w => F (layerMass (a::H) j w)) = I.piecewise
        (fun w => F (a.amount.1 j + layerMass H j w)) (fun w => F (layerMass H j w)) := by
      funext w
      by_cases h : w ≤ a.price j <;> simp [layerMass, I, Set.piecewise, h]
    rw [hfun]
    exact Integrable.piecewise hi hf hg

private lemma frozenFD {m : ℕ} (H : FrozenHistory m) (hh : H.Valid) :
    historyFD H = ∑ j, ∫ w in Set.Ioi (0:ℝ), min 1 (layerMass H j w) := by
  unfold historyFD
  rw [fdCake _ _ (fun i j => hh _ (List.get_mem H i) j) (fun i => (H.get i).amount.2)]
  apply Finset.sum_congr rfl
  intro j _
  unfold cake
  congr 1
  funext w
  exact congrArg (min (1:ℝ)) (sum_get H (fun e => e.amount.1 j * (if w ≤ e.price j then 1 else 0)))

private lemma mass_anti {m : ℕ} (H : FrozenHistory m) (j : Fin m) : Antitone (layerMass H j) := by
  intro u v huv
  induction H with
  | nil => simp [layerMass]
  | cons e H ih =>
    have h : e.amount.1 j * (if v ≤ e.price j then 1 else 0) ≤
        e.amount.1 j * (if u ≤ e.price j then 1 else 0) := by
      apply mul_le_mul_of_nonneg_left _ (e.amount.2 j).1
      split_ifs <;> norm_num <;> linarith
    exact add_le_add h ih

private lemma capInt {m : ℕ} (H : FrozenHistory m) (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun w => min c (layerMass H j w)) (Set.Ioi 0) :=
  mass_integrable H j (min c) (min_eq_right hc)

private lemma priceInt (a p : ℝ) (hp : 0 ≤ p) :
    IntegrableOn (fun w => a * (if w ≤ p then 1 else 0)) (Set.Ioi (0:ℝ)) ∧
    (∫ w in Set.Ioi (0:ℝ), a * (if w ≤ p then 1 else 0)) = p * a := by
  have h := linearCake (fun _ : Fin 1 => p) (fun _ => a) (fun _ => hp)
  unfold mass at h
  simpa using h

private lemma truncCont {m : ℕ} (H : FrozenHistory m) :
    ContinuousOn (fun x : Vec m => truncatedFD H (fun j => 1 - x j))
      {x | InDom .divisible x} := by
  unfold truncatedFD
  refine continuousOn_finsetSum _ fun j _ => ?_
  intro x hx
  apply continuousWithinAt_of_dominated (bound := layerMass H j)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (capInt H j (sub_nonneg.mpr (hy j).2)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sub_nonneg.mpr (hy j).2) (mass_nonneg H j w))]
    exact min_le_right _ _
  · exact mass_integrable H j id rfl
  · exact Filter.Eventually.of_forall fun w =>
      ((continuous_const.sub (continuous_apply j)).min continuous_const).continuousWithinAt

private noncomputable def splitLayer {m : ℕ} (H : FrozenHistory m) (p : Vec m) (z : Cube m)
    (j : Fin m) (w : ℝ) : ℝ :=
  z.1 j * (if w ≤ p j then 1 else 0) + min (1 - z.1 j) (layerMass H j w)

private lemma splitLayerFormula {m : ℕ} (H : FrozenHistory m) (p : Vec m)
    (hp : ∀ j, 0 ≤ p j) (z : Cube m) :
    dot p z.1 + truncatedFD H (fun j => 1-z.1 j) =
      ∑ j, ∫ w in Set.Ioi (0:ℝ), splitLayer H p z j w ∧
    ∀ j, IntegrableOn (splitLayer H p z j) (Set.Ioi 0) := by
  constructor
  · unfold dot truncatedFD splitLayer
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (priceInt (z.1 j) (p j) (hp j)).1 (capInt H j (sub_nonneg.mpr (z.2 j).2)),
      (priceInt _ _ (hp j)).2]
  · exact fun j => (priceInt (z.1 j) (p j) (hp j)).1.add (capInt H j (sub_nonneg.mpr (z.2 j).2))

private lemma freezeValid {m : ℕ} (H : FrozenHistory m) (hH : H.Valid) (b : Buyer m)
    (hb : b.Valid .divisible) (x : Cube m) : (H ++ [freeze b x]).Valid := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact hH e he
  · rw [List.mem_singleton.mp he]; exact (hb.2 _ x.2).1

private lemma below {m : ℕ} (H : FrozenHistory m) (hH : H.Valid) (b : Buyer m)
    (hb : b.Valid .divisible) (x : Cube m) :
    surrogate H b x.1 ≤ historyFD (H ++ [freeze b x]) := by
  have hh := splitLayerFormula H _ (hb.2 _ x.2).1 x
  unfold surrogate
  rw [← (hb.2 _ x.2).2.1, hh.1, frozenFD _ (freezeValid H hH b hb x)]
  refine Finset.sum_le_sum fun j _ => integral_mono (hh.2 j) (capInt _ _ zero_le_one) ?_
  intro w
  simp only [mass_append]
  have h := (x.2 j).1
  simp only [splitLayer, show layerMass [freeze b x] j w =
    x.1 j * (if w ≤ b.q x.1 j then 1 else 0) by simp [layerMass, freeze]]
  apply le_min
  · have hu : x.1 j * (if w ≤ b.q x.1 j then 1 else 0) ≤ x.1 j :=
      mul_le_of_le_one_right h (by split <;> norm_num)
    linarith [min_le_left (1-x.1 j) (layerMass H j w)]
  · rw [add_comm]
    exact add_le_add_left (min_le_right _ _) _

private lemma above {m : ℕ} (H : FrozenHistory m) (hH : H.Valid) (b : Buyer m)
    (hb : b.Valid .divisible) (x : Cube m) :
    ∃ z : Cube m, historyFD (H ++ [freeze b x]) ≤ surrogate H b z.1 := by
  let p := b.q x.1
  let c := fun j => min (x.1 j) (1 - min 1 (layerMass H j (p j)))
  have hcx (j) : c j ≤ x.1 j := min_le_left _ _
  let z : Cube m := ⟨c, fun j => ⟨le_min (x.2 j).1 (sub_nonneg.mpr (min_le_left _ _)),
    (hcx j).trans (x.2 j).2⟩⟩
  refine ⟨z, ?_⟩
  have hh := splitLayerFormula H p (hb.2 _ x.2).1 z
  have hv : dot p z.1 ≤ b.v z.1 := (hb.2 _ x.2).2.2 _ z.2 hcx
  unfold surrogate
  apply le_trans _ (add_le_add_left hv _)
  rw [hh.1, frozenFD _ (freezeValid H hH b hb x)]
  refine Finset.sum_le_sum fun j _ => integral_mono (capInt _ _ zero_le_one) (hh.2 j) ?_
  intro w
  simp only [mass_append]
  have he : layerMass [freeze b x] j w = x.1 j * (if w ≤ p j then 1 else 0) := by
    simp [layerMass, freeze, p]
  rw [he]
  unfold splitLayer
  change min 1 _ ≤ c j * _ + min (1-c j) (layerMass H j w)
  have hx := (x.2 j).1
  have hm : w ≤ p j → layerMass H j (p j) ≤ layerMass H j w := fun h => mass_anti H j h
  have hl : ¬ w ≤ p j → layerMass H j w ≤ layerMass H j (p j) :=
    fun h => mass_anti H j (le_of_not_ge h)
  unfold c
  split_ifs with h
  · specialize hm h
    simp only [mul_one, min_def]
    split_ifs <;> linarith
  · specialize hl h
    simp only [mul_zero, zero_add, add_zero, min_def]
    split_ifs <;> linarith

theorem solution {m : ℕ} (H : FrozenHistory m) (hH : H.Valid)
    (b : Buyer m) (hb : b.Valid .divisible)
    (hc : ContinuousOn b.v {x | InDom .divisible x}) :
    (∃ x : Vec m, CubeMaximizer (surrogate H b) x) ∧
    ∀ x : Cube m, CubeMaximizer (surrogate H b) x.1 →
      ∀ y : Cube m,
        historyFD (H ++ [freeze b y]) - historyFD H ≤
          historyFD (H ++ [freeze b x]) - historyFD H := by
  constructor
  · have cube : {x : Vec m | InDom .divisible x} = Set.Icc 0 1 := by
      ext x
      exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
    have hk : IsCompact {x : Vec m | InDom .divisible x} := cube ▸ isCompact_Icc
    obtain ⟨x, hx, hmax⟩ := hk.exists_isMaxOn
      ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (hc.add (truncCont H))
    exact ⟨x, hx, fun _ hy => hmax hy⟩
  · intro x hx y
    obtain ⟨z, hz⟩ := above H hH b hb y
    exact sub_le_sub (hz.trans ((hx.2 _ z.2).trans (below H hH b hb x))) le_rfl
