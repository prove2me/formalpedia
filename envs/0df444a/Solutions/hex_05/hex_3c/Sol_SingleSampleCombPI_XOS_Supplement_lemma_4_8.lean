-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:43.51338+00:00
-- url     : https://prove2.me/submissions/ddc4a2e8-8c94-4a34-b166-fcc4d980160a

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

private noncomputable def weight {n m : ℕ} (b : Fin n → Buyer m)
    (j : Fin m) (w : ℝ) (e : DivConfig n m) : ℝ :=
  e.2.1 j * (if w ≤ (b e.1).q e.2.1 j then 1 else 0)

private noncomputable def layer {n m : ℕ} (b : Fin n → Buyer m)
    (I : Finset (DivConfig n m)) (j : Fin m) (w : ℝ) : ℝ := min 1 (∑ e ∈ I, weight b j w e)

private lemma configFormula {n m : ℕ} (b : Fin n → Buyer m) (hb : ∀ i, (b i).Valid .divisible)
    (I : Finset (DivConfig n m)) :
    divisibleConfigObj b I = ∑ j, ∫ w in Set.Ioi (0:ℝ), layer b I j w ∧
      ∀ j, IntegrableOn (layer b I j) (Set.Ioi 0) := by
  let L := I.toList
  let p := fun j (k : Fin L.length) => (b (L.get k).1).q (L.get k).2.1 j
  let x := fun j (k : Fin L.length) => (L.get k).2.1 j
  have hp (k : Fin L.length) (j) : 0 ≤ p j k := ((hb _).2 _ (L.get k).2.2).1 j
  have hx (k : Fin L.length) : InDom .divisible (L.get k).2.1 := (L.get k).2.2
  have eq (j) : layer b I j = fun w => min 1 (mass (p j) (x j) w) := by
    funext w
    exact congrArg (min (1:ℝ)) ((Finset.sum_map_toList I (weight b j w)).symm.trans
      (sum_get L (weight b j w)).symm)
  constructor
  · simp_rw [eq]
    exact fdCake (fun k : Fin L.length => b (L.get k).1) (fun k => (L.get k).2.1) hp hx
  · intro j
    rw [eq]
    exact (best _ _ (fun i => hp i j) (fun i => hx i j) 1 (oneDom .divisible)).1

theorem solution {n m : ℕ} (b : Fin n → Buyer m)
    (hb : ∀ i, (b i).Valid .divisible) :
    divisibleConfigObj b ∅ = 0 ∧
    (∀ I, 0 ≤ divisibleConfigObj b I) ∧
    (∀ I J, I ⊆ J → divisibleConfigObj b I ≤ divisibleConfigObj b J) ∧
    @SubsamplingSM.Offline.IsSubmodular (DivConfig n m)
      (Classical.decEq _) (divisibleConfigObj b) := by
  classical
  have rep := configFormula b hb
  have hn (j w e) : 0 ≤ weight b j w e := mul_nonneg (e.2.2 j).1 (by split <;> norm_num)
  have inc (I J : Finset (DivConfig n m)) (h : I ⊆ J) (j w) :
      (∑ e ∈ I, weight b j w e) ≤ ∑ e ∈ J, weight b j w e :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun e _ _ => hn j w e
  have he : divisibleConfigObj b ∅ = 0 := by rw [(rep ∅).1]; simp [layer]
  have mono (I J : Finset (DivConfig n m)) (h : I ⊆ J) :
      divisibleConfigObj b I ≤ divisibleConfigObj b J := by
    rw [(rep I).1, (rep J).1]
    exact Finset.sum_le_sum fun j _ => integral_mono ((rep I).2 j) ((rep J).2 j)
      (fun w => min_le_min le_rfl (inc I J h j w))
  refine ⟨he, fun I => he ▸ mono ∅ I (Finset.empty_subset I), mono, ?_⟩
  letI : DecidableEq (DivConfig n m) := Classical.decEq _
  intro I J e hij heJ
  have heI : e ∉ I := fun h => heJ (hij h)
  rw [(rep (insert e J)).1, (rep J).1, (rep (insert e I)).1, (rep I).1,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_sub ((rep _).2 j) ((rep _).2 j), ← integral_sub ((rep _).2 j) ((rep _).2 j)]
  refine integral_mono (((rep _).2 j).sub ((rep _).2 j)) (((rep _).2 j).sub ((rep _).2 j)) ?_
  intro w
  simp only [Pi.sub_apply, layer, Finset.sum_insert heI, Finset.sum_insert heJ]
  have h := inc I J hij j w
  have hw := hn j w e
  simp only [min_def]
  split_ifs <;> linarith
