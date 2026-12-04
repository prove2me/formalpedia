-- Prove2me | solution 1 for atomicMeasureEqualityTransfersByCountableTestsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:55.421997+00:00
-- url     : https://prove2.me/submissions/26dce028-1a70-42f4-aa2a-64021cc9309e

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem simpleAtomicMeasuresEqOfCountableSlabTestsV9
    {E : Type} [MeasurableSpace E]
    (C : Nat → Set E) (hC : ∀ j, MeasurableSet (C j))
    (hSep : ∀ x y : E, (∀ j, x ∈ C j ↔ y ∈ C j) → x = y)
    (B : Nat → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hCover : ⋃ j, B j = Set.univ)
    (μ ν : Measure E) (hμfin : ∀ j, μ (B j) ≠ ⊤) (hνfin : ∀ j, ν (B j) ≠ ⊤)
    (A A' : Set E)
    (hμ : μ = Measure.sum (fun a : A => Measure.dirac a.val))
    (hν : ν = Measure.sum (fun a : A' => Measure.dirac a.val))
    (hEq : ∀ j (F G : Finset Nat), μ (B j ∩ {x | (∀ k ∈ F, x ∈ C k) ∧ (∀ k ∈ G, x ∉ C k)}) =
      ν (B j ∩ {x | (∀ k ∈ F, x ∈ C k) ∧ (∀ k ∈ G, x ∉ C k)})) :
    μ = ν := by
  classical
  have hAtom (a : E) (j : Nat) (haj : a ∈ B j) : μ {a} = ν {a} := by
    let D (k : Nat) : Set E := if a ∈ C k then C k else (C k)ᶜ
    have hD (k : Nat) : MeasurableSet (D k) := by
      by_cases hk : a ∈ C k
      · simpa [D,hk] using hC k
      · simpa [D,hk] using (hC k).compl
    let W (n : Nat) := B j ∩ ⋂ k ∈ Finset.range n, D k
    have hW (n : Nat) : MeasurableSet (W n) := by
      exact (hB j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hD k)
    have hW0 : W 0 = B j := by ext x; simp [W]
    have hm : Antitone W := by
      intro x y hxy a ha
      refine ⟨ha.1,Set.mem_iInter.mpr ?_⟩
      intro k
      apply Set.mem_iInter.mpr
      intro hk
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 k)
        (Finset.range_mono hxy hk)
    have he : (⋂ n, W n) = {a} := by
      ext x
      constructor
      · intro hx
        have hx' := Set.mem_iInter.mp hx
        apply Set.mem_singleton_iff.mpr
        apply hSep x a
        intro k
        have hd : x ∈ D k :=
          Set.mem_iInter.mp (Set.mem_iInter.mp (hx' (k+1)).2 k) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        by_cases ha : a ∈ C k <;> simp [D,ha] at hd ⊢ <;> exact hd
      · intro hx
        have hxa : x = a := hx
        subst x
        refine Set.mem_iInter.mpr (fun n => ⟨haj,Set.mem_iInter.mpr ?_⟩)
        intro k
        exact Set.mem_iInter.mpr (fun _ => by by_cases hk : a ∈ C k <;> simp [D,hk])
    have hEach (n : Nat) : μ (W n) = ν (W n) := by
      let F := (Finset.range n).filter (fun k => a ∈ C k)
      let G := (Finset.range n).filter (fun k => a ∉ C k)
      have he : W n =
          B j ∩ {x | (∀ k ∈ F, x ∈ C k) ∧ (∀ k ∈ G, x ∉ C k)} := by
        ext x
        simp only [W,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx,h⟩
          refine ⟨hx,?_,?_⟩
          · intro k hk
            obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hk
            simpa only [D,if_pos ha] using h k hk
          · intro k hk
            obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hk
            simpa only [D,if_neg ha,Set.mem_compl_iff] using h k hk
        · rintro ⟨hx,hf,hg⟩
          refine ⟨hx,fun k hk => ?_⟩
          by_cases ha : a ∈ C k
          · simpa only [D,if_pos ha] using hf k (Finset.mem_filter.mpr ⟨hk,ha⟩)
          · simpa only [D,if_neg ha,Set.mem_compl_iff] using hg k (Finset.mem_filter.mpr ⟨hk,ha⟩)
      rw [he]
      exact hEq j F G
    rw [← he,hm.measure_iInter (fun n => (hW n).nullMeasurableSet) ⟨0,hW0 ▸ hμfin j⟩,
      hm.measure_iInter (fun n => (hW n).nullMeasurableSet) ⟨0,hW0 ▸ hνfin j⟩]
    simp only [hEach]
  have hA (a : E) : MeasurableSet ({a} : Set E) := by
    let D (k : Nat) : Set E := if a ∈ C k then C k else (C k)ᶜ
    have he : {a} = ⋂ k, D k := by
      ext x
      constructor
      · intro hx
        have hxa : x = a := hx
        subst x
        exact Set.mem_iInter.mpr (fun j => by by_cases hj : a ∈ C j <;> simp [D,hj])
      · intro hx
        apply Set.mem_singleton_iff.mpr
        apply hSep x a
        intro j
        have h := Set.mem_iInter.mp hx j
        by_cases hj : a ∈ C j <;> simp [D,hj] at h ⊢ <;> exact h
    rw [he]
    exact MeasurableSet.iInter (fun k => by
      by_cases hk : a ∈ C k
      · simpa only [D,if_pos hk] using hC k
      · simpa only [D,if_neg hk] using (hC k).compl)
  have hZero (T : Set E) (a : E) :
      (Measure.sum (fun x : T => Measure.dirac x.val)) {a} = (if a ∈ T then 1 else 0) := by
    rw [Measure.sum_apply _ (hA a)]
    by_cases ha : a ∈ T
    · let z : T := ⟨a,ha⟩
      rw [if_pos ha,tsum_eq_single z]
      · simp [z,Measure.dirac_apply' _ (hA a)]
      · intro b hb
        rw [Measure.dirac_apply' _ (hA a),Set.indicator_of_notMem]
        intro h
        exact hb (Subtype.ext (Set.mem_singleton_iff.mp h))
    · rw [if_neg ha]
      have he (b : T) : Measure.dirac b.val {a} = 0 := by
        rw [Measure.dirac_apply' _ (hA a),Set.indicator_of_notMem]
        intro hb
        exact ha ((Set.mem_singleton_iff.mp hb) ▸ b.property)
      simp_rw [he,tsum_zero]
  have hAA : A = A' := by
    ext a
    have hIn : a ∈ ⋃ j, B j := hCover.symm ▸ (Set.mem_univ a)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hIn
    have hh := hAtom a j hj
    rw [hμ,hν,hZero,hZero] at hh
    by_cases h : a ∈ A <;> by_cases h' : a ∈ A' <;> simp [h,h'] at hh ⊢
  rw [hμ,hν,hAA]
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) (f : Ω → W) (hf : Measurable f)
    (C : Nat → Set E) (hC : ∀ j, MeasurableSet (C j))
    (hSep : ∀ x y : E, (∀ j, x ∈ C j ↔ y ∈ C j) → x = y)
    (B : Nat → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hCover : ⋃ j, B j = Set.univ)
    (N M : W → Measure E) (hN : Measurable N) (hM : Measurable M)
    (hSource : ∀ᵐ w ∂P, N (f w) = M (f w))
    (hFinite : ∀ᵐ z ∂(Measure.map f P), ∀ j, N z (B j) ≠ ⊤ ∧ M z (B j) ≠ ⊤)
    (hAtomic : ∀ᵐ z ∂(Measure.map f P), ∃ A A' : Set E,
      N z = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      M z = Measure.sum (fun a : A' => Measure.dirac a.val)) :
    ∀ᵐ z ∂(Measure.map f P), N z = M z := by
  classical
  let D (F G : Finset Nat) : Set E := {x | (∀ k ∈ F, x ∈ C k) ∧ (∀ k ∈ G, x ∉ C k)}
  have hD (F G : Finset Nat) : MeasurableSet (D F G) := by
    have he : D F G = (⋂ i ∈ F, C i) ∩ (⋂ i ∈ G, (C i)ᶜ) := by
      ext x
      simp [D]
    rw [he]
    exact (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => hC i))).inter
      (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => (hC i).compl)))
  have hTest : ∀ᵐ z ∂(Measure.map f P), ∀ j F G, N z (B j ∩ D F G) = M z (B j ∩ D F G) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun F => ae_all_iff.mpr fun G => ?_
    let U := B j ∩ D F G
    have hU : MeasurableSet U := (hB j).inter (hD F G)
    let V : Set W := {z | N z U = M z U}
    have hm : MeasurableSet V := measurableSet_eq_fun
      ((Measure.measurable_coe hU).comp hN) ((Measure.measurable_coe hU).comp hM)
    have h0 : ∀ᵐ w ∂P, f w ∈ V := by
      filter_upwards [hSource] with w hw
      change N (f w) U = M (f w) U
      rw [hw]
    change ∀ᵐ z ∂(Measure.map f P), z ∈ V
    apply ae_iff.mpr
    have he : {z | ¬ z ∈ V} = Vᶜ := rfl
    rw [he,Measure.map_apply hf hm.compl]
    exact ae_iff.mp h0
  filter_upwards [hFinite,hAtomic,hTest] with z hf' ⟨A,A',hA,hA'⟩ hEq
  exact simpleAtomicMeasuresEqOfCountableSlabTestsV9 C hC hSep B hB hCover (N z) (M z)
    (fun j => (hf' j).1) (fun j => (hf' j).2) A A' hA hA' hEq
