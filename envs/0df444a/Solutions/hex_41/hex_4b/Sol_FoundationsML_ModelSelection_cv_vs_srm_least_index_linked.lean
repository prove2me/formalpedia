-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_vs_srm_least_index_linked
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:32:16.286962+00:00
-- url     : https://prove2.me/submissions/4d17ff12-8627-4e01-8841-1f71c2f5fffd

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

set_option autoImplicit false

open MeasureTheory

namespace CvLinkCex

/-- All `±1`-valued functions on `Fin 400`. -/
def H : Set (Fin 400 → ℝ) := {h | ∀ x, h x = 1 ∨ h x = -1}

/-- The training-set memorizer: `1` on the sample, `-1` elsewhere. -/
noncomputable def bad (S : Fin 100 → Fin 400) : Fin 400 → ℝ :=
  fun x => if x ∈ Set.range S then 1 else -1

/-- The uniform distribution on `Fin 400`. -/
noncomputable def D : Measure (Fin 400) := (PMF.uniformOfFintype (Fin 400)).toMeasure

instance : IsProbabilityMeasure D := by
  unfold D; infer_instance

theorem bad_mem (S : Fin 100 → Fin 400) : bad S ∈ H := by
  intro x; unfold bad; split_ifs <;> simp

theorem one_mem : (fun _ : Fin 400 => (1 : ℝ)) ∈ H := fun _ => Or.inl rfl

theorem emp_nonneg {n : ℕ} (S : Fin n → Fin 400) (h : Fin 400 → ℝ) :
    0 ≤ FoundationsML.ModelSelection.EmpiricalError S (fun _ => (1 : ℝ)) h := by
  unfold FoundationsML.ModelSelection.EmpiricalError; positivity

theorem emp_bad (S : Fin 100 → Fin 400) :
    FoundationsML.ModelSelection.EmpiricalError S (fun _ => (1 : ℝ)) (bad S) = 0 := by
  unfold FoundationsML.ModelSelection.EmpiricalError
  rw [Finset.card_eq_zero.mpr]
  · simp
  · rw [Finset.filter_eq_empty_iff]
    intro i _
    simp [bad]

theorem emp_self {n : ℕ} (S : Fin n → Fin 400) :
    FoundationsML.ModelSelection.EmpiricalError S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = 0 := by
  unfold FoundationsML.ModelSelection.EmpiricalError
  simp

theorem least_le (h : Fin 400 → ℝ) (hh : h ∈ H) :
    FoundationsML.ModelSelection.LeastIndex (fun _ : ℕ => H) h ≤ 1 := by
  unfold FoundationsML.ModelSelection.LeastIndex
  exact Nat.sInf_le ⟨le_rfl, hh⟩

theorem sqrt_log_zero (n : ℕ) (hn : n ≤ 1) (y : ℝ) (hy : 0 < y) :
    Real.sqrt (Real.log (n : ℝ) / y) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ hy.le
  apply Real.log_nonpos (Nat.cast_nonneg n)
  exact_mod_cast hn

theorem sqrt_log_zero' (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (y : ℝ) (hy : 0 < y) :
    Real.sqrt (Real.log x / y) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0 h1) hy.le

theorem gen_one :
    FoundationsML.ModelSelection.GeneralizationError D (fun _ : Fin 400 => (1 : ℝ))
      (fun _ : Fin 400 => (1 : ℝ)) = 0 := by
  unfold FoundationsML.ModelSelection.GeneralizationError
  simp

theorem D_single (a : Fin 400) : (D {a}).toReal = 1 / 400 := by
  unfold D
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), PMF.uniformOfFintype_apply]
  simp

theorem gen_bad (S : Fin 100 → Fin 400) :
    3 / 4 ≤ FoundationsML.ModelSelection.GeneralizationError D (fun _ : Fin 400 => (1 : ℝ))
      (bad S) := by
  unfold FoundationsML.ModelSelection.GeneralizationError
  have hset : {x | bad S x ≠ (fun _ : Fin 400 => (1 : ℝ)) x} = (Set.range S)ᶜ := by
    ext x
    simp only [bad, Set.mem_setOf_eq, Set.mem_compl_iff]
    split_ifs with hx <;> simp [hx]; norm_num
  rw [hset]
  have hu : D.real (Set.range S) ≤ 1 / 4 := by
    rw [← Set.iUnion_singleton_eq_range]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp only [Measure.real, D_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hc := measureReal_compl (μ := D) (s := Set.range S) (Set.toFinite _).measurableSet
  simp only [Measure.real] at hc hu ⊢
  rw [hc]
  simp
  linarith


/-- Memorizer of `S1` and of an extra set `T`. -/
noncomputable def memo (S1 : Fin 100 → Fin 400) (T : Finset (Fin 400)) : Fin 400 → ℝ :=
  fun x => if x ∈ Set.range S1 ∨ x ∈ T then 1 else -1

noncomputable def Tk (k : ℕ) : Finset (Fin 400) :=
  match (Encodable.decode (k - 2) : Option (Finset (Fin 400))) with
  | some s => s
  | none => ∅

noncomputable def erm (S1 : Fin 100 → Fin 400) (k : ℕ) : Fin 400 → ℝ :=
  if k = 1 then fun _ => 1 else memo S1 (Tk k)

noncomputable def sel (S2 : Fin 100 → Fin 400) : Finset (Fin 400) :=
  Finset.univ.filter (fun x => x ∈ Set.range S2)

noncomputable def kcv (S2 : Fin 100 → Fin 400) : ℕ := Encodable.encode (sel S2) + 2

theorem Tk_kcv (S2 : Fin 100 → Fin 400) : Tk (kcv S2) = sel S2 := by
  unfold Tk kcv
  simp [Encodable.encodek]

theorem memo_mem (S1 : Fin 100 → Fin 400) (T : Finset (Fin 400)) : memo S1 T ∈ H := by
  intro x; unfold memo; split_ifs <;> simp

theorem erm_mem (S1 : Fin 100 → Fin 400) (k : ℕ) : erm S1 k ∈ H := by
  unfold erm; split_ifs
  · exact one_mem
  · exact memo_mem _ _

theorem emp_erm (S1 : Fin 100 → Fin 400) (k : ℕ) :
    FoundationsML.ModelSelection.EmpiricalError S1 (fun _ => (1 : ℝ)) (erm S1 k) = 0 := by
  unfold erm; split_ifs
  · exact emp_self S1
  · unfold FoundationsML.ModelSelection.EmpiricalError
    rw [Finset.card_eq_zero.mpr]
    · simp
    · rw [Finset.filter_eq_empty_iff]
      intro i _
      simp [memo]

theorem emp_cv (S1 S2 : Fin 100 → Fin 400) :
    FoundationsML.ModelSelection.EmpiricalError S2 (fun _ => (1 : ℝ)) (erm S1 (kcv S2)) = 0 := by
  have hk : kcv S2 ≠ 1 := by unfold kcv; omega
  unfold erm; rw [if_neg hk, Tk_kcv]
  unfold FoundationsML.ModelSelection.EmpiricalError
  rw [Finset.card_eq_zero.mpr]
  · simp
  · rw [Finset.filter_eq_empty_iff]
    intro i _
    simp [memo, sel]

theorem least_one : FoundationsML.ModelSelection.LeastIndex (fun _ : ℕ => H)
    (fun _ : Fin 400 => (1 : ℝ)) = 1 := by
  apply le_antisymm (least_le _ one_mem)
  have := Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ (fun _ : Fin 400 => (1 : ℝ)) ∈ (fun _ : ℕ => H) k})
    ⟨1, le_rfl, one_mem⟩
  exact this.1

theorem gen_cv (S1 S2 : Fin 100 → Fin 400) :
    1 / 2 ≤ FoundationsML.ModelSelection.GeneralizationError D (fun _ : Fin 400 => (1 : ℝ))
      (erm S1 (kcv S2)) := by
  have hk : kcv S2 ≠ 1 := by unfold kcv; omega
  unfold erm; rw [if_neg hk, Tk_kcv]
  unfold FoundationsML.ModelSelection.GeneralizationError
  have hset : {x | memo S1 (sel S2) x ≠ (fun _ : Fin 400 => (1 : ℝ)) x} =
      (Set.range S1 ∪ Set.range S2)ᶜ := by
    ext x
    have hsel : x ∈ sel S2 ↔ x ∈ Set.range S2 := by simp [sel]
    simp only [memo, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_union, hsel]
    by_cases hx : x ∈ Set.range S1 ∨ x ∈ Set.range S2
    · rw [if_pos hx]; simp only [ne_eq, not_true_eq_false, false_iff, not_and, not_not]; tauto
    · rw [if_neg hx]; simp only [hx, not_false_eq_true, iff_true]; norm_num
  rw [hset]
  have hu1 : D.real (Set.range S1) ≤ 1 / 4 := by
    rw [← Set.iUnion_singleton_eq_range]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp only [Measure.real, D_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hu2 : D.real (Set.range S2) ≤ 1 / 4 := by
    rw [← Set.iUnion_singleton_eq_range]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp only [Measure.real, D_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hu := (measureReal_union_le (μ := D) (Set.range S1) (Set.range S2))
  have hc := measureReal_compl (μ := D) (s := Set.range S1 ∪ Set.range S2)
    (Set.toFinite _).measurableSet
  simp only [Measure.real] at hc hu hu1 hu2 ⊢
  rw [hc]
  simp
  linarith

end CvLinkCex

open FoundationsML.ModelSelection in
theorem solution : ¬ (∀  {X : Type} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m m1 m2 : ℕ) (hm : 0 < m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hCV : (Fin m1 → X) → (Fin m2 → X) → (X → ℝ))
    (hSRM1 : (Fin m1 → X) → (X → ℝ))
    (hERMk : (Fin m1 → X) → ℕ → (X → ℝ))
    (hERMk_mem : ∀ S1 k, 1 ≤ k → hERMk S1 k ∈ Hk k)
    (hERMk_min : ∀ S1 k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hERMk S1 k) ≤ EmpiricalError S1 c h)
    (kCV : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkCV : ∀ S1 S2, 1 ≤ kCV S1 S2 ∧ hCV S1 S2 = hERMk S1 (kCV S1 S2))
    (hCV_min : ∀ S1 S2, ∀ k, 1 ≤ k →
      EmpiricalError S2 c (hCV S1 S2) ≤ EmpiricalError S2 c (hERMk S1 k))
    (hSRM1_mem : ∀ S1, ∃ k, 1 ≤ k ∧ hSRM1 S1 ∈ Hk k)
    (hSRM1_eq : ∀ S1, hSRM1 S1 = hERMk S1 (LeastIndex Hk (hSRM1 S1)))
    (hSRM1_min : ∀ S1, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hSRM1 S1) +
          RademacherComplexity D (Hk (LeastIndex Hk (hSRM1 S1))) m1 +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM1 S1)) / m1) ≤
        EmpiricalError S1 c h + RademacherComplexity D (Hk k) m1 + Real.sqrt (Real.log k / m1))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1),
   
    (1 - δ) ≤ (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
      {p : (Fin m1 → X) × (Fin m2 → X) |
        GeneralizationError D c (hCV p.1 p.2) - GeneralizationError D c (hSRM1 p.1) ≤
          2 * Real.sqrt (Real.log
              (max (LeastIndex Hk (hCV p.1 p.2)) (LeastIndex Hk (hSRM1 p.1))) / (α * m)) +
          2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m))}).toReal ) := by
  intro Hyp
  have h0 := Hyp (X := Fin 400) CvLinkCex.D (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
    measurable_const (fun _ => CvLinkCex.H) (fun _ _ h hh => hh)
    (fun _ _ _ _ => Measurable.of_discrete)
    200 100 100 (by norm_num) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => subset_rfl)
    (fun S1 S2 => CvLinkCex.erm S1 (CvLinkCex.kcv S2)) (fun _ => fun _ => (1 : ℝ))
    CvLinkCex.erm
    (fun S1 k _ => CvLinkCex.erm_mem S1 k)
    (fun S1 k _ h _ => by rw [CvLinkCex.emp_erm]; exact CvLinkCex.emp_nonneg S1 h)
    (fun _ S2 => CvLinkCex.kcv S2)
    (fun _ S2 => ⟨by unfold CvLinkCex.kcv; omega, rfl⟩)
    (fun S1 S2 k _ => by rw [CvLinkCex.emp_cv]; exact CvLinkCex.emp_nonneg S2 _)
    (fun _ => ⟨1, le_rfl, CvLinkCex.one_mem⟩)
    (fun S1 => by rw [CvLinkCex.least_one]; simp [CvLinkCex.erm])
    (fun S1 k _ h _ => by
      rw [CvLinkCex.emp_self,
        CvLinkCex.sqrt_log_zero _ (CvLinkCex.least_le _ CvLinkCex.one_mem) _ (by norm_num)]
      have := CvLinkCex.emp_nonneg S1 h
      have := Real.sqrt_nonneg (Real.log (k : ℝ) / ((100 : ℕ) : ℝ))
      linarith)
    (1 / 2) (by norm_num) (by norm_num)
  have hzero : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (P : α → Prop),
      (∀ a, ¬ P a) → (μ {a | P a}).toReal = 0 := by
    intro α _ μ P hP
    simp [hP]
  rw [hzero _ _ ?_] at h0
  · norm_num at h0
  · intro p hp
    have hb := CvLinkCex.gen_cv p.1 p.2
    rw [CvLinkCex.gen_one,
      CvLinkCex.sqrt_log_zero' _ (le_max_of_le_left (Nat.cast_nonneg _))
        (max_le (by exact_mod_cast CvLinkCex.least_le _ (CvLinkCex.erm_mem _ _))
          (by exact_mod_cast CvLinkCex.least_le _ CvLinkCex.one_mem)) _ (by norm_num)] at hp
    have hl : Real.log (4 / (1 / 2) : ℝ) ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / (1 / 2) by norm_num)
      norm_num at this ⊢; linarith
    have hs : Real.sqrt (Real.log (4 / (1 / 2) : ℝ) / (2 * (1 / 2) * ((200 : ℕ) : ℝ))) ≤ 1 / 5 := by
      rw [show (1 / 5 : ℝ) = Real.sqrt (1 / 25) by
        rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      push_cast
      rw [div_le_iff₀ (by norm_num)]
      linarith
    linarith
