-- Prove2me | solution 1 for NeutronDiffQ.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:44.690373+00:00
-- url     : https://prove2.me/submissions/3b657673-61fc-43f4-a4bd-df998f4373ee

import Mathlib
import Definitions.hex_a6.hex_f3.Def_NeutronDiffQ_ChangeBasis

open MeasureTheory
open scoped Matrix Kronecker

open NeutronDiffQ

namespace L25Aux

theorem poly_int (a b c0 c1 c2 : ℝ) : ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _


/-! ### Cells -/

lemma coord_measurable (i : Fin 3) : Measurable (fun x : E3 => x i) :=
  (by fun_prop : Continuous (fun x : E3 => x i)).measurable

lemma measurableSet_box (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ I i} := by
  have : {x : E3 | ∀ i, x i ∈ I i} = ⋂ i, (fun x : E3 => x i) ⁻¹' (I i) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i => coord_measurable i (hI i)

lemma measurableSet_Omega : MeasurableSet Omega := by
  have : Omega = {x : E3 | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [Omega, openUnitCube]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma measurableSet_openCell (n : ℕ) (p : Fin 3 → Fin n) : MeasurableSet (openCell n p) := by
  have : openCell n p = {x : E3 | ∀ i, x i ∈ Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n)} := by
    ext x; simp [openCell]
  rw [this]; exact measurableSet_box _ fun _ => measurableSet_Ioo

lemma openCell_sub_Omega (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) : openCell n p ⊆ Omega := by
  intro x hx i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := hx i
  have hp : ((p i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (p i).isLt
  constructor
  · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hnpos.le) h1
  · calc x i < (((p i : ℕ) : ℝ) + 1) / n := h2
      _ ≤ 1 := by rw [div_le_one hnpos]; exact hp

lemma openCell_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (openCell n)) := by
  intro p q hpq
  show Disjoint (openCell n p) (openCell n q)
  rw [Set.disjoint_left]
  intro x hxp hxq
  apply hpq
  funext i
  obtain ⟨a1, a2⟩ := hxp i
  obtain ⟨b1, b2⟩ := hxq i
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (p i).isLt (by omega)
    · exact_mod_cast h
  rw [div_lt_iff₀ hnpos] at a1 b1
  rw [lt_div_iff₀ hnpos] at a2 b2
  have h1 : ((p i : ℕ) : ℝ) < (q i : ℕ) + 1 := by linarith
  have h2 : ((q i : ℕ) : ℝ) < (p i : ℕ) + 1 := by linarith
  have h1' : (p i : ℕ) < (q i : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (q i : ℕ) < (p i : ℕ) + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

lemma hyperplane_null (i : Fin 3) (c : ℝ) : volume {x : E3 | x i = c} = 0 := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : {x : E3 | x i = c} = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      {y : Fin 3 → ℝ | y i = c} := by
    ext x; simp
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)), volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

lemma Omega_ae_cells (n : ℕ) (hn : 1 ≤ n) :
    Omega =ᵐ[volume] ⋃ p : Fin 3 → Fin n, openCell n p := by
  rw [ae_eq_set]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply measure_mono_null (t := ⋃ i : Fin 3, ⋃ j : Fin (n + 1), {x : E3 | x i = (j : ℝ) / n})
    · rintro x ⟨hxΩ, hxc⟩
      by_contra hcon
      apply hxc
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hcon
      have h0 : ∀ i, 0 ≤ (n : ℝ) * x i := fun i => mul_nonneg hnpos.le (hxΩ i).1.le
      have hlt : ∀ i, ⌊(n : ℝ) * x i⌋₊ < n := fun i => by
        rw [Nat.floor_lt (h0 i)]
        have := (hxΩ i).2
        nlinarith
      refine Set.mem_iUnion.mpr ⟨fun i => ⟨⌊(n : ℝ) * x i⌋₊, hlt i⟩, fun i => ⟨?_, ?_⟩⟩
      · have hle := Nat.floor_le (h0 i)
        have hne : ((⌊(n : ℝ) * x i⌋₊ : ℕ) : ℝ) ≠ (n : ℝ) * x i := by
          intro h
          apply hcon i ⟨⌊(n : ℝ) * x i⌋₊, by have := hlt i; omega⟩
          simp only
          rw [h]; field_simp
        have hlt' : ((⌊(n : ℝ) * x i⌋₊ : ℕ) : ℝ) < (n : ℝ) * x i := lt_of_le_of_ne hle hne
        simp only
        rw [div_lt_iff₀ hnpos]; linarith
      · have := Nat.lt_floor_add_one ((n : ℝ) * x i)
        simp only
        rw [lt_div_iff₀ hnpos]; linarith
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j => hyperplane_null i _
  · rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun p => openCell_sub_Omega n hn p)]
    simp

lemma integral_cells (n : ℕ) (hn : 1 ≤ n) (F : E3 → ℝ) (hF : IntegrableOn F Omega) :
    ∫ x in Omega, F x = ∑ p : Fin 3 → Fin n, ∫ x in openCell n p, F x := by
  rw [setIntegral_congr_set (Omega_ae_cells n hn)]
  exact integral_iUnion_fintype (measurableSet_openCell n) (openCell_disjoint n)
    fun p => hF.mono_set (openCell_sub_Omega n hn p)


/-! ### Integrals over one cell -/

lemma cell_entry (n : ℕ) (p : Fin 3 → Fin n) (m m' : Node 3 n) :
    ∫ x in openCell n p, nodal 3 n m x * nodal 3 n m' x =
      ∏ i, ∫ t in Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n),
        hat n ((m i : ℕ) + 1) t * hat n ((m' i : ℕ) + 1) t := by
  unfold nodal
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openCell n p = WithLp.ofLp ⁻¹'
      (Set.pi Set.univ fun i => Set.Ioo ((p i : ℝ) / n) (((p i : ℝ) + 1) / n)) := by
    ext x; simp [openCell]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => (∏ i, hat n ((m i : ℕ) + 1) (y i)) * ∏ i, hat n ((m' i : ℕ) + 1) (y i))
    _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun i y => hat n ((m i : ℕ) + 1) y * hat n ((m' i : ℕ) + 1) y)]

/-- The hat function `φ_{a+1}` on the cell `[p/n, (p+1)/n]`. -/
noncomputable def loc (n p a : ℕ) (t : ℝ) : ℝ :=
  if a = p then (n : ℝ) * t - p else if a + 1 = p then (p : ℝ) + 1 - (n : ℝ) * t else 0

lemma hat_on_cell (n p a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc ((p : ℝ) / n) (((p : ℝ) + 1) / n)) : hat n (a + 1) t = loc n p a t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hnpos] at h1
  rw [le_div_iff₀ hnpos] at h2
  have h1' : (p : ℝ) ≤ n * t := by linarith
  have h2' : (n : ℝ) * t ≤ p + 1 := by linarith
  unfold hat loc
  push_cast
  split_ifs with ha hb
  · subst ha
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · have : (a : ℝ) + 1 = p := by exact_mod_cast hb
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
  · apply max_eq_left
    rcases Nat.lt_or_ge a p with h | h
    · have : a + 1 < p := by omega
      have : (a : ℝ) + 1 + 1 ≤ p := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : p < a := by omega
      have : (p : ℝ) + 1 ≤ a := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith

lemma loc_int (n p a b : ℕ) (hn : 1 ≤ n) :
    ∫ t in Set.Ioo ((p : ℝ) / n) (((p : ℝ) + 1) / n), hat n (a + 1) t * hat n (b + 1) t =
      ∫ t in ((p : ℝ) / n)..(((p : ℝ) + 1) / n), loc n p a t * loc n p b t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (p : ℝ) / n ≤ ((p : ℝ) + 1) / n := by
    apply div_le_div_of_nonneg_right (by linarith) hnpos.le
  rw [intervalIntegral.integral_of_le hle, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hat_on_cell n p a hn t ⟨ht.1.le, ht.2⟩, hat_on_cell n p b hn t ⟨ht.1.le, ht.2⟩]


lemma hat_cell (n : ℕ) (hn : 1 ≤ n) (p : Fin n) (a b : Fin (n - 1)) :
    ∫ t in Set.Ioo ((p : ℝ) / n) (((p : ℝ) + 1) / n),
        hat n ((a : ℕ) + 1) t * hat n ((b : ℕ) + 1) t =
      ∑ s : Fin 2, R1D n (p, s) a * R1D n (p, s) b := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [loc_int n p a b hn]
  have hs : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ)) = 1 / n :=
    Real.mul_self_sqrt (by positivity)
  have h3 : Real.sqrt (3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e1 : Real.sqrt (1 / (n : ℝ)) / 2 * (Real.sqrt (1 / (n : ℝ)) / 2) = 1 / n / 4 := by
    rw [div_mul_div_comm, hs]; ring
  have e2 : Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3) *
      (Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3)) = 1 / n / 12 := by
    rw [div_mul_div_comm, hs, mul_mul_mul_comm, h3]; ring
  have hP : ∀ c0 c1 c2 : ℝ, ∫ t in ((p : ℝ) / n)..(((p : ℝ) + 1) / n), (c0 + c1 * t + c2 * t ^ 2) =
      c0 * (1 / n) + c1 * ((2 * p + 1) / n ^ 2) / 2 + c2 * ((3 * p ^ 2 + 3 * p + 1) / n ^ 3) / 3 := by
    intro c0 c1 c2; rw [poly_int]; field_simp; ring
  simp only [Fin.sum_univ_two, R1D]
  have hne : ∀ k : ℕ, k ≠ k + 1 := fun k => by omega
  by_cases ha : (a : ℕ) = p
  · by_cases hb : (b : ℕ) = p
    · have e : ∀ t, loc n p a t * loc n p b t =
          (p : ℝ) ^ 2 + (-2 * p * n) * t + (n : ℝ) ^ 2 * t ^ 2 := by
        intro t; simp only [loc, ha, hb, if_true]; ring
      simp only [e, hP]
      simp only [ha, hb, if_true, Fin.isValue, one_ne_zero, if_false]
      rw [e1, e2]; field_simp; ring
    · by_cases hb' : (b : ℕ) + 1 = p
      · have e : ∀ t, loc n p a t * loc n p b t =
            (-(p : ℝ) - p ^ 2) + (n + 2 * p * n) * t + (-(n : ℝ) ^ 2) * t ^ 2 := by
          intro t; simp only [loc, ha, hb, hb', if_true, if_false]; push_cast; ring
        simp only [e, hP]
        have hpb : (p : ℕ) ≠ (b : ℕ) := fun h => hb h.symm
        simp only [eq_true ha.symm, eq_false hpb, eq_true hb'.symm, if_true, if_false,
          Fin.isValue, one_ne_zero]
        rw [mul_neg, e1, e2]; field_simp; ring
      · have e : ∀ t, loc n p a t * loc n p b t = 0 + 0 * t + 0 * t ^ 2 := by
          intro t; simp only [loc, hb, hb', if_false]; ring
        simp only [e, hP]
        have hpb : (p : ℕ) ≠ (b : ℕ) := fun h => hb h.symm
        have hpb' : (p : ℕ) ≠ (b : ℕ) + 1 := fun h => hb' h.symm
        simp only [hpb, hpb', if_false, mul_zero]
        ring
  · by_cases ha' : (a : ℕ) + 1 = p
    · by_cases hb : (b : ℕ) = p
      · have e : ∀ t, loc n p a t * loc n p b t =
            (-(p : ℝ) - p ^ 2) + (n + 2 * p * n) * t + (-(n : ℝ) ^ 2) * t ^ 2 := by
          intro t; simp only [loc, ha, ha', hb, if_true, if_false]; push_cast; ring
        simp only [e, hP]
        have hpa : (p : ℕ) ≠ (a : ℕ) := fun h => ha h.symm
        simp only [eq_true hb.symm, eq_false hpa, eq_true ha'.symm, if_true, if_false,
          Fin.isValue, one_ne_zero]
        rw [e1, neg_mul (Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3)), e2]; field_simp; ring
      · by_cases hb' : (b : ℕ) + 1 = p
        · have e : ∀ t, loc n p a t * loc n p b t =
              ((p : ℝ) + 1) ^ 2 + (-2 * (p + 1) * n) * t + (n : ℝ) ^ 2 * t ^ 2 := by
            intro t; simp only [loc, ha, ha', hb, hb', if_true, if_false]; ring
          simp only [e, hP]
          have hpa : (p : ℕ) ≠ (a : ℕ) := fun h => ha h.symm
          have hpb : (p : ℕ) ≠ (b : ℕ) := fun h => hb h.symm
          simp only [eq_false hpa, eq_false hpb, eq_true ha'.symm, eq_true hb'.symm, if_true,
            if_false, Fin.isValue, one_ne_zero]
          rw [neg_mul_neg, e1, e2]; field_simp; ring
        · have e : ∀ t, loc n p a t * loc n p b t = 0 + 0 * t + 0 * t ^ 2 := by
            intro t; simp only [loc, hb, hb', if_false]; ring
          simp only [e, hP]
          have hpb : (p : ℕ) ≠ (b : ℕ) := fun h => hb h.symm
          have hpb' : (p : ℕ) ≠ (b : ℕ) + 1 := fun h => hb' h.symm
          simp only [hpb, hpb', if_false, mul_zero]
          ring
    · have e : ∀ t, loc n p a t * loc n p b t = 0 + 0 * t + 0 * t ^ 2 := by
        intro t; simp only [loc, ha, ha', if_false]; ring
      simp only [e, hP]
      have hpa : (p : ℕ) ≠ (a : ℕ) := fun h => ha h.symm
      have hpa' : (p : ℕ) ≠ (a : ℕ) + 1 := fun h => ha' h.symm
      simp only [hpa, hpa', if_false, zero_mul]
      ring


/-! ### The right-hand side -/

lemma rhs_entry (f : E3 → ℝ) (n : ℕ) (m m' : Node 3 n) :
    ((Th n)ᵀ * (cellDiag f n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n) m m' =
      ∑ p : Fin 3 → Fin n, cellValue f n p *
        ∏ i, ∑ s : Fin 2, R1D n (p i, s) (m i) * R1D n (p i, s) (m' i) := by
  classical
  have h1 : ∀ q : (Fin 3 → Fin n) × (Fin 3 → Fin 2),
      ((Th n)ᵀ * (cellDiag f n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ))) m q =
        Th n q m * cellValue f n q.1 := by
    intro q
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · simp [Matrix.kroneckerMap_apply, cellDiag]
    · intro q' _ hq'
      rw [Matrix.kroneckerMap_apply]
      by_cases h1 : q'.1 = q.1
      · have h2 : q'.2 ≠ q.2 := fun h2 => hq' (Prod.ext h1 h2)
        simp [Matrix.one_apply, h2]
      · simp [cellDiag, Matrix.diagonal_apply, h1]
    · simp
  rw [Matrix.mul_apply]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Th, Finset.prod_mul_distrib]
  ring

/-! ### Coefficient data -/

lemma Omega_sub : Omega ⊆ closedCube := by
  intro x hx i
  exact ⟨(hx i).1.le, (hx i).2.le⟩

lemma volume_Omega : volume Omega ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : Omega = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Omega, openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma region_meas (data : NeutronData) (r : Fin data.z) : MeasurableSet (data.region r) := by
  obtain ⟨I, hI, hreg⟩ := data.region_cuboid r
  rw [hreg]
  exact measurableSet_box I fun i => (hI i).1.measurableSet

lemma aesm_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    AEStronglyMeasurable f (volume.restrict Omega) := by
  classical
  let cval : Fin data.z → ℝ := fun r => if h : (data.region r).Nonempty then f h.some else 0
  let g : E3 → ℝ := fun x => ∑ r, (data.region r).indicator (fun _ => cval r) x
  have hg : Measurable g := Finset.measurable_sum _ fun r _ =>
    (measurable_const.indicator (region_meas data r))
  have heq : ∀ x ∈ Omega, g x = f x := by
    intro x hx
    have hxc : x ∈ closedCube := Omega_sub hx
    rw [← data.region_cover] at hxc
    obtain ⟨r0, hr0⟩ := Set.mem_iUnion.mp hxc
    simp only [g]
    rw [Finset.sum_eq_single r0]
    · rw [Set.indicator_of_mem hr0]
      simp only [cval]
      rw [dif_pos ⟨x, hr0⟩]
      exact hf r0 _ (Set.Nonempty.some_mem _) x hr0
    · intro r _ hr
      apply Set.indicator_of_notMem
      intro hxr
      exact Set.disjoint_left.mp (data.region_disjoint hr) hxr hr0
    · simp
  exact (hg.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Omega heq)

lemma bounded_of_const (data : NeutronData) (f : E3 → ℝ)
    (hf : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y) :
    ∃ K, ∀ x ∈ closedCube, |f x| ≤ K := by
  have hfin : (f '' closedCube).Finite := by
    have : f '' closedCube ⊆ ⋃ r, f '' data.region r := by
      rw [← data.region_cover, Set.image_iUnion]
    refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
    apply Set.Subsingleton.finite
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hf r x hx y hy
  obtain ⟨U, hU⟩ := hfin.bddAbove
  obtain ⟨L, hL⟩ := hfin.bddBelow
  refine ⟨max U (-L), fun x hx => ?_⟩
  have h1 := hU ⟨x, hx, rfl⟩
  have h2 := hL ⟨x, hx, rfl⟩
  rw [abs_le]
  constructor
  · have := le_max_right U (-L); linarith
  · have := le_max_left U (-L); linarith

lemma hat_nonneg (n m : ℕ) (r : ℝ) : 0 ≤ hat n m r := le_max_left _ _

lemma hat_le_one (n m : ℕ) (r : ℝ) : hat n m r ≤ 1 := by
  unfold hat
  apply max_le (by norm_num)
  linarith [abs_nonneg ((n : ℝ) * r - m)]

lemma nodal_nonneg (n : ℕ) (m : Node 3 n) (x : E3) : 0 ≤ nodal 3 n m x :=
  Finset.prod_nonneg fun i _ => hat_nonneg _ _ _

lemma nodal_le_one (n : ℕ) (m : Node 3 n) (x : E3) : nodal 3 n m x ≤ 1 :=
  Finset.prod_le_one (fun i _ => hat_nonneg _ _ _) (fun i _ => hat_le_one _ _ _)

lemma nodal_cont (n : ℕ) (m : Node 3 n) : Continuous (nodal 3 n m) := by
  unfold nodal hat; fun_prop

lemma int_wt (n : ℕ) (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega))
    (K : ℝ) (hK : ∀ x ∈ Omega, |wt x| ≤ K) (u m : Node 3 n) :
    IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * nodal 3 n u x * nodal 3 n m x)
      (volume.restrict Omega) :=
    (hwt.mul (nodal_cont n u).aestronglyMeasurable).mul (nodal_cont n m).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * nodal 3 n u x * nodal 3 n m x) Set.univ
      (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (nodal_nonneg n u x),
        abs_of_nonneg (nodal_nonneg n m x)]
      have h1 := hK x hx
      have hu1 := nodal_le_one n u x
      have hm0 := nodal_nonneg n m x
      have hm1 := nodal_le_one n m x
      calc |wt x| * nodal 3 n u x * nodal 3 n m x ≤ |wt x| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)) hm1 hm0 (by positivity)
        _ = |wt x| := by ring
        _ ≤ K := h1
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma center_mem (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) :
    (WithLp.toLp 2 fun i => ((p i : ℝ) + 1 / 2) / n : E3) ∈ openCell n p := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  intro i
  simp only [PiLp.toLp_apply]
  constructor
  · apply div_lt_div_of_pos_right (by linarith) hnpos
  · apply div_lt_div_of_pos_right (by linarith) hnpos

/-- The main identity, for a coefficient constant on regions and on open cells. -/
lemma entry_eq (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (f : E3 → ℝ)
    (hf_reg : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y)
    (hf_cell : ∀ p, ∀ x ∈ openCell n p, f x = cellValue f n p) (m m' : Node 3 n) :
    ∫ x in Omega, f x * nodal 3 n m x * nodal 3 n m' x =
      ((Th n)ᵀ * (cellDiag f n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n) m m' := by
  rw [rhs_entry]
  obtain ⟨K, hK⟩ := bounded_of_const data f hf_reg
  rw [integral_cells n hn _ (int_wt n f (aesm_of_const data f hf_reg) K
    (fun x hx => hK x (Omega_sub hx)) m m')]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [setIntegral_congr_fun (measurableSet_openCell n p)
    (g := fun x => cellValue f n p * (nodal 3 n m x * nodal 3 n m' x))
    (fun x hx => by simp only; rw [hf_cell p x hx, mul_assoc])]
  rw [integral_const_mul, cell_entry]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact hat_cell n hn (p i) (m i) (m' i)

end L25Aux

open L25Aux in
/-- **Lemma 25** (arXiv:2604.05098v2, p. 47). On an admissible mesh `h = 1/n`, the matrices `A`
and `C` of Problem 4 satisfy
`A = T_hᵀ (S_a ⊗ I_8) T_h` (D31), `C = T_hᵀ (S_f ⊗ I_8) T_h` (D32), and equivalently
`A/h³ = T̃_hᵀ (S_a ⊗ I_8) T̃_h` (D33), `C/h³ = T̃_hᵀ (S_f ⊗ I_8) T̃_h` (D34). -/
theorem solution (data : NeutronData) (n : ℕ) (hn : IsAdmissible data n) :
    absorbMat data n =
      (Th n)ᵀ * (cellDiag data.Sa n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n ∧
    fissionMat data n =
      (Th n)ᵀ * (cellDiag data.nuSf n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n ∧
    ((1 / (n : ℝ)) ^ 3)⁻¹ • absorbMat data n =
      (Ttilde n)ᵀ * (cellDiag data.Sa n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) *
        Ttilde n ∧
    ((1 / (n : ℝ)) ^ 3)⁻¹ • fissionMat data n =
      (Ttilde n)ᵀ * (cellDiag data.nuSf n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) *
        Ttilde n := by
  obtain ⟨hn1, hcell⟩ := hn
  have hSa_cell : ∀ p, ∀ x ∈ openCell n p, data.Sa x = cellValue data.Sa n p :=
    fun p x hx => (hcell p x hx _ (center_mem n hn1 p)).2.1
  have hnu_cell : ∀ p, ∀ x ∈ openCell n p, data.nuSf x = cellValue data.nuSf n p :=
    fun p x hx => (hcell p x hx _ (center_mem n hn1 p)).2.2
  have hA : absorbMat data n =
      (Th n)ᵀ * (cellDiag data.Sa n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n := by
    ext m m'
    exact entry_eq data n hn1 data.Sa data.Sa_const hSa_cell m m'
  have hC : fissionMat data n =
      (Th n)ᵀ * (cellDiag data.nuSf n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n := by
    ext m m'
    exact entry_eq data n hn1 data.nuSf data.nuSf_const hnu_cell m m'
  have hnpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have hc : (1 / (n : ℝ)) ^ (-(3 / 2 : ℝ)) * (1 / (n : ℝ)) ^ (-(3 / 2 : ℝ)) =
      ((1 / (n : ℝ)) ^ 3)⁻¹ := by
    rw [← Real.rpow_add hnpos, show -(3 / 2 : ℝ) + -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hnpos.le, Real.rpow_natCast]
  have hscale : ∀ K : Matrix ((Fin 3 → Fin n) × (Fin 3 → Fin 2))
      ((Fin 3 → Fin n) × (Fin 3 → Fin 2)) ℝ,
      (Ttilde n)ᵀ * K * Ttilde n = ((1 / (n : ℝ)) ^ 3)⁻¹ • ((Th n)ᵀ * K * Th n) := by
    intro K
    simp only [Ttilde, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hc]
  refine ⟨hA, hC, ?_, ?_⟩
  · rw [hscale, hA]
  · rw [hscale, hC]
