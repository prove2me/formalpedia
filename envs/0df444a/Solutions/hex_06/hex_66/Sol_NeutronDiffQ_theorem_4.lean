-- Prove2me | solution 1 for NeutronDiffQ.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:40:56.099539+00:00
-- url     : https://prove2.me/submissions/cac99583-515a-4f8b-8073-ec440b5b057b

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM
import Definitions.hex_a6.hex_f3.Def_NeutronDiffQ_ChangeBasis

open MeasureTheory
open scoped Matrix Kronecker

open NeutronDiffQ

namespace T4Aux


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

theorem tent_cont : Continuous fun s : ℝ => max 0 (1 - |s|) := by fun_prop

/-- `∫ T(s) T(s + c)` for the unit tent `T`, integer shifts `c ∈ {-1, 0, 1}`. -/
theorem tent_int (c : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ∫ s, max 0 (1 - |s|) * max 0 (1 - |s + c|) = if c = 0 then 2 / 3 else 1 / 6 := by
  have hcont : Continuous fun s : ℝ => max 0 (1 - |s|) * max 0 (1 - |s + c|) :=
    tent_cont.mul (tent_cont.comp (by fun_prop))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1) 1) (fun s hs => by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    have : 1 ≤ |s| := by
      rcases hs with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le)
    rw [max_eq_left (by linarith), zero_mul]),
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  rcases hc with rfl | rfl | rfl
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 1 + 2 * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonpos h2]
      rw [max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 1 + (-2) * x + 1 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [add_zero, abs_of_nonneg h1]
      rw [max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + (-1) * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos h2, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      rw [max_eq_left (show 1 - (x + 1) ≤ 0 by linarith)]; ring), poly_int, poly_int]
    norm_num
  · rw [intervalIntegral.integral_congr (a := -1) (b := 0)
        (g := fun x => 0 + 0 * x + 0 * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_left (show 1 - -(x + -1) ≤ 0 by linarith)]; ring),
      intervalIntegral.integral_congr (a := 0) (b := 1)
        (g := fun x => 0 + 1 * x + (-1) * x ^ 2) (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; obtain ⟨h1, h2⟩ := hx
      simp only [abs_of_nonneg h1, abs_of_nonpos (by linarith : x + -1 ≤ 0)]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring), poly_int, poly_int]
    norm_num

/-- The 1D mass matrix entry `∫₀¹ φ_a φ_b`. -/
noncomputable def e1 (n a b : ℕ) : ℝ :=
  if a = b then 2 / 3 / n else if a + 1 = b ∨ b + 1 = a then 1 / 6 / n else 0

theorem hat_int (n a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ x in Set.Ioo (0 : ℝ) 1, hat n (a + 1) x * hat n (b + 1) x = e1 n a b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    have han : (a : ℝ) + 2 ≤ n := by exact_mod_cast ha
    have : 1 ≤ |(n : ℝ) * x - ((a + 1 : ℕ) : ℝ)| := by
      push_cast
      rcases hx with h | h
      · exact le_abs.2 (Or.inr (by nlinarith))
      · exact le_abs.2 (Or.inl (by nlinarith))
    simp only [hat]; rw [max_eq_left (by linarith), zero_mul])]
  simp only [hat]
  rw [Measure.integral_comp_mul_left (fun t => max 0 (1 - |t - ((a + 1 : ℕ) : ℝ)|) *
    max 0 (1 - |t - ((b + 1 : ℕ) : ℝ)|)) (n : ℝ)]
  rw [← integral_add_right_eq_self _ ((a + 1 : ℕ) : ℝ)]
  simp only [add_sub_cancel_right, abs_inv, abs_of_pos hn, smul_eq_mul]
  have hs : ∀ x : ℝ, x + ((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = x + ((a : ℝ) - b) := fun x => by
    push_cast; ring
  simp only [hs]
  unfold e1
  rcases lt_trichotomy a b with h | rfl | h
  · rcases Nat.lt_or_ge (a + 1) b with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : (a : ℝ) - b ≤ -2 := by
        have : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inr (by linarith [(abs_lt.1 hs).2]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : b = a + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inl rfl), tent_int _ (by right; right; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp
  · rw [if_pos rfl, sub_self, tent_int _ (Or.inl rfl), if_pos rfl]; field_simp
  · rcases Nat.lt_or_ge (b + 1) a with h' | h'
    · rw [if_neg (by omega), if_neg (by omega)]
      have hab : 2 ≤ (a : ℝ) - b := by
        have : (b : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : b + 2 ≤ a)
        linarith
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_), mul_zero]
      by_cases hs : |s| < 1
      · have : 1 ≤ |s + (a - b)| := le_abs.2 (Or.inl (by linarith [(abs_lt.1 hs).1]))
        simp [max_eq_left (by linarith : 1 - |s + (a - b)| ≤ 0)]
      · simp [max_eq_left (by linarith : 1 - |s| ≤ 0)]
    · obtain rfl : a = b + 1 := by omega
      rw [if_neg (by omega), if_pos (Or.inr rfl), tent_int _ (by right; left; push_cast; ring),
        if_neg (by push_cast; norm_num)]
      field_simp

theorem mass_entry (d n : ℕ) (m m' : Node d n) : massMat d n m m' = ∏ i, e1 n (m i) (m' i) := by
  unfold massMat nodal
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hs : openUnitCube d = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ => (∏ i, hat n ((m i : ℕ) + 1) (y i)) * ∏ i, hat n ((m' i : ℕ) + 1) (y i))
    _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i y => hat n ((m i : ℕ) + 1) y * hat n ((m' i : ℕ) + 1) y)]
  exact Finset.prod_congr rfl fun i _ => hat_int n _ _ (by have := (m i).2; omega)
    (by have := (m' i).2; omega)

/-- Gram factor of `e1`: `M¹ = (h/3) I + (h/6) R Rᵀ` with `R` the node-to-cell incidence. -/
theorem e1_gram (n a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    e1 n a b = ∑ k : Fin (n - 1) ⊕ Fin n,
      Sum.elim (fun _ => (1 / 3 / n : ℝ)) (fun _ => (1 / 6 / n : ℝ)) k *
      Sum.elim (fun j : Fin (n - 1) => if (j : ℕ) = a then 1 else 0)
        (fun j : Fin n => if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then 1 else 0) k *
      Sum.elim (fun j : Fin (n - 1) => if (j : ℕ) = b then 1 else 0)
        (fun j : Fin n => if (j : ℕ) = b ∨ (j : ℕ) = b + 1 then (1 : ℝ) else 0) k := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have s1 : ∀ (K c : ℕ) (x : ℝ), c < K →
      ∑ j : Fin K, (if (j : ℕ) = c then x else 0) = x := fun K c x hc => by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = c then x else 0)]; simp [hc]
  have t1 : ∀ j : Fin (n - 1), 1 / 3 / (n : ℝ) * (if (j : ℕ) = a then 1 else 0) *
      (if (j : ℕ) = b then 1 else 0) = if (j : ℕ) = a then (if a = b then (1 / 3 / n : ℝ) else 0)
        else 0 := fun j => by split_ifs <;> first | omega | simp
  have t2 : ∀ j : Fin n, 1 / 6 / (n : ℝ) * (if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then 1 else 0) *
      (if (j : ℕ) = b ∨ (j : ℕ) = b + 1 then 1 else 0) =
        (if (j : ℕ) = a then (if a = b ∨ a = b + 1 then (1 / 6 / n : ℝ) else 0) else 0) +
        (if (j : ℕ) = a + 1 then (if a + 1 = b ∨ a = b then (1 / 6 / n : ℝ) else 0) else 0) :=
    fun j => by split_ifs <;> first | omega | simp
  simp only [t1, t2, Finset.sum_add_distrib, s1 _ _ _ (by omega : a < n - 1),
    s1 _ _ _ (by omega : a < n), s1 _ _ _ (by omega : a + 1 < n)]
  unfold e1
  split_ifs <;> first | omega | ring

theorem e1_nonneg (n a b : ℕ) : 0 ≤ e1 n a b := by unfold e1; split_ifs <;> positivity

theorem e1_symm (n a b : ℕ) : e1 n a b = e1 n b a := by
  unfold e1; split_ifs <;> first | omega | rfl

theorem e1_row (n a : ℕ) : ∑ b : Fin (n - 1), e1 n a b ≤ 1 / n := by
  have hn : (0 : ℝ) ≤ n := by positivity
  have s1 : ∀ (K c : ℕ) (x : ℝ), 0 ≤ x → ∑ j : Fin K, (if (j : ℕ) = c then x else 0) ≤ x :=
    fun K c x hx => by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j = c then x else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> linarith
  have : ∀ b : Fin (n - 1), e1 n a b ≤ (if (b : ℕ) = a then (2 / 3 / n : ℝ) else 0) +
      (if (b : ℕ) = a + 1 then (1 / 6 / n : ℝ) else 0) +
        (if (b : ℕ) + 1 = a then (1 / 6 / n : ℝ) else 0) :=
    fun b => by unfold e1; split_ifs <;> first | omega | simp
  refine (Finset.sum_le_sum fun b _ => this b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h3 : ∑ b : Fin (n - 1), (if (b : ℕ) + 1 = a then 1 / 6 / (n : ℝ) else 0) ≤ 1 / 6 / n := by
    rcases a with _ | a
    · simp; positivity
    · simp only [Nat.add_right_cancel_iff]; exact s1 _ _ _ (by positivity)
  have := s1 (n - 1) a (2 / 3 / n) (by positivity)
  have := s1 (n - 1) (a + 1) (1 / 6 / n) (by positivity)
  have e : 1 / (n : ℝ) = 2 / 3 / n + 1 / 6 / n + 1 / 6 / n := by ring
  linarith

theorem mass_lower (d n : ℕ) (hn : 2 ≤ n) (v : Node d n → ℝ) :
    (1 / 3 / n : ℝ) ^ d * ∑ u, v u ^ 2 ≤ ∑ u, v u * ∑ w, massMat d n u w * v w := by
  set W : Fin (n - 1) ⊕ Fin n → ℝ := Sum.elim (fun _ => (1 / 3 / n : ℝ)) (fun _ => 1 / 6 / n)
  set G : ℕ → Fin (n - 1) ⊕ Fin n → ℝ := fun a => Sum.elim
    (fun j : Fin (n - 1) => if (j : ℕ) = a then 1 else 0)
    (fun j : Fin n => if (j : ℕ) = a ∨ (j : ℕ) = a + 1 then (1 : ℝ) else 0)
  have key : ∀ u w, massMat d n u w = ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n,
      (∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) := fun u w => by
    rw [mass_entry]
    simp only [fun i => e1_gram n (u i) (w i) (by have := (u i).2; omega)
      (by have := (w i).2; omega)]
    rw [Fintype.prod_sum]
    simp only [← Finset.prod_mul_distrib, mul_assoc]
    rfl
  have hκ : ∀ κ : Fin d → Fin (n - 1) ⊕ Fin n,
      (∏ i, W (κ i)) * (∑ u, v u * ∏ i, G (u i) (κ i)) ^ 2 = ∑ u, ∑ w,
        v u * ((∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) * v w) := by
    intro κ
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  have hQ : ∑ u, v u * ∑ w, massMat d n u w * v w =
      ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n, (∏ i, W (κ i)) * (∑ u, v u * ∏ i, G (u i) (κ i)) ^ 2 := by
    simp only [hκ, key, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ u : Node d n, ∑ κ : Fin d → Fin (n - 1) ⊕ Fin n, ∑ w : Node d n,
          v u * ((∏ i, W (κ i)) * ((∏ i, G (u i) (κ i)) * ∏ i, G (w i) (κ i)) * v w) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hW : ∀ κ : Fin d → Fin (n - 1) ⊕ Fin n, 0 ≤ ∏ i, W (κ i) := fun κ =>
    Finset.prod_nonneg fun i _ => by rcases κ i with _ | _ <;> simp [W] <;> positivity
  let emb : (Node d n) ↪ (Fin d → Fin (n - 1) ⊕ Fin n) :=
    ⟨fun j => Sum.inl ∘ j, fun _ _ h => funext fun i => Sum.inl_injective (congrFun h i)⟩
  rw [hQ]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (Finset.univ.map emb)) fun κ _ _ => mul_nonneg (hW κ) (sq_nonneg _))
  rw [Finset.sum_map, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hG : ∀ u : Node d n, ∏ i, G (u i) (emb j i) = if j = u then 1 else 0 := fun u => by
    show ∏ i, G (u i) (Sum.inl (j i)) = _
    simp only [G, Sum.elim_inl, Finset.prod_boole]
    simp [funext_iff, Fin.ext_iff]
  have hWj : ∏ i, W (emb j i) = (1 / 3 / n : ℝ) ^ d := by
    show ∏ i, W (Sum.inl (j i)) = _
    simp only [W, Sum.elim_inl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hG, hWj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem mass_upper (d n : ℕ) (v : Node d n → ℝ) :
    ∑ u, v u * ∑ w, massMat d n u w * v w ≤ (1 / n : ℝ) ^ d * ∑ u, v u ^ 2 := by
  have hM : ∀ u w, 0 ≤ massMat d n u w := fun u w => by
    rw [mass_entry]; exact Finset.prod_nonneg fun i _ => e1_nonneg _ _ _
  have hsym : ∀ u w, massMat d n u w = massMat d n w u := fun u w => by
    simp only [mass_entry, e1_symm n (u _)]
  have hR : ∀ u, ∑ w, massMat d n u w ≤ (1 / n : ℝ) ^ d := fun u => by
    simp only [mass_entry]
    rw [← (Fintype.prod_sum fun i (b : Fin (n - 1)) => e1 n (u i) b)]
    refine le_of_le_of_eq (b := ∏ _i : Fin d, (1 / n : ℝ)) ?_ (by simp)
    exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun b _ => e1_nonneg _ _ _)
      fun i _ => e1_row n (u i)
  have hA : ∑ u, ∑ w, massMat d n u w * v w ^ 2 = ∑ u, ∑ w, massMat d n u w * v u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hsym]
  have hB : ∑ u, ∑ w, massMat d n u w * v u ^ 2 ≤ (1 / n : ℝ) ^ d * ∑ u, v u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR u) (sq_nonneg _)
  have hC : ∑ u, v u * ∑ w, massMat d n u w * v w ≤
      ∑ u, ∑ w, (massMat d n u w * v u ^ 2 / 2 + massMat d n u w * v w ^ 2 / 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => by
      nlinarith [mul_nonneg (hM u w) (sq_nonneg (v u - v w))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hC
  linarith

theorem spec_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    lo ≤ eigMin M ∧ eigMin M ≤ hi ∧ lo ≤ eigMax M ∧ eigMax M ≤ hi := by
  have hb : ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j, rfl⟩ := hx
    have hw := hherm.mulVec_eigenvectorBasis j
    have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
      have := (hherm.eigenvectorBasis).orthonormal.1 j
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa using this
    have hq' : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
        hherm.eigenvalues j := by
      have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
          hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
      simp only [this]
      have : ∑ s, hherm.eigenvectorBasis j s *
          (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
          hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this, hn, mul_one]
    have := hq (hherm.eigenvectorBasis j)
    rw [hq', hn, mul_one, mul_one] at this
    exact this
  obtain ⟨x0, hx0⟩ : (spectrum ℝ M).Nonempty := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hlo : BddBelow (spectrum ℝ M) := ⟨lo, fun x hx => (hb x hx).1⟩
  have hhi : BddAbove (spectrum ℝ M) := ⟨hi, fun x hx => (hb x hx).2⟩
  exact ⟨le_csInf ⟨x0, hx0⟩ fun x hx => (hb x hx).1, (csInf_le hlo hx0).trans (hb x0 hx0).2,
    (hb x0 hx0).1.trans (le_csSup hhi hx0), csSup_le ⟨x0, hx0⟩ fun x hx => (hb x hx).2⟩


/-! ### The 1D cell Gram matrix and its 3D Hadamard structure -/

/-- Node `m` is a corner of cell `p` in direction `i`. -/
noncomputable def Aind {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) (m : Node 3 n) : ℝ :=
  if (p i : ℕ) = (m i : ℕ) ∨ (p i : ℕ) = (m i : ℕ) + 1 then 1 else 0

lemma Aind_nonneg {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) (m : Node 3 n) : 0 ≤ Aind p i m := by
  unfold Aind; split_ifs <;> norm_num

lemma gram1d (n : ℕ) (hn : 1 ≤ n) (q : Fin n) (a b : Fin (n - 1)) :
    ∑ s : Fin 2, R1D n (q, s) a * R1D n (q, s) b =
      1 / n / 6 * ((if a = b then (if (q : ℕ) = a ∨ (q : ℕ) = (a : ℕ) + 1 then (1 : ℝ) else 0)
          else 0) +
        (if (q : ℕ) = a ∨ (q : ℕ) = (a : ℕ) + 1 then (1 : ℝ) else 0) *
        (if (q : ℕ) = b ∨ (q : ℕ) = (b : ℕ) + 1 then (1 : ℝ) else 0)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ)) = 1 / n :=
    Real.mul_self_sqrt (by positivity)
  have h3 : Real.sqrt (3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e1 : Real.sqrt (1 / (n : ℝ)) / 2 * (Real.sqrt (1 / (n : ℝ)) / 2) = 1 / n / 4 := by
    rw [div_mul_div_comm, hs]; ring
  have e2 : Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3) *
      (Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3)) = 1 / n / 12 := by
    rw [div_mul_div_comm, hs, mul_mul_mul_comm, h3]; ring
  simp only [Fin.sum_univ_two, R1D]
  by_cases ha : (q : ℕ) = a
  · by_cases hb : (q : ℕ) = b
    · have hab : a = b := Fin.ext (by omega)
      simp only [eq_true ha, eq_true hb, hab, if_true, true_or, Fin.isValue, one_ne_zero,
        if_false]
      rw [e1, e2]; ring
    · by_cases hb' : (q : ℕ) = (b : ℕ) + 1
      · have hab : a ≠ b := fun h => hb (by rw [ha, h])
        simp only [eq_true ha, eq_false hb, eq_true hb', hab, if_true, if_false, true_or,
          or_true, Fin.isValue, one_ne_zero]
        rw [mul_neg, e1, e2]; ring
      · have hab : a ≠ b := fun h => hb (by rw [ha, h])
        simp only [eq_true ha, eq_false hb, eq_false hb', hab, if_true, if_false, true_or,
          or_false, Fin.isValue, one_ne_zero, mul_zero]
        ring
  · by_cases ha' : (q : ℕ) = (a : ℕ) + 1
    · by_cases hb : (q : ℕ) = b
      · have hab : a ≠ b := fun h => ha (by rw [hb, h])
        simp only [eq_false ha, eq_true ha', eq_true hb, hab, if_true, if_false, true_or,
          or_true, Fin.isValue, one_ne_zero]
        rw [e1, neg_mul (Real.sqrt (1 / (n : ℝ)) / (2 * Real.sqrt 3)), e2]; ring
      · by_cases hb' : (q : ℕ) = (b : ℕ) + 1
        · have hab : a = b := Fin.ext (by omega)
          simp only [eq_false ha, eq_true ha', eq_false hb, eq_true hb', hab, if_true,
            if_false, or_true, Fin.isValue, one_ne_zero]
          rw [neg_mul_neg, e1, e2]; ring
        · have hab : a ≠ b := fun h => hb (by rw [← h]; exact absurd ha' (by
            intro h'; exact hb' (by rw [← h]; exact h')))
          simp only [eq_false ha, eq_true ha', eq_false hb, eq_false hb', hab, if_true,
            if_false, or_true, or_false, Fin.isValue, one_ne_zero, mul_zero]
          ring
    · simp only [eq_false ha, eq_false ha', if_false, or_false, zero_mul, ite_self]
      ring

/-- The cell Gram entry `G_p(m, m') = ∏_i Σ_s R R` in Hadamard form. -/
lemma gram3d (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) (m m' : Node 3 n) :
    ∏ i, ∑ s : Fin 2, R1D n (p i, s) (m i) * R1D n (p i, s) (m' i) =
      ∏ i, (1 / n / 6 * ((if m i = m' i then Aind p i m else 0) + Aind p i m * Aind p i m')) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gram1d n hn (p i) (m i) (m' i)]
  rfl

/-- The quadratic form of a matrix. -/
def qf {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := ∑ m, v m * ∑ m', T m m' * v m'

lemma qf_eq_dot {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf T v = star v ⬝ᵥ (T *ᵥ v) := by
  simp [qf, dotProduct, Matrix.mulVec]

lemma qf_nonneg {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (hT : T.PosSemidef) (v : ι → ℝ) :
    0 ≤ qf T v := by
  rw [qf_eq_dot]; exact hT.dotProduct_mulVec_nonneg v

lemma qf_add {ι : Type*} [Fintype ι] (T U : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (T + U) v = qf T v + qf U v := by
  simp only [qf, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma qf_smul {ι : Type*} [Fintype ι] (c : ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (c • T) v = c * qf T v := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring

/-- The block matrix `[m_i = m'_i] A_i(m)`. -/
noncomputable def Dm {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  Matrix.of fun m m' => if m i = m' i then Aind p i m else 0

/-- The rank-one matrix `A_i(m) A_i(m')`. -/
noncomputable def Wm {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  Matrix.vecMulVec (fun m => Aind p i m) (fun m => Aind p i m)

lemma Wm_psd {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) : (Wm p i).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (fun m : Node 3 n => Aind p i m)
  simpa [Wm] using this

lemma Dm_psd {n : ℕ} (p : Fin 3 → Fin n) (i : Fin 3) : (Dm p i).PosSemidef := by
  classical
  let A1 : Fin (n - 1) → ℝ := fun a =>
    if (p i : ℕ) = (a : ℕ) ∨ (p i : ℕ) = (a : ℕ) + 1 then 1 else 0
  let e : Fin (n - 1) → Node 3 n → ℝ := fun a m => if m i = a then 1 else 0
  have heq : Dm p i = ∑ a, A1 a • Matrix.vecMulVec (e a) (e a) := by
    ext m m'
    simp only [Dm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, e]
    rw [Finset.sum_eq_single (m i)]
    · by_cases h : m i = m' i
      · simp [h, A1, Aind]
      · simp [h, Ne.symm h]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  rw [heq]
  refine Matrix.posSemidef_sum _ fun a _ => ?_
  refine Matrix.PosSemidef.smul ?_ (by simp only [A1]; split_ifs <;> norm_num)
  have := Matrix.posSemidef_vecMulVec_self_star (e a)
  simpa using this

/-- The Hadamard lower bound `G_p ≥ c³ diag(1{m corner of p})`. -/
lemma hadamard_lower {n : ℕ} (p : Fin 3 → Fin n) (c : ℝ) (hc : 0 ≤ c) (v : Node 3 n → ℝ) :
    c ^ 3 * ∑ m, v m ^ 2 * ∏ i, Aind p i m ≤
      ∑ m, v m * ∑ m', (∏ i, (c * ((if m i = m' i then Aind p i m else 0) +
        Aind p i m * Aind p i m'))) * v m' := by
  set X : Fin 3 → Matrix (Node 3 n) (Node 3 n) ℝ := fun i => c • Dm p i + c • Wm p i with hX
  have hXpsd : ∀ i, (X i).PosSemidef := fun i =>
    ((Dm_psd p i).smul hc).add ((Wm_psd p i).smul hc)
  have hDpsd : ∀ i, (c • Dm p i).PosSemidef := fun i => (Dm_psd p i).smul hc
  have hWpsd : ∀ i, (c • Wm p i).PosSemidef := fun i => (Wm_psd p i).smul hc
  set T1 := (c • Wm p 0) ⊙ X 1 ⊙ X 2
  set T2 := (c • Dm p 0) ⊙ (c • Wm p 1) ⊙ X 2
  set T3 := (c • Dm p 0) ⊙ (c • Dm p 1) ⊙ (c • Wm p 2)
  set T0 := (c • Dm p 0) ⊙ (c • Dm p 1) ⊙ (c • Dm p 2)
  have h1 : 0 ≤ qf T1 v := qf_nonneg _ (((hWpsd 0).hadamard (hXpsd 1)).hadamard (hXpsd 2)) v
  have h2 : 0 ≤ qf T2 v := qf_nonneg _ (((hDpsd 0).hadamard (hWpsd 1)).hadamard (hXpsd 2)) v
  have h3 : 0 ≤ qf T3 v := qf_nonneg _ (((hDpsd 0).hadamard (hDpsd 1)).hadamard (hWpsd 2)) v
  have hsplit : (Matrix.of fun m m' : Node 3 n => ∏ i, (c * ((if m i = m' i then Aind p i m else 0) +
      Aind p i m * Aind p i m'))) = T0 + T1 + T2 + T3 := by
    ext m m'
    simp only [Matrix.of_apply, Fin.prod_univ_three, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, hX, T0, T1, T2, T3, Dm, Wm, Matrix.of_apply,
      Matrix.vecMulVec_apply]
    ring
  have hT0 : qf T0 v = c ^ 3 * ∑ m, v m ^ 2 * ∏ i, Aind p i m := by
    simp only [qf, T0, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, Dm,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [if_true, Fin.prod_univ_three]; ring
    · intro m' _ hm'
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ m' i := by
        by_contra hcon
        push Not at hcon
        exact hm' (funext fun i => (hcon i).symm)
      fin_cases i <;> simp_all
    · simp
  have hq : ∑ m, v m * ∑ m', (∏ i, (c * ((if m i = m' i then Aind p i m else 0) +
      Aind p i m * Aind p i m'))) * v m' =
      qf (Matrix.of fun m m' : Node 3 n => ∏ i, (c * ((if m i = m' i then Aind p i m else 0) +
        Aind p i m * Aind p i m'))) v := rfl
  rw [hq, hsplit, qf_add, qf_add, qf_add, hT0]
  linarith

/-! ### Quadratic forms of `C` and `M` as sums over cells -/

open Classical in
lemma prod_Aind {n : ℕ} (p : Fin 3 → Fin n) (m : Node 3 n) :
    ∏ i, Aind p i m = if Incident m p then 1 else 0 := by
  classical
  unfold Aind Incident
  rw [Finset.prod_boole]
  simp

/-- The local form `Q_p(v) = Σ_{m,m'} v_m G_p(m,m') v_{m'}`. -/
noncomputable def Qp (n : ℕ) (p : Fin 3 → Fin n) (v : Node 3 n → ℝ) : ℝ :=
  ∑ m, v m * ∑ m', (∏ i, ∑ s : Fin 2, R1D n (p i, s) (m i) * R1D n (p i, s) (m' i)) * v m'

open Classical in
lemma Qp_lower (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) (v : Node 3 n → ℝ) :
    (1 / n / 6 : ℝ) ^ 3 * ∑ m, v m ^ 2 * (if Incident m p then 1 else 0) ≤ Qp n p v := by
  have hc : (0 : ℝ) ≤ 1 / n / 6 := by positivity
  have := hadamard_lower p (1 / n / 6) hc v
  simp only [prod_Aind] at this
  unfold Qp
  simp only [gram3d n hn p]
  exact this

open Classical in
lemma Qp_nonneg (n : ℕ) (hn : 1 ≤ n) (p : Fin 3 → Fin n) (v : Node 3 n → ℝ) : 0 ≤ Qp n p v := by
  refine le_trans ?_ (Qp_lower n hn p v)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (by
    by_cases h : Incident m p <;> simp [h])

/-- `vᵀ E_f v = Σ_p f_p Q_p(v)` for the matrix `E_f = ∫ f φ φ`. -/
lemma quad_cells (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (f : E3 → ℝ)
    (hf_reg : ∀ r, ∀ x ∈ data.region r, ∀ y ∈ data.region r, f x = f y)
    (hf_cell : ∀ p, ∀ x ∈ openCell n p, f x = cellValue f n p) (v : Node 3 n → ℝ) :
    ∑ m, v m * ∑ m', (∫ x in Omega, f x * nodal 3 n m x * nodal 3 n m' x) * v m' =
      ∑ p, cellValue f n p * Qp n p v := by
  simp only [entry_eq data n hn f hf_reg hf_cell, rhs_entry]
  unfold Qp
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ m, ∑ p, ∑ m', v m * (cellValue f n p *
        (∏ i, ∑ s : Fin 2, R1D n (p i, s) (m i) * R1D n (p i, s) (m' i)) * v m') := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ p, ∑ m, ∑ m', v m * (cellValue f n p *
        (∏ i, ∑ s : Fin 2, R1D n (p i, s) (m i) * R1D n (p i, s) (m' i)) * v m') := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun m' _ => ?_
        ring

end T4Aux

open T4Aux in
/-- **Theorem 4** (arXiv:2604.05098v2, p. 14). On admissible meshes, the fission matrix `C` of
Problem 4 is block diagonal with respect to `span(B0) ⊕ span(B1)`, where `B0` is the set of
interior nodes all of whose incident cubes have `νΣf = 0`: the off-diagonal blocks and the `B0`
block vanish, and the `B1` block is positive definite with condition number `O(1)` as `h → 0`
(a constant depending only on the data). -/
theorem solution (data : NeutronData) :
    (∀ n : ℕ, IsAdmissible data n →
      ∀ m ∈ zeroFissionNodes data n, ∀ m' ∉ zeroFissionNodes data n,
        fissionMat data n m m' = 0 ∧ fissionMat data n m' m = 0) ∧
    (∀ n : ℕ, IsAdmissible data n →
      ∀ m ∈ zeroFissionNodes data n, ∀ m' ∈ zeroFissionNodes data n,
        fissionMat data n m m' = 0) ∧
    (∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      (fissionBlockB1 data n).PosDef ∧ condNum (fissionBlockB1 data n) ≤ K) := by
  classical
  -- the fission coefficient on cells
  have hnu_cell : ∀ n, IsAdmissible data n → ∀ p, ∀ x ∈ openCell n p,
      data.nuSf x = cellValue data.nuSf n p :=
    fun n hn p x hx => (hn.2 p x hx _ (center_mem n hn.1 p)).2.2
  have hC_entry : ∀ n, IsAdmissible data n → ∀ m m', fissionMat data n m m' =
      ∑ p : Fin 3 → Fin n, cellValue data.nuSf n p *
        ∏ i, (1 / n / 6 * ((if m i = m' i then Aind p i m else 0) + Aind p i m * Aind p i m')) := by
    intro n hn m m'
    rw [show fissionMat data n m m' = ∫ x in Omega, data.nuSf x * nodal 3 n m x * nodal 3 n m' x
      from rfl, entry_eq data n hn.1 data.nuSf data.nuSf_const (hnu_cell n hn), rhs_entry]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [gram3d n hn.1 p]
  -- the `B0` rows and columns vanish
  have hzero : ∀ n, IsAdmissible data n → ∀ m ∈ zeroFissionNodes data n, ∀ m',
      fissionMat data n m m' = 0 ∧ fissionMat data n m' m = 0 := by
    intro n hn m hm m'
    have hm' := (Finset.mem_filter.mp hm).2
    constructor
    · rw [hC_entry n hn]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hinc : Incident m p
      · rw [hm' p hinc, zero_mul]
      · obtain ⟨i, hi⟩ : ∃ i, ¬ ((p i : ℕ) = (m i : ℕ) ∨ (p i : ℕ) = (m i : ℕ) + 1) := by
          by_contra hcon; push Not at hcon; exact hinc hcon
        have hA : Aind p i m = 0 := by simp [Aind, hi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hA]; simp), mul_zero]
    · rw [hC_entry n hn]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hinc : Incident m p
      · rw [hm' p hinc, zero_mul]
      · obtain ⟨i, hi⟩ : ∃ i, ¬ ((p i : ℕ) = (m i : ℕ) ∨ (p i : ℕ) = (m i : ℕ) + 1) := by
          by_contra hcon; push Not at hcon; exact hinc hcon
        have hA : Aind p i m = 0 := by simp [Aind, hi]
        have hfac : 1 / (n : ℝ) / 6 * ((if m' i = m i then Aind p i m' else 0) +
            Aind p i m' * Aind p i m) = 0 := by
          by_cases hmi : m' i = m i
          · have : Aind p i m' = Aind p i m := by simp only [Aind, hmi]
            rw [if_pos hmi, this, hA]; ring
          · rw [if_neg hmi, hA]; ring
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac, mul_zero]
  refine ⟨fun n hn m hm m' _ => hzero n hn m hm m', fun n hn m hm m' _ => (hzero n hn m hm m').1,
    ?_⟩
  -- the `B1` block
  have hfin : (data.nuSf '' closedCube).Finite := by
    have : data.nuSf '' closedCube ⊆ ⋃ r, data.nuSf '' data.region r := by
      rw [← data.region_cover, Set.image_iUnion]
    refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
    apply Set.Subsingleton.finite
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact data.nuSf_const r x hx y hy
  obtain ⟨sp, hsp, hsp_le⟩ : ∃ s : ℝ, 0 < s ∧ ∀ y ∈ data.nuSf '' closedCube, 0 < y → s ≤ y := by
    by_cases hne : (data.nuSf '' closedCube ∩ Set.Ioi 0).Nonempty
    · have hfin' : (data.nuSf '' closedCube ∩ Set.Ioi 0).Finite :=
        hfin.subset Set.inter_subset_left
      refine ⟨sInf (data.nuSf '' closedCube ∩ Set.Ioi 0), (hne.csInf_mem hfin').2, ?_⟩
      intro y hy hy0
      exact csInf_le hfin'.bddBelow ⟨hy, hy0⟩
    · refine ⟨1, one_pos, fun y hy hy0 => absurd ⟨y, hy, hy0⟩ hne⟩
  set smax := data.nuSfMax with hsmax_def
  have hle_smax : ∀ x ∈ closedCube, data.nuSf x ≤ smax :=
    fun x hx => le_csSup hfin.bddAbove ⟨x, hx, rfl⟩
  have h0mem : (0 : E3) ∈ closedCube := fun i => by simp
  have hsmax0 : 0 ≤ smax := (data.nuSf_nonneg _ h0mem).trans (hle_smax _ h0mem)
  have hcv_mem : ∀ n, 1 ≤ n → ∀ p : Fin 3 → Fin n,
      (WithLp.toLp 2 fun i => ((p i : ℝ) + 1 / 2) / n : E3) ∈ closedCube :=
    fun n hn p => Omega_sub (openCell_sub_Omega n hn p (center_mem n hn p))
  have hcv_nonneg : ∀ n, 1 ≤ n → ∀ p, 0 ≤ cellValue data.nuSf n p :=
    fun n hn p => data.nuSf_nonneg _ (hcv_mem n hn p)
  have hcv_le : ∀ n, 1 ≤ n → ∀ p, cellValue data.nuSf n p ≤ smax :=
    fun n hn p => hle_smax _ (hcv_mem n hn p)
  have hcv_pos : ∀ n, 1 ≤ n → ∀ p, 0 < cellValue data.nuSf n p → sp ≤ cellValue data.nuSf n p :=
    fun n hn p hpos => hsp_le _ ⟨_, hcv_mem n hn p, rfl⟩ hpos
  refine ⟨216 * (smax + 1) / sp, by positivity, 1, fun n hn1 hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
  set B1 := {m : Node 3 n // m ∉ zeroFissionNodes data n}
  have hherm : (fissionBlockB1 data n).IsHermitian := by
    ext u w
    simp only [Matrix.conjTranspose_apply, star_trivial, fissionBlockB1, Matrix.submatrix_apply,
      fissionMat]
    congr 1; ext x; ring
  by_cases hB1 : IsEmpty B1
  · refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hherm, fun x hx => absurd (funext fun u => isEmptyElim u) hx⟩
    · have hsub : Subsingleton (Matrix B1 B1 ℝ) := inferInstance
      have hspec : spectrum ℝ (fissionBlockB1 data n) = ∅ := spectrum.of_subsingleton _
      simp only [condNum, eigMax, eigMin, hspec, Real.sSup_empty, Real.sInf_empty, div_zero]
      positivity
  · rw [not_isEmpty_iff] at hB1
    -- extension by zero
    let ext : (B1 → ℝ) → Node 3 n → ℝ := fun v m => if h : m ∉ zeroFissionNodes data n then
      v ⟨m, h⟩ else 0
    have hsum_ext : ∀ (v : B1 → ℝ) (g : Node 3 n → ℝ),
        ∑ m, ext v m * g m = ∑ u : B1, v u * g u.1 := by
      intro v g
      rw [← Fintype.sum_subtype_add_sum_subtype (fun m => m ∉ zeroFissionNodes data n)]
      have h2 : ∑ i : {x // ¬ (x ∉ zeroFissionNodes data n)}, ext v i * g i = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [ext, i.2]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [ext, u.2]
    have hqf : ∀ v : B1 → ℝ, ∑ u, v u * ∑ w, fissionBlockB1 data n u w * v w =
        ∑ m, ext v m * ∑ m', fissionMat data n m m' * ext v m' := by
      intro v
      rw [hsum_ext]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      have := hsum_ext v (fun m' => fissionMat data n u.1 m')
      simp only [mul_comm (ext v _), mul_comm (v _)] at this ⊢
      rw [this]
      rfl
    have hnorm : ∀ v : B1 → ℝ, ∑ m, ext v m ^ 2 = ∑ u, v u ^ 2 := by
      intro v
      have := hsum_ext v (ext v)
      simp only [sq]
      rw [this]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [ext, u.2]
    have hC_quad : ∀ v : Node 3 n → ℝ, ∑ m, v m * ∑ m', fissionMat data n m m' * v m' =
        ∑ p, cellValue data.nuSf n p * Qp n p v :=
      fun v => quad_cells data n hn.1 data.nuSf data.nuSf_const (hnu_cell n hn) v
    have hM_quad : ∀ v : Node 3 n → ℝ, ∑ m, v m * ∑ m', massMat 3 n m m' * v m' =
        ∑ p, Qp n p v := by
      intro v
      have h := quad_cells data n hn.1 (fun _ => (1 : ℝ)) (fun _ _ _ _ _ => rfl)
        (fun _ _ _ => rfl) v
      have e : ∀ m m', massMat 3 n m m' =
          ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * nodal 3 n m x * nodal 3 n m' x := by
        intro m m'; simp [massMat, Omega]
      simp only [e, h]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [cellValue]
    set lo := sp * (1 / n / 6 : ℝ) ^ 3 with hlo
    set hi := smax * (1 / n : ℝ) ^ 3 with hhi
    have hlo_pos : 0 < lo := by positivity
    have hlower : ∀ v : B1 → ℝ,
        lo * ∑ u, v u ^ 2 ≤ ∑ u, v u * ∑ w, fissionBlockB1 data n u w * v w := by
      intro v
      rw [hqf, hC_quad, ← hnorm]
      calc lo * ∑ m, ext v m ^ 2
          = (1 / n / 6 : ℝ) ^ 3 * ∑ m, ext v m ^ 2 * sp := by
            rw [hlo, ← Finset.sum_mul]; ring
        _ ≤ (1 / n / 6 : ℝ) ^ 3 * ∑ m, ext v m ^ 2 *
            ∑ p, cellValue data.nuSf n p * (if Incident m p then 1 else 0) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hm : m ∈ zeroFissionNodes data n
            · have : ext v m = 0 := by simp [ext, hm]
              rw [this]; simp
            · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              have hm' : ¬ ∀ p, Incident m p → cellValue data.nuSf n p = 0 := by
                intro h; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              push Not at hm'
              obtain ⟨p0, hinc, hne⟩ := hm'
              have hpos : 0 < cellValue data.nuSf n p0 :=
                lt_of_le_of_ne (hcv_nonneg n hn.1 p0) (Ne.symm hne)
              calc sp ≤ cellValue data.nuSf n p0 * (if Incident m p0 then 1 else 0) := by
                    rw [if_pos hinc, mul_one]; exact hcv_pos n hn.1 p0 hpos
                _ ≤ ∑ p, cellValue data.nuSf n p * (if Incident m p then 1 else 0) :=
                    Finset.single_le_sum (f := fun p => cellValue data.nuSf n p *
                      (if Incident m p then (1 : ℝ) else 0))
                      (fun p _ => mul_nonneg (hcv_nonneg n hn.1 p) (by split_ifs <;> norm_num))
                      (Finset.mem_univ p0)
        _ = ∑ p, cellValue data.nuSf n p * ((1 / n / 6 : ℝ) ^ 3 *
            ∑ m, ext v m ^ 2 * (if Incident m p then 1 else 0)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
            ring
        _ ≤ ∑ p, cellValue data.nuSf n p * Qp n p (ext v) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (Qp_lower n hn.1 p (ext v)) (hcv_nonneg n hn.1 p)
    have hupper : ∀ v : B1 → ℝ,
        ∑ u, v u * ∑ w, fissionBlockB1 data n u w * v w ≤ hi * ∑ u, v u ^ 2 := by
      intro v
      rw [hqf, hC_quad, ← hnorm]
      calc ∑ p, cellValue data.nuSf n p * Qp n p (ext v)
          ≤ ∑ p, smax * Qp n p (ext v) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (hcv_le n hn.1 p) (Qp_nonneg n hn.1 p _)
        _ = smax * ∑ m, ext v m * ∑ m', massMat 3 n m m' * ext v m' := by
            rw [hM_quad, Finset.mul_sum]
        _ ≤ smax * ((1 / n : ℝ) ^ 3 * ∑ m, ext v m ^ 2) :=
            mul_le_mul_of_nonneg_left (mass_upper 3 n (ext v)) hsmax0
        _ = hi * ∑ m, ext v m ^ 2 := by rw [hhi]; ring
    obtain ⟨h1, -, -, h4⟩ := spec_bounds (fissionBlockB1 data n) hherm lo hi
      (fun v => ⟨hlower v, hupper v⟩)
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hherm, fun x hx => ?_⟩
      have hx2 : 0 < ∑ u, x u ^ 2 := by
        obtain ⟨u, hu⟩ : ∃ u, x u ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hx (funext hcon)
        exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
          (f := fun u => x u ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ u))
      have := hlower x
      have heq : star x ⬝ᵥ (fissionBlockB1 data n *ᵥ x) =
          ∑ u, x u * ∑ w, fissionBlockB1 data n u w * x w := by
        simp [dotProduct, Matrix.mulVec]
      rw [heq]
      nlinarith
    · have hmin : 0 < eigMin (fissionBlockB1 data n) := hlo_pos.trans_le h1
      unfold condNum
      rw [div_le_iff₀ hmin]
      calc eigMax (fissionBlockB1 data n) ≤ hi := h4
        _ = 216 * smax / sp * lo := by
            rw [hhi, hlo]; field_simp; ring
        _ ≤ 216 * (smax + 1) / sp * lo := by
            apply mul_le_mul_of_nonneg_right _ hlo_pos.le
            apply div_le_div_of_nonneg_right _ hsp.le
            linarith
        _ ≤ 216 * (smax + 1) / sp * eigMin (fissionBlockB1 data n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
