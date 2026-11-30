-- Prove2me | solution 1 for MultiSpinCounting.Positive.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:41:10.835102+00:00
-- url     : https://prove2.me/submissions/1d5626a0-36ac-4c4c-b6d2-3c69fb9ff4f9

import Mathlib
import Definitions.hex_d6.hex_f1.Def_MultiSpinCounting_Positive_Polytopes
import Theorems.hex_87.hex_15.Thm_CompOT_Sinkhorn_theorem_4_1
import Theorems.hex_af.hex_4e.Thm_MultiSpinCounting_Positive_soundness


namespace MultiSpinCounting.Positive
namespace P43

lemma step_bounds (P : ℕ) (x : ℝ) (hx : 0 < x) :
    (2:ℝ) ^ (roundExponent x) ≤ x ∧ x < (2:ℝ) ^ (roundExponent x + 1) ∧
    ((roundStep P x : ℚ) : ℝ) = (2:ℝ) ^ (roundExponent x - (P:ℤ) + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s := roundExponent x with hs
  have h1 : (s : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have h2 : Real.log x / Real.log 2 < s + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_intCast]
    rw [le_div_iff₀ hl2] at h1
    have : Real.log ((2:ℝ) ^ (s:ℝ)) ≤ Real.log x := by
      rw [Real.log_rpow (by norm_num)]; linarith
    exact (Real.log_le_log_iff (by positivity) hx).1 this
  · rw [← Real.rpow_intCast]
    rw [div_lt_iff₀ hl2] at h2
    have : Real.log x < Real.log ((2:ℝ) ^ (((s+1:ℤ)):ℝ)) := by
      rw [Real.log_rpow (by norm_num)]; push_cast; linarith
    exact (Real.log_lt_log_iff hx (by positivity)).1 this
  · simp [roundStep, hs]

lemma round_props (P : ℕ) (hP : 3 ≤ P) (x : ℝ) (hx : 0 < x) :
    0 < (roundDown P x : ℝ) ∧ (roundDown P x : ℝ) ≤ x ∧ x ≤ (roundUp P x : ℝ) ∧
    Real.log (x / (roundDown P x : ℝ)) ≤ roundingAccuracy P ∧
    Real.log ((roundUp P x : ℝ) / x) ≤ roundingAccuracy P := by
  obtain ⟨hlo, hhi, hh⟩ := step_bounds P x hx
  set s := roundExponent x
  set h : ℝ := ((roundStep P x : ℚ) : ℝ) with hhdef
  have hpos : 0 < h := by rw [hh]; positivity
  -- δ = h / x ≤ 2^(1-P)
  set δ : ℝ := (2:ℝ) ^ ((1:ℤ) - (P:ℤ)) with hδ
  have hhx : h ≤ δ * x := by
    have : h = δ * (2:ℝ) ^ s := by
      rw [hh, hδ, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
  have hδ4 : δ ≤ 1/4 := by
    rw [hδ]
    have : (1:ℤ) - P ≤ -2 := by omega
    calc (2:ℝ) ^ ((1:ℤ) - (P:ℤ)) ≤ (2:ℝ) ^ (-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) this
      _ = 1/4 := by norm_num
  have hδpos : 0 < δ := by positivity
  have hacc : roundingAccuracy P = 2 * δ := by
    rw [roundingAccuracy, hδ, show (2:ℤ) - P = 1 + (1 - P) by ring, zpow_add₀ (by norm_num)]
    norm_num
  have hD : (roundDown P x : ℝ) = h * (⌊x / h⌋ : ℝ) := by
    simp [roundDown, hhdef]
  have hU : (roundUp P x : ℝ) = h * (⌈x / h⌉ : ℝ) := by
    simp [roundUp, hhdef]
  have hxh : x / h - 1 < (⌊x / h⌋ : ℝ) := Int.sub_one_lt_floor _
  have hfl : (⌊x / h⌋ : ℝ) ≤ x / h := Int.floor_le _
  have hcl : (⌈x / h⌉ : ℝ) < x / h + 1 := Int.ceil_lt_add_one _
  have hcl' : x / h ≤ (⌈x / h⌉ : ℝ) := Int.le_ceil _
  have hDlo : x - h < (roundDown P x : ℝ) := by
    rw [hD]; have := mul_lt_mul_of_pos_left hxh hpos
    rwa [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at this
  have hDle : (roundDown P x : ℝ) ≤ x := by
    rw [hD]; have := mul_le_mul_of_nonneg_left hfl hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hUhi : (roundUp P x : ℝ) < x + h := by
    rw [hU]; have := mul_lt_mul_of_pos_left hcl hpos
    rwa [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at this
  have hUle : x ≤ (roundUp P x : ℝ) := by
    rw [hU]; have := mul_le_mul_of_nonneg_left hcl' hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hDpos : 0 < (roundDown P x : ℝ) := by nlinarith
  refine ⟨hDpos, hDle, hUle, ?_, ?_⟩
  · have hy : 0 < x / (roundDown P x : ℝ) := div_pos hx hDpos
    refine (Real.log_le_sub_one_of_pos hy).trans ?_
    rw [hacc, div_sub_one hDpos.ne', div_le_iff₀ hDpos]
    nlinarith
  · have hy : 0 < (roundUp P x : ℝ) / x := div_pos (lt_of_lt_of_le hx hUle) hx
    refine (Real.log_le_sub_one_of_pos hy).trans ?_
    rw [hacc, div_sub_one hx.ne', div_le_iff₀ hx]
    nlinarith

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43
open CompOT.Sinkhorn

lemma hm_bdd {q : ℕ} (u u' : Fin q → ℝ) (i : Fin q) :
    BddAbove (Set.range fun j => u i * u' j / (u j * u' i)) := Set.finite_range _ |>.bddAbove

lemma hm_bdd2 {q : ℕ} (u u' : Fin q → ℝ) :
    BddAbove (Set.range fun i => ⨆ j, u i * u' j / (u j * u' i)) := Set.finite_range _ |>.bddAbove

lemma hm_term_le_sup {q : ℕ} (u u' : Fin q → ℝ) (i j : Fin q) :
    u i * u' j / (u j * u' i) ≤ ⨆ i, ⨆ j, u i * u' j / (u j * u' i) :=
  (le_ciSup (hm_bdd u u' i) j).trans (le_ciSup (f := fun i => ⨆ j, u i * u' j / (u j * u' i))
    (hm_bdd2 u u') i)

lemma hm_term_le {q : ℕ} (u u' : Fin q → ℝ) (hu : ∀ a, 0 < u a) (hu' : ∀ a, 0 < u' a)
    (i j : Fin q) : u i * u' j / (u j * u' i) ≤ Real.exp (hilbertMetric u u') := by
  have ht : 0 < u i * u' j / (u j * u' i) := by
    have := hu i; have := hu' j; have := hu j; have := hu' i; positivity
  have h := hm_term_le_sup u u' i j
  rw [hilbertMetric, Real.exp_log (lt_of_lt_of_le ht h)]
  exact h

/-- If every term is at most `exp B`, the Hilbert metric is at most `B`. -/
lemma hm_le_of {q : ℕ} [NeZero q] (u u' : Fin q → ℝ) (hu : ∀ a, 0 < u a) (hu' : ∀ a, 0 < u' a)
    (B : ℝ) (h : ∀ i j, u i * u' j / (u j * u' i) ≤ Real.exp B) : hilbertMetric u u' ≤ B := by
  have ht : 0 < u 0 * u' 0 / (u 0 * u' 0) := by
    have := hu 0; have := hu' 0; positivity
  have hS : (⨆ i, ⨆ j, u i * u' j / (u j * u' i)) ≤ Real.exp B :=
    ciSup_le fun i => ciSup_le fun j => h i j
  rw [hilbertMetric]
  have hpos := lt_of_lt_of_le ht (hm_term_le_sup u u' 0 0)
  calc Real.log _ ≤ Real.log (Real.exp B) := Real.log_le_log hpos hS
    _ = B := Real.log_exp B

lemma le_sup_fin {q : ℕ} (f : Fin q → ℝ) (i : Fin q) : f i ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove i

lemma eta_term_le {q : ℕ} (K : Matrix (Fin q) (Fin q) ℝ) (i j k l : Fin q) :
    K i k * K j l / (K j k * K i l) ≤ eta K := by
  unfold eta
  refine le_trans ?_ (le_sup_fin _ i)
  refine le_trans ?_ (le_sup_fin _ j)
  refine le_trans ?_ (le_sup_fin _ k)
  exact le_sup_fin (fun l => K i k * K j l / (K j k * K i l)) l

lemma eta_ge_one {q : ℕ} [NeZero q] (K : Matrix (Fin q) (Fin q) ℝ) (hK : ∀ i j, 0 < K i j) :
    1 ≤ eta K := by
  have h1 : K 0 0 * K 0 0 / (K 0 0 * K 0 0) = 1 := by
    have := hK 0 0; field_simp
  rw [← h1]; exact eta_term_le K 0 0 0 0

lemma tanh_log_quarter (η : ℝ) (hη : 0 < η) :
    Real.tanh (Real.log η / 4) = (Real.sqrt η - 1) / (Real.sqrt η + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set w := Real.exp (Real.log η / 4) with hw
  have hwpos : 0 < w := Real.exp_pos _
  have hneg : Real.exp (-(Real.log η / 4)) = w⁻¹ := by rw [Real.exp_neg]
  have hsq : Real.sqrt η = w ^ 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hη, hw, ← Real.exp_nat_mul]; congr 1; ring
  rw [hneg, hsq]
  field_simp

lemma lam_eq_cB {q : ℕ} [NeZero q] (K : Fin q → Fin q → ℝ) (hK : ∀ i j, 0 < K i j) :
    lam (K : Matrix (Fin q) (Fin q) ℝ) = cB K := by
  have h1 := eta_ge_one (K : Matrix (Fin q) (Fin q) ℝ) hK
  show (Real.sqrt (eta K) - 1) / (Real.sqrt (eta K) + 1) = Real.tanh (Real.log (eta K) / 4)
  rw [tanh_log_quarter _ (by linarith)]

lemma cB_nonneg {q : ℕ} [NeZero q] (K : Fin q → Fin q → ℝ) (hK : ∀ i j, 0 < K i j) :
    0 ≤ cB K := by
  have h1 := eta_ge_one (K : Matrix (Fin q) (Fin q) ℝ) hK
  rw [← lam_eq_cB K hK]
  show 0 ≤ (Real.sqrt (eta K) - 1) / (Real.sqrt (eta K) + 1)
  have : 1 ≤ Real.sqrt (eta K) := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  apply div_nonneg <;> linarith

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43

lemma castite (p : Prop) [Decidable p] (x y : ℚ) :
    (((if p then x else y : ℚ)) : ℝ) = if p then (x:ℝ) else (y:ℝ) := by split_ifs <;> rfl

lemma mem_ratio {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n) (L U : Fin q → Fin q → ℚ)
    (h : (neighbors Φ v).Nonempty) (z : Fin q → ℝ) (hz : z ∈ polySet (makePoly Φ v L U))
    (a b : Fin q) (hab : a ≠ b) :
    (L a b : ℝ) * z b ≤ z a ∧ z a ≤ (U a b : ℝ) * z b := by
  classical
  simp only [polySet, makePoly, if_pos h, Set.mem_ofPred_eq] at hz
  have hmem : ∀ r ∈ ((List.finRange q).flatMap (fun a =>
        ((List.finRange q).filter (fun b => b ≠ a)).flatMap (fun b =>
          [((fun c => (if c = b then L a b else 0) - (if c = a then 1 else 0)), (0:ℚ)),
           ((fun c => (if c = a then 1 else 0) - (if c = b then U a b else 0)), (0:ℚ))]))),
      ∑ c, (r.1 c : ℝ) * z c ≤ (r.2 : ℝ) := by
    intro r hr; apply hz; simp only [List.mem_append]; right; convert hr
  constructor
  · have := hmem ((fun c => (if c = b then L a b else 0) - (if c = a then 1 else 0)), (0:ℚ)) (by
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_filter, true_and]
      exact ⟨a, b, by simpa using hab.symm, by simp⟩)
    simp only [Rat.cast_sub, castite, Rat.cast_zero, Rat.cast_one, sub_mul, ite_mul,
      zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    linarith
  · have := hmem ((fun c => (if c = a then 1 else 0) - (if c = b then U a b else 0)), (0:ℚ)) (by
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_filter, true_and]
      exact ⟨a, b, by simpa using hab.symm, by simp⟩)
    simp only [Rat.cast_sub, castite, Rat.cast_zero, Rat.cast_one, sub_mul, ite_mul,
      zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    linarith

lemma mem_iso {n q : ℕ} (Φ : Instance n q ℚ) (v : Fin n) (L U : Fin q → Fin q → ℚ)
    (h : ¬ (neighbors Φ v).Nonempty) (z : Fin q → ℝ) (hz : z ∈ polySet (makePoly Φ v L U))
    (a : Fin q) : z a = ((Φ.field v a / ∑ c, Φ.field v c : ℚ) : ℝ) := by
  classical
  simp only [polySet, makePoly, if_neg h, Set.mem_ofPred_eq] at hz
  have h1 := hz ((fun c => if c = a then 1 else 0), Φ.field v a / ∑ c, Φ.field v c) (by
    simp only [List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨a, by simp⟩)
  have h2 := hz ((fun c => if c = a then -1 else 0), -(Φ.field v a / ∑ c, Φ.field v c)) (by
    simp only [List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨a, by simp⟩)
  simp only [castite, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, ite_mul, zero_mul, one_mul,
    neg_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
  linarith

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43
open CompOT.Sinkhorn

lemma hm_self {q : ℕ} [NeZero q] (x : Fin q → ℝ) (hx : ∀ a, 0 < x a) : hilbertMetric x x = 0 := by
  have : ∀ i j, x i * x j / (x j * x i) = 1 := by
    intro i j; have := hx i; have := hx j; field_simp
  simp [hilbertMetric, this]

lemma diam_le {n q : ℕ} [NeZero q] (Φ : Instance n q ℚ) (v : Fin n) (L U : Fin q → Fin q → ℚ)
    (h : (neighbors Φ v).Nonempty) (hW : PolyWellDefined (polySet (makePoly Φ v L U)))
    (hL : ∀ a b, a ≠ b → 0 < (L a b : ℝ)) (B : ℝ)
    (hB : ∀ a b, a ≠ b → Real.log ((U a b : ℝ) / (L a b : ℝ)) ≤ B)
    (a0 b0 : Fin q) (h0 : a0 ≠ b0) :
    hilbertDiameter (polySet (makePoly Φ v L U)) ≤ B := by
  obtain ⟨⟨z0, hz0⟩, _, hpos, _, _⟩ := hW
  have hLU : ∀ a b, a ≠ b → (L a b : ℝ) ≤ U a b := by
    intro a b hab
    obtain ⟨h1, h2⟩ := mem_ratio Φ v L U h z0 hz0 a b hab
    have := hpos z0 hz0 b
    exact le_of_mul_le_mul_right (h1.trans h2) this
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hB a0 b0 h0)
    apply Real.log_nonneg
    rw [le_div_iff₀ (hL a0 b0 h0), one_mul]; exact hLU a0 b0 h0
  unfold hilbertDiameter
  refine csSup_le (⟨hilbertMetric z0 z0, z0, hz0, z0, hz0, rfl⟩ : (hilbertValues _).Nonempty) ?_
  rintro r ⟨x, hx, y, hy, rfl⟩
  apply hm_le_of x y (hpos x hx) (hpos y hy) B
  intro i j
  by_cases hij : i = j
  · subst hij
    have := hpos x hx i; have := hpos y hy i
    rw [show x i * y i / (x i * y i) = 1 by field_simp]
    exact Real.one_le_exp hB0
  · have hLp := hL i j hij
    have hUL : 0 < (U i j : ℝ) / (L i j : ℝ) := div_pos (lt_of_lt_of_le hLp (hLU i j hij)) hLp
    refine le_trans ?_ ((Real.exp_log hUL).symm.le.trans (Real.exp_le_exp.2 (hB i j hij)))
    obtain ⟨hx1, hx2⟩ := mem_ratio Φ v L U h x hx i j hij
    obtain ⟨hy1, hy2⟩ := mem_ratio Φ v L U h y hy i j hij
    have := hpos x hx i; have := hpos x hx j; have := hpos y hy i; have := hpos y hy j
    rw [div_le_div_iff₀ (by positivity) hLp]
    have := mul_le_mul hx2 hy1 (by positivity) (by nlinarith)
    nlinarith

lemma diam_iso {n q : ℕ} [NeZero q] (Φ : Instance n q ℚ) (v : Fin n) (L U : Fin q → Fin q → ℚ)
    (h : ¬ (neighbors Φ v).Nonempty) (hW : PolyWellDefined (polySet (makePoly Φ v L U))) :
    hilbertDiameter (polySet (makePoly Φ v L U)) = 0 := by
  obtain ⟨⟨z0, hz0⟩, _, hpos, _, _⟩ := hW
  have hsub : hilbertValues (polySet (makePoly Φ v L U)) ⊆ {0} := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    have hxy : x = y := funext fun a => by rw [mem_iso Φ v L U h x hx a, mem_iso Φ v L U h y hy a]
    subst hxy
    exact hm_self x (hpos x hx)
  have hne : (hilbertValues (polySet (makePoly Φ v L U))).Nonempty := ⟨hilbertMetric z0 z0, z0, hz0, z0, hz0, rfl⟩
  unfold hilbertDiameter
  rw [(hne.subset_singleton_iff).1 hsub, csSup_singleton]

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43
open CompOT.Sinkhorn

lemma nbr_mem {n q : ℕ} {R : Type} (Φ : Instance n q R) (v i : Fin n) (hi : i ∈ neighbors Φ v) :
    i ∈ Φ.active ∧ Φ.graph.Adj v i := by
  classical
  unfold neighbors at hi; simpa using hi

lemma inter_pos {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active)
    (i : Fin n) (hi : i ∈ neighbors Φ v) (a c : Fin q) : 0 < Φ.interaction v i a c := by
  obtain ⟨h1, h2⟩ := nbr_mem Φ v i hi
  exact (hΦ.2 v hv i h1 h2).1 a c

lemma child_pos {n q : ℕ} (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active)
    (i : Fin n) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  classical
  have hact : (child Φ v i a b).active = Φ.active.erase v := rfl
  have hgr : (child Φ v i a b).graph = Φ.graph := rfl
  have hint : (child Φ v i a b).interaction = Φ.interaction := rfl
  have hfld : ∀ u c, (child Φ v i a b).field u c = if u ∈ neighbors Φ v then
      (if u < i then Φ.interaction v u a c * Φ.field u c
       else if i < u then Φ.interaction v u b c * Φ.field u c
       else Φ.field u c) else Φ.field u c := by
    intro u c; simp only [child]
  refine ⟨?_, ?_⟩
  · intro u hu c
    rw [hact] at hu
    have hu' := Finset.mem_of_mem_erase hu
    have hf := hΦ.1 u hu' c
    rw [hfld]
    split_ifs with h1 h2 h3
    · exact mul_pos (inter_pos Φ hΦ v hv u h1 a c) hf
    · exact mul_pos (inter_pos Φ hΦ v hv u h1 b c) hf
    · exact hf
    · exact hf
  · intro u hu w hw hadj
    rw [hact] at hu hw; rw [hgr] at hadj; rw [hint]
    exact hΦ.2 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hadj

lemma child_mem {n q : ℕ} (Φ : Instance n q ℚ) (v i : Fin n) (hi : i ∈ neighbors Φ v) (a b : Fin q) :
    i ∈ (child Φ v i a b).active := by
  obtain ⟨h1, h2⟩ := nbr_mem Φ v i hi
  show i ∈ Φ.active.erase v
  exact Finset.mem_erase.2 ⟨fun h => Φ.graph.loopless.irrefl v (h ▸ h2), h1⟩

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43
open CompOT.Sinkhorn Matrix

lemma fmin_spec {q : ℕ} [NeZero q] (f : Fin q → ℚ) : (∃ c, finiteMin f = f c) ∧ ∀ c, finiteMin f ≤ f c := by
  classical
  have hne : (Finset.univ.image f).Nonempty := Finset.univ_nonempty.image f
  have e : finiteMin f = (Finset.univ.image f).min' hne := by
    unfold finiteMin; rw [dif_pos hne]
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    exact ⟨c, by rw [e, hc]⟩
  · rw [e]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

lemma fmax_spec {q : ℕ} [NeZero q] (f : Fin q → ℚ) : (∃ c, finiteMax f = f c) ∧ ∀ c, f c ≤ finiteMax f := by
  classical
  have hne : (Finset.univ.image f).Nonempty := Finset.univ_nonempty.image f
  have e : finiteMax f = (Finset.univ.image f).max' hne := by
    unfold finiteMax; rw [dif_pos hne]
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
    exact ⟨c, by rw [e, hc]⟩
  · rw [e]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ c))

lemma log_ratio {ι : Type} (r : ℚ) (s : Finset ι) (u l : ι → ℚ) (hr : 0 < r)
    (hu : ∀ i ∈ s, 0 < u i) (hl : ∀ i ∈ s, 0 < l i) :
    0 < ((r * ∏ i ∈ s, l i : ℚ) : ℝ) ∧
    Real.log (((r * ∏ i ∈ s, u i : ℚ) : ℝ) / ((r * ∏ i ∈ s, l i : ℚ) : ℝ)) =
      ∑ i ∈ s, Real.log ((u i : ℝ) / (l i : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have : 0 < r * ∏ i ∈ s, l i := mul_pos hr (Finset.prod_pos hl)
    exact_mod_cast this
  · push_cast
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [mul_div_mul_left _ _ hr', ← Finset.prod_div_distrib, Real.log_prod]
    intro i hi
    have := hu i hi; have := hl i hi
    apply div_ne_zero <;> positivity

lemma t0_factor {n q : ℕ} [NeZero q] (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n)
    (hv : v ∈ Φ.active) (a b : Fin q) (i : Fin n) (hi : i ∈ neighbors Φ v) :
    0 < finiteMin (fun c => Φ.interaction v i a c / Φ.interaction v i b c) ∧
    0 < finiteMax (fun c => Φ.interaction v i a c / Φ.interaction v i b c) ∧
    Real.log (((finiteMax (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ) /
      ((finiteMin (fun c => Φ.interaction v i a c / Φ.interaction v i b c) : ℚ) : ℝ)) ≤
      deltaB ((realInstance Φ).interaction v i) := by
  obtain ⟨⟨c, hc⟩, -⟩ := fmax_spec (fun c => Φ.interaction v i a c / Φ.interaction v i b c)
  obtain ⟨⟨c', hc'⟩, -⟩ := fmin_spec (fun c => Φ.interaction v i a c / Φ.interaction v i b c)
  have p := inter_pos Φ hΦ v hv i hi
  have h1 := p a c; have h2 := p b c; have h3 := p a c'; have h4 := p b c'
  rw [hc, hc']
  refine ⟨by positivity, by positivity, ?_⟩
  set K : Matrix (Fin q) (Fin q) ℝ := (realInstance Φ).interaction v i with hK
  have hKpos : ∀ x y, 0 < K x y := fun x y => by simp only [hK, realInstance]; exact_mod_cast p x y
  have e : (((Φ.interaction v i a c / Φ.interaction v i b c : ℚ)) : ℝ) /
      ((Φ.interaction v i a c' / Φ.interaction v i b c' : ℚ) : ℝ) =
      K a c * K b c' / (K b c * K a c') := by
    simp only [hK, realInstance]; push_cast
    have : (0:ℝ) < Φ.interaction v i b c := by exact_mod_cast h2
    have : (0:ℝ) < Φ.interaction v i a c' := by exact_mod_cast h3
    have : (0:ℝ) < Φ.interaction v i b c' := by exact_mod_cast h4
    field_simp
  rw [e, deltaB]
  have hpos : 0 < K a c * K b c' / (K b c * K a c') := by
    have := hKpos a c; have := hKpos b c'; have := hKpos b c; have := hKpos a c'; positivity
  exact Real.log_le_log hpos (eta_term_le K a b c c')

lemma ts_factor {n q : ℕ} [NeZero q] (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n)
    (hv : v ∈ Φ.active) (P : ℕ) (hP : 3 ≤ P) (a b : Fin q) (i : Fin n) (hi : i ∈ neighbors Φ v)
    (T : Set (Fin q → ℝ)) (hT : PolyWellDefined T)
    (hmin : ∃ z ∈ T, IsLeast (rowRatio Φ v i a b '' T) (rowRatio Φ v i a b z) ∧
      0 < rowRatio Φ v i a b z)
    (hmax : ∃ z ∈ T, IsGreatest (rowRatio Φ v i a b '' T) (rowRatio Φ v i a b z)) :
    0 < roundDown P (sInf (rowRatio Φ v i a b '' T)) ∧
    0 < roundUp P (sSup (rowRatio Φ v i a b '' T)) ∧
    Real.log ((roundUp P (sSup (rowRatio Φ v i a b '' T)) : ℝ) /
      (roundDown P (sInf (rowRatio Φ v i a b '' T)) : ℝ)) ≤
      cB ((realInstance Φ).interaction v i) * hilbertDiameter T + 2 * roundingAccuracy P := by
  obtain ⟨x0, hx0, hleast, hpos0⟩ := hmin
  obtain ⟨x1, hx1, hgreat⟩ := hmax
  rw [hleast.csInf_eq, hgreat.csSup_eq]
  set f := rowRatio Φ v i a b with hf
  have hMm : f x0 ≤ f x1 := hgreat.2 ⟨x0, hx0, rfl⟩
  have hMpos : 0 < f x1 := lt_of_lt_of_le hpos0 hMm
  obtain ⟨hd1, -, -, hd4, -⟩ := round_props P hP (f x0) hpos0
  obtain ⟨-, -, hu3, -, hu5⟩ := round_props P hP (f x1) hMpos
  have hUpos : (0:ℝ) < roundUp P (f x1) := lt_of_lt_of_le hMpos hu3
  refine ⟨by exact_mod_cast hd1, by exact_mod_cast hUpos, ?_⟩
  have esplit : (roundUp P (f x1) : ℝ) / (roundDown P (f x0) : ℝ) =
      ((roundUp P (f x1) : ℝ) / f x1) * ((f x1 / f x0) * (f x0 / (roundDown P (f x0) : ℝ))) := by
    field_simp
  rw [esplit, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  -- the middle term
  set K : Matrix (Fin q) (Fin q) ℝ := (realInstance Φ).interaction v i with hK
  have hKpos : ∀ x y, 0 < K x y := fun x y => by
    simp only [hK, realInstance]; exact_mod_cast inter_pos Φ hΦ v hv i hi x y
  have hxp0 := hT.2.2.1 x0 hx0
  have hxp1 := hT.2.2.1 x1 hx1
  have hKv : ∀ z : Fin q → ℝ, ∀ c, (K *ᵥ z) c = ∑ d, (Φ.interaction v i c d : ℝ) * z d := by
    intro z c; simp [Matrix.mulVec, dotProduct, hK, realInstance]
  have hKvpos : ∀ z : Fin q → ℝ, (∀ c, 0 < z c) → ∀ c, 0 < (K *ᵥ z) c := by
    intro z hz c; rw [hKv]
    exact Finset.sum_pos (fun d _ => mul_pos (by exact_mod_cast inter_pos Φ hΦ v hv i hi c d) (hz d))
      Finset.univ_nonempty
  have eratio : f x1 / f x0 = (K *ᵥ x1) a * (K *ᵥ x0) b / ((K *ᵥ x1) b * (K *ᵥ x0) a) := by
    have h1 := hKvpos x1 hxp1 b; have h2 := hKvpos x0 hxp0 a; have h3 := hKvpos x0 hxp0 b
    simp only [hf, rowRatio, ← hKv]
    field_simp
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hB := (theorem_4_1 hq0 hq0 K hKpos x1 x0 hxp1 hxp0).1
  have hdiam : hilbertMetric x1 x0 ≤ hilbertDiameter T :=
    le_csSup hT.2.2.2.1 ⟨x1, hx1, x0, hx0, rfl⟩
  have hlam : lam K = cB ((realInstance Φ).interaction v i) := lam_eq_cB _ hKpos
  have hc0 : 0 ≤ cB ((realInstance Φ).interaction v i) := cB_nonneg _ hKpos
  have hmid : Real.log (f x1 / f x0) ≤ cB ((realInstance Φ).interaction v i) * hilbertDiameter T := by
    have ht := hm_term_le (K *ᵥ x1) (K *ᵥ x0) (hKvpos x1 hxp1) (hKvpos x0 hxp0) a b
    rw [← eratio] at ht
    calc Real.log (f x1 / f x0) ≤ hilbertMetric (K *ᵥ x1) (K *ᵥ x0) := by
          rw [Real.log_le_iff_le_exp (by positivity)]; exact ht
      _ ≤ lam K * hilbertMetric x1 x0 := hB
      _ ≤ _ := by rw [hlam]; exact mul_le_mul_of_nonneg_left hdiam hc0
  linarith

end P43
end MultiSpinCounting.Positive


namespace MultiSpinCounting.Positive
namespace P43
open CompOT.Sinkhorn Matrix

theorem prop43 {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ)
    (hΦ : IsPositive Φ) (P t : ℕ) (hP : 3 ≤ P) (v : Fin n) (hv : v ∈ Φ.active) :
    PolyWellDefined (polytope P t Φ v) ∧
    (if (neighbors Φ v).Nonempty then
      match t with
      | 0 => hilbertDiameter (polytope P 0 Φ v) ≤
          ∑ i ∈ neighbors Φ v, deltaB ((realInstance Φ).interaction v i)
      | s+1 =>
          (∀ a b : Fin q, a ≠ b → ∀ i ∈ neighbors Φ v,
            PolyWellDefined (polytope P s (child Φ v i a b) i)) ∧
          hilbertDiameter (polytope P (s+1) Φ v) ≤
            sSup {r : ℝ | ∃ a b : Fin q, a ≠ b ∧ r =
              ∑ i ∈ neighbors Φ v,
                (cB ((realInstance Φ).interaction v i) *
                  hilbertDiameter (polytope P s (child Φ v i a b) i) + 2*roundingAccuracy P)}
    else hilbertDiameter (polytope P t Φ v) = 0) := by
  have : NeZero q := ⟨by omega⟩
  have hsnd := soundness hq Φ hΦ P t hP v hv
  refine ⟨hsnd.1, ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hr : ∀ a b : Fin q, 0 < Φ.field v a / Φ.field v b := fun a b =>
    div_pos (hΦ.1 v hv a) (hΦ.1 v hv b)
  by_cases h : (neighbors Φ v).Nonempty
  · rw [if_pos h]
    cases t with
    | zero =>
      have hW : PolyWellDefined (polySet (polyData P 0 Φ v)) := hsnd.1
      rw [polyData] at hW
      show hilbertDiameter (polySet (polyData P 0 Φ v)) ≤ _
      rw [polyData]
      refine diam_le Φ v _ _ h hW ?_ _ ?_ _ _ h01
      · intro a b hab
        exact (log_ratio _ (neighbors Φ v) _ _ (hr a b)
          (fun i hi => (t0_factor Φ hΦ v hv a b i hi).2.1)
          (fun i hi => (t0_factor Φ hΦ v hv a b i hi).1)).1
      · intro a b hab
        rw [(log_ratio _ (neighbors Φ v) _ _ (hr a b)
          (fun i hi => (t0_factor Φ hΦ v hv a b i hi).2.1)
          (fun i hi => (t0_factor Φ hΦ v hv a b i hi).1)).2]
        exact Finset.sum_le_sum fun i hi => (t0_factor Φ hΦ v hv a b i hi).2.2
    | succ s =>
      have hE : ExtremaWellDefined P s Φ v := hsnd.2.1
      have hch : ∀ a b : Fin q, a ≠ b → ∀ i ∈ neighbors Φ v,
          PolyWellDefined (polytope P s (child Φ v i a b) i) := fun a b _ i hi =>
        (soundness hq _ (child_pos Φ hΦ v hv i a b) P s hP i (child_mem Φ v i hi a b)).1
      refine ⟨hch, ?_⟩
      have hbdd : BddAbove {r : ℝ | ∃ a b : Fin q, a ≠ b ∧ r =
              ∑ i ∈ neighbors Φ v,
                (cB ((realInstance Φ).interaction v i) *
                  hilbertDiameter (polytope P s (child Φ v i a b) i) + 2*roundingAccuracy P)} := by
        apply (Set.finite_range (fun p : Fin q × Fin q => ∑ i ∈ neighbors Φ v,
                (cB ((realInstance Φ).interaction v i) *
                  hilbertDiameter (polytope P s (child Φ v i p.1 p.2) i) + 2*roundingAccuracy P))).bddAbove.mono
        rintro r ⟨a, b, -, rfl⟩; exact ⟨(a, b), rfl⟩
      have hTF : ∀ a b : Fin q, a ≠ b → ∀ i ∈ neighbors Φ v, _ := fun a b hab i hi =>
        ts_factor Φ hΦ v hv P hP a b i hi _ (hch a b hab i hi)
          (hE a b hab i hi).2.2.2.1 (hE a b hab i hi).2.2.2.2
      have hW : PolyWellDefined (polySet (polyData P (s+1) Φ v)) := hsnd.1
      rw [polyData] at hW
      show hilbertDiameter (polySet (polyData P (s+1) Φ v)) ≤ _
      rw [polyData]
      refine diam_le Φ v _ _ h hW ?_ _ ?_ _ _ h01
      · intro a b hab
        exact (log_ratio _ (neighbors Φ v) _ _ (hr a b)
          (fun i hi => (hTF a b hab i hi).2.1) (fun i hi => (hTF a b hab i hi).1)).1
      · intro a b hab
        refine le_trans (le_of_eq (log_ratio _ (neighbors Φ v) _ _ (hr a b)
          (fun i hi => (hTF a b hab i hi).2.1) (fun i hi => (hTF a b hab i hi).1)).2) ?_
        refine le_trans (Finset.sum_le_sum fun i hi => (hTF a b hab i hi).2.2) ?_
        exact le_csSup hbdd ⟨a, b, hab, rfl⟩
  · rw [if_neg h]
    have hW : PolyWellDefined (polySet (polyData P t Φ v)) := hsnd.1
    show hilbertDiameter (polySet (polyData P t Φ v)) = 0
    cases t with
    | zero => rw [polyData] at hW ⊢; exact diam_iso Φ v _ _ h hW
    | succ s => rw [polyData] at hW ⊢; exact diam_iso Φ v _ _ h hW

end P43
end MultiSpinCounting.Positive

open MultiSpinCounting.Positive in
theorem solution {n q : ℕ} (hq : 3 ≤ q) (Φ : Instance n q ℚ)
    (hΦ : IsPositive Φ) (P t : ℕ) (hP : 3 ≤ P) (v : Fin n) (hv : v ∈ Φ.active) :
    PolyWellDefined (polytope P t Φ v) ∧
    (if (neighbors Φ v).Nonempty then
      match t with
      | 0 => hilbertDiameter (polytope P 0 Φ v) ≤
          ∑ i ∈ neighbors Φ v, deltaB ((realInstance Φ).interaction v i)
      | s+1 =>
          (∀ a b : Fin q, a ≠ b → ∀ i ∈ neighbors Φ v,
            PolyWellDefined (polytope P s (child Φ v i a b) i)) ∧
          hilbertDiameter (polytope P (s+1) Φ v) ≤
            sSup {r : ℝ | ∃ a b : Fin q, a ≠ b ∧ r =
              ∑ i ∈ neighbors Φ v,
                (cB ((realInstance Φ).interaction v i) *
                  hilbertDiameter (polytope P s (child Φ v i a b) i) + 2*roundingAccuracy P)}
    else hilbertDiameter (polytope P t Φ v) = 0) :=
  MultiSpinCounting.Positive.P43.prop43 hq Φ hΦ P t hP v hv
