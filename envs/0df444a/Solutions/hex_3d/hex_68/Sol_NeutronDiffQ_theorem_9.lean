-- Prove2me | solution 1 for NeutronDiffQ.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:24.550053+00:00
-- url     : https://prove2.me/submissions/4fbb06fc-106f-4101-bb3d-62c28b94ccaa

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open MeasureTheory
open scoped Matrix
open NeutronDiffQ HunterPDE.Shared

namespace T9Aux




lemma multiIndexList_single {d : ℕ} (i : Fin d) :
    multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold multiIndexList
  have h1 : ∀ j : Fin d, List.replicate ((Pi.single i 1 : Fin d → ℕ) j) j =
      if j = i then [j] else [] := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1]
  have key : ∀ L : List (Fin d), L.flatMap (fun j => if j = i then [j] else []) =
      List.replicate (L.count i) i := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, ih, List.count_cons]
      by_cases h : a = i
      · subst h; simp [List.replicate_succ]
      · simp [h]
  rw [key, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
  rfl

lemma multiDeriv_single {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    multiDeriv φ (Pi.single i 1) = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  unfold multiDeriv
  rw [multiIndexList_single]
  rfl

/-- A Lipschitz function has the a.e. line derivative as weak derivative. -/
lemma hasWeakDeriv_lip {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {C : NNReal} (hf : LipschitzWith C f) (i : Fin d) :
    HasWeakDeriv Ω (Pi.single i 1) f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.locallyIntegrable_lineDeriv _).locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφΩ⟩ := hφ
  obtain ⟨Cφ, hCφ⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have h1 : ∫ x in Ω, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x =
      ∫ x, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφΩ h)), mul_zero]
  have h2 : ∫ x in Ω, f x * multiDeriv φ (Pi.single i 1) x =
      ∫ x, f x * multiDeriv φ (Pi.single i 1) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [multiDeriv_single]
    have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    have : fderiv ℝ φ x = 0 := by
      have := (tsupport_fderiv_subset ℝ (f := φ)).mt hx'
      exact image_eq_zero_of_notMem_tsupport this
    simp [this]
  rw [h1, h2, hf.integral_lineDeriv_mul_eq hCφ hφc, multiDeriv_single]
  have h3 : ∀ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x =
      -(f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    rw [(hdiff x).lineDeriv_eq_fderiv, map_neg]; ring
  simp only [h3, integral_neg, Finset.sum_pi_single', Finset.mem_univ, if_true, pow_one]
  ring

/-- Weak derivatives are unique a.e. on an open set. -/
lemma weakDeriv_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (α : Fin d → ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : HasWeakDeriv Ω α f g) :
    weakDeriv Ω α f =ᵐ[volume.restrict Ω] g := by
  have hex : ∃ g, HasWeakDeriv Ω α f g := ⟨g, hg⟩
  have hg' : HasWeakDeriv Ω α f (weakDeriv Ω α f) := by
    unfold weakDeriv; rw [dif_pos hex]; exact hex.choose_spec
  set g' := weakDeriv Ω α f
  have hint : ∀ (k : EuclideanSpace ℝ (Fin d) → ℝ), LocallyIntegrableOn k Ω volume →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunction Ω φ →
      Integrable (fun x => k x * φ x) (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∫ x in Ω, k x * φ x = ∫ x, k x * φ x := by
    intro k hk φ hφ
    obtain ⟨hφs, hφc, hφΩ⟩ := hφ
    have hK : IsCompact (tsupport φ) := hφc
    have hkK : IntegrableOn k (tsupport φ) := hk.integrableOn_compact_subset hφΩ hK
    have hprod : IntegrableOn (fun x => k x * φ x) (tsupport φ) :=
      hkK.mul_continuousOn hφs.continuous.continuousOn hK
    have hzero : ∀ x ∉ tsupport φ, k x * φ x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    refine ⟨hprod.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact hzero x (fun h => hx (hφΩ h))
  have h0 : ∀ᵐ x ∂volume, x ∈ Ω → (g' - g) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg'.2.1.sub hg.2.1)
    intro φ hφs hφc hφΩ
    have hφ : IsTestFunction Ω φ := ⟨hφs, hφc, hφΩ⟩
    have e1 := hg'.2.2 φ hφ
    have e2 := hg.2.2 φ hφ
    obtain ⟨i1, j1⟩ := hint g' hg'.2.1 φ hφ
    obtain ⟨i2, j2⟩ := hint g hg.2.1 φ hφ
    have : ∫ x, φ x • (g' - g) x = (∫ x, g' x * φ x) - ∫ x, g x * φ x := by
      calc ∫ x, φ x • (g' - g) x = ∫ x, (g' x * φ x - g x * φ x) := by
            congr 1; ext x; simp only [smul_eq_mul, Pi.sub_apply]; ring
        _ = (∫ x, g' x * φ x) - ∫ x, g x * φ x := integral_sub i1 i2
    rw [this, ← j1, ← j2, e1, e2, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  have := hx hxΩ
  simpa [sub_eq_zero] using this



/-- The 1D stiffness matrix `n · tridiag(-1, 2, -1)` on the `n-1` interior nodes. -/
noncomputable def T (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  fun a b => (n : ℝ) * (if a = b then 2 else if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1
    then -1 else 0)

/-- Summation by parts for the second difference. -/
lemma sbp (V : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (V (k + 1) - V k) ^ 2 =
      ∑ a ∈ Finset.range N, V (a + 1) * (2 * V (a + 1) - V a - V (a + 2)) +
        (V 0 ^ 2 - V 0 * V 1 + V (N + 1) ^ 2 - V N * V (N + 1)) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `(T v)_a = n (2 V(a+1) − V(a) − V(a+2))` for `v_a = V(a+1)`, `V 0 = V n = 0`. -/
lemma T_mulVec (n : ℕ) (V : ℕ → ℝ) (h0 : V 0 = 0) (hn : V n = 0) (a : Fin (n - 1)) :
    (T n *ᵥ fun b : Fin (n - 1) => V ((b : ℕ) + 1)) a =
      (n : ℝ) * (2 * V ((a : ℕ) + 1) - V a - V ((a : ℕ) + 2)) := by
  have ha := a.isLt
  simp only [Matrix.mulVec, dotProduct, T]
  have e : ∀ b : Fin (n - 1), (n : ℝ) * (if a = b then 2 else
      if (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1 then -1 else 0) * V ((b : ℕ) + 1) =
      (n : ℝ) * (2 * (if (b : ℕ) = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) + 1 = a then V ((b : ℕ) + 1) else 0) -
        (if (b : ℕ) = (a : ℕ) + 1 then V ((b : ℕ) + 1) else 0)) := by
    intro b
    by_cases h1 : a = b
    · subst h1; simp; ring
    · have h1' : (b : ℕ) ≠ a := fun h => h1 (Fin.ext h.symm)
      by_cases h2 : (a : ℕ) = (b : ℕ) + 1
      · have h3 : ¬ ((b : ℕ) = (a : ℕ) + 1) := by omega
        simp only [eq_false h1, eq_false h1', eq_true h2.symm, eq_false h3, eq_true h2,
          true_or, if_true, if_false]
        ring
      · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_true h3,
            or_true, if_true, if_false]
          ring
        · have h2' : ¬ ((b : ℕ) + 1 = a) := fun h => h2 h.symm
          simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h2', eq_false h3,
            or_false, if_false]
          ring
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b + 1 = (a : ℕ) then V (b + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun b => if b = (a : ℕ) + 1 then V (b + 1) else 0)]
  rw [Finset.sum_ite_eq' (Finset.range (n - 1)) (a : ℕ), if_pos (Finset.mem_range.mpr ha)]
  have hA : ∑ b ∈ Finset.range (n - 1), (if b + 1 = (a : ℕ) then V (b + 1) else 0) = V a := by
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · rw [h, h0]
      exact Finset.sum_eq_zero fun b _ => by simp
    · rw [Finset.sum_eq_single ((a : ℕ) - 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  have hB : ∑ b ∈ Finset.range (n - 1), (if b = (a : ℕ) + 1 then V (b + 1) else 0) =
      V ((a : ℕ) + 2) := by
    rw [Finset.sum_ite_eq' (Finset.range (n - 1)) ((a : ℕ) + 1)]
    split_ifs with h
    · rfl
    · have : (a : ℕ) + 2 = n := by simp at h; omega
      rw [this, hn]
  rw [hA, hB]


/-- Extension of `v` by the ghost values `V 0 = V n = 0`. -/
noncomputable def ext (n : ℕ) (v : Fin (n - 1) → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k < n then v ⟨k - 1, by omega⟩ else 0

lemma ext_zero (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v 0 = 0 := by simp [ext]

lemma ext_n (n : ℕ) (v : Fin (n - 1) → ℝ) : ext n v n = 0 := by simp [ext]

lemma ext_succ (n : ℕ) (v : Fin (n - 1) → ℝ) (a : Fin (n - 1)) : ext n v ((a : ℕ) + 1) = v a := by
  have := a.isLt
  simp only [ext]
  rw [dif_pos (by omega)]
  congr 1

lemma sum_v_sq (n : ℕ) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a ^ 2 = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 := by
  calc ∑ a, v a ^ 2 = ∑ a : Fin (n - 1), ext n v ((a : ℕ) + 1) ^ 2 := by simp only [ext_succ]
    _ = ∑ a ∈ Finset.range (n - 1), ext n v (a + 1) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) ^ 2) (n - 1)

lemma quad_T (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b =
      (n : ℝ) * ∑ k ∈ Finset.range n, (ext n v (k + 1) - ext n v k) ^ 2 := by
  have hv : v = fun b : Fin (n - 1) => ext n v ((b : ℕ) + 1) :=
    funext fun b => (ext_succ n v b).symm
  have key : ∀ a : Fin (n - 1), ∑ b, T n a b * v b =
      (n : ℝ) * (2 * ext n v ((a : ℕ) + 1) - ext n v a - ext n v ((a : ℕ) + 2)) := by
    intro a
    have := T_mulVec n (ext n v) (ext_zero n v) (ext_n n v) a
    rw [← hv] at this
    exact this
  simp only [key]
  have hva : ∀ a : Fin (n - 1), v a = ext n v ((a : ℕ) + 1) := fun a => (ext_succ n v a).symm
  simp only [hva]
  rw [Fin.sum_univ_eq_sum_range (fun a => ext n v (a + 1) * ((n : ℝ) *
    (2 * ext n v (a + 1) - ext n v a - ext n v (a + 2))))]
  have hs := sbp (ext n v) (n - 1)
  rw [show n - 1 + 1 = n by omega, ext_zero, ext_n] at hs
  rw [hs, mul_add, Finset.mul_sum]
  have hb : (0 : ℝ) ^ 2 - 0 * ext n v 1 + 0 ^ 2 - ext n v (n - 1) * 0 = 0 := by ring
  rw [hb, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma quad_lower (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    1 / (n : ℝ) * ∑ a, v a ^ 2 ≤ ∑ a, v a * ∑ b, T n a b * v b := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  set E := ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 with hE
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hpt : ∀ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ n * E := by
    intro j hj
    have hj' : j + 1 ≤ n := by simp at hj; omega
    have htel : V (j + 1) = ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) := by
      rw [Finset.sum_range_sub, show V 0 = 0 from ext_zero n v, sub_zero]
    rw [htel]
    calc (∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k)) ^ 2
        ≤ ((Finset.range (j + 1)).card : ℝ) * ∑ k ∈ Finset.range (j + 1), (V (k + 1) - V k) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * E := by
          rw [Finset.card_range]
          apply mul_le_mul (by exact_mod_cast hj') _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
            hnpos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj')
            fun k _ _ => sq_nonneg _
  have hsum : ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ (n : ℝ) * (n * E) := by
    calc ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 ≤ ∑ j ∈ Finset.range (n - 1), (n : ℝ) * E :=
          Finset.sum_le_sum hpt
      _ = ((n - 1 : ℕ) : ℝ) * (n * E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n * E) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le n 1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnpos]
  nlinarith

lemma quad_upper (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    ∑ a, v a * ∑ b, T n a b * v b ≤ 4 * (n : ℝ) * ∑ a, v a ^ 2 := by
  rw [quad_T n hn, sum_v_sq]
  set V := ext n v
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ∑ k ∈ Finset.range n, V (k + 1) ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega, show V n = 0 from ext_n n v]
    simp
  have h2 : ∑ k ∈ Finset.range n, V k ^ 2 = ∑ j ∈ Finset.range (n - 1), V (j + 1) ^ 2 := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [Finset.sum_range_succ', show V 0 = 0 from ext_zero n v]
    simp
  have h3 : ∑ k ∈ Finset.range n, (V (k + 1) - V k) ^ 2 ≤
      ∑ k ∈ Finset.range n, (2 * V (k + 1) ^ 2 + 2 * V k ^ 2) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (V (k + 1) + V k)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at h3
  nlinarith

lemma T_symm (n : ℕ) : (T n).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, T]
  by_cases h : b = a
  · subst h; rfl
  · have h' : a ≠ b := fun e => h e.symm
    simp only [h, h', if_false]
    congr 2
    exact propext or_comm

lemma T_eig (n : ℕ) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    T n *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      ((n : ℝ) * (2 - 2 * Real.cos θ)) • (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  funext a
  have h := T_mulVec n (fun k => Real.sin (k * θ)) (by simp) (by simpa using hθ) a
  rw [h, Pi.smul_apply, smul_eq_mul]
  have e1 : Real.sin (((a : ℕ) : ℝ) * θ) = Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ - θ) := by
    congr 1; push_cast; ring
  have e2 : Real.sin ((((a : ℕ) + 2 : ℕ) : ℝ) * θ) =
      Real.sin ((((a : ℕ) + 1 : ℕ) : ℝ) * θ + θ) := by
    congr 1; push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring

lemma mem_spectrum_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : v ≠ 0) (l : ℝ) (h : M *ᵥ v = l • v) : l ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hdet : (algebraMap ℝ (Matrix ι ι ℝ) l - M).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunit
    exact hunit.ne_zero
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]



lemma hat_lip (n m : ℕ) : LipschitzWith (n : NNReal) (hat n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [hat, Real.dist_eq, NNReal.coe_natCast]
  calc |max 0 (1 - |(n : ℝ) * x - m|) - max 0 (1 - |(n : ℝ) * y - m|)|
      ≤ |(1 - |(n : ℝ) * x - m|) - (1 - |(n : ℝ) * y - m|)| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ = abs (|(n : ℝ) * y - m| - |(n : ℝ) * x - m|) := by congr 1; ring
    _ ≤ |((n : ℝ) * y - m) - ((n : ℝ) * x - m)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = n * |x - y| := by
        rw [show ((n : ℝ) * y - m) - ((n : ℝ) * x - m) = -((n : ℝ) * (x - y)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

lemma nodal1_eq (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    nodal 1 n m x = hat n ((m 0 : ℕ) + 1) (x 0) := by
  simp [nodal]

lemma nodal1_lip (n : ℕ) (m : Node 1 n) : LipschitzWith (n : NNReal) (nodal 1 n m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [nodal1_eq, nodal1_eq]
  calc dist (hat n ((m 0 : ℕ) + 1) (x 0)) (hat n ((m 0 : ℕ) + 1) (y 0))
      ≤ n * dist (x 0) (y 0) := (hat_lip n _).dist_le_mul _ _
    _ ≤ n * dist x y := by
        apply mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y 0) (by positivity)

lemma lineDeriv1 (n : ℕ) (m : Node 1 n) (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv ℝ (nodal 1 n m) x (EuclideanSpace.single 0 1) = deriv (hat n ((m 0 : ℕ) + 1)) (x 0) := by
  unfold lineDeriv
  have : (fun t : ℝ => nodal 1 n m (x + t • EuclideanSpace.single 0 1)) =
      fun t => hat n ((m 0 : ℕ) + 1) (x 0 + t) := by
    funext t; rw [nodal1_eq]; simp
  rw [this, deriv_comp_const_add, add_zero]

lemma isOpen_cube (d : ℕ) : IsOpen (openUnitCube d) := by
  have : openUnitCube d = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [openUnitCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)


/-- The hat function `φ_{a+1}` on the cell `[k/n, (k+1)/n]`. -/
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

/-- The slope of `φ_{a+1}` on the cell `k`. -/
noncomputable def slope (n a k : ℕ) : ℝ :=
  (n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0))

lemma deriv_hat_on_cell (n k a : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Set.Ioo ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :
    deriv (hat n (a + 1)) t = slope n a k := by
  have hev : hat n (a + 1) =ᶠ[nhds t] loc n k a := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hat_on_cell n k a hn s hs
  rw [hev.deriv_eq]
  unfold loc slope
  by_cases h1 : a = k
  · subst h1
    simp only [if_true]
    have : a + 1 ≠ a := by omega
    simp only [this, if_false]
    rw [deriv_sub_const, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
  · by_cases h2 : a + 1 = k
    · simp only [h1, h2, if_false, if_true]
      rw [deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
    · simp only [h1, h2, if_false]
      simp

lemma hat_deriv_bound (n m : ℕ) (t : ℝ) : ‖deriv (hat n m) t‖ ≤ n := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) (hat_lip n m)
  simpa using this

lemma int_cell (n k a b : ℕ) (hn : 1 ≤ n) :
    ∫ t in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      1 / n * (slope n a k * slope n b k) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hnpos.le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => slope n a k * slope n b k)
      (fun t ht => by simp only; rw [deriv_hat_on_cell n k a hn t ht,
        deriv_hat_on_cell n k b hn t ht]),
    setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
  congr 1
  field_simp
  ring

lemma int01 (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) :
    ∫ t in Set.Ioo (0 : ℝ) 1, deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t =
      (n : ℝ) * (2 * (if a = b then 1 else 0) - (if b + 1 = a then 1 else 0) -
        (if b = a + 1 then 1 else 0)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => deriv (hat n (a + 1)) t * deriv (hat n (b + 1)) t)
    (a := fun k : ℕ => (k : ℝ) / n) (n := n) (fun k _ => by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le)).mpr ?_
      refine Measure.integrableOn_of_bounded (M := (n : ℝ) * n) ?_ ?_ ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · exact ((measurable_deriv _).mul (measurable_deriv _)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul]
        exact mul_le_mul (hat_deriv_bound n _ t) (hat_deriv_bound n _ t) (norm_nonneg _)
          (by positivity))
  simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one] at hsum
  rw [div_self hnpos.ne'] at hsum
  rw [← hsum]
  simp only [int_cell n _ a b hn1, slope]
  -- the sum of slope products
  have hδ : ∀ (c : ℕ) (g : ℕ → ℝ), c < n →
      ∑ k ∈ Finset.range n, (if c = k then (1 : ℝ) else 0) * g k = g c := by
    intro c g hc
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hc)]
  have e : ∀ k, 1 / (n : ℝ) * ((n : ℝ) * ((if a = k then 1 else 0) - (if a + 1 = k then 1 else 0)) *
      ((n : ℝ) * ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0)))) =
      (n : ℝ) * ((if a = k then (1 : ℝ) else 0) * ((if b = k then 1 else 0) -
        (if b + 1 = k then 1 else 0)) - (if a + 1 = k then (1 : ℝ) else 0) *
        ((if b = k then 1 else 0) - (if b + 1 = k then 1 else 0))) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    hδ a (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega),
    hδ (a + 1) (fun k => (if b = k then (1 : ℝ) else 0) - (if b + 1 = k then 1 else 0)) (by omega)]
  congr 1
  by_cases h1 : a = b
  · subst h1; simp; norm_num
  · have h1' : b ≠ a := fun h => h1 h.symm
    by_cases h2 : b + 1 = a
    · have h3 : b ≠ a + 1 := by omega
      simp [h1, h1', h2, h3]
    · by_cases h3 : b = a + 1
      · simp [h1, h1', h2, h3]
      · have h4 : b + 1 ≠ a + 1 := by omega
        simp [h1, h1', h2, h3, h4]



lemma hat_abs_le (n m : ℕ) (r : ℝ) : |hat n m r| ≤ 1 := by
  have h0 : 0 ≤ hat n m r := le_max_left _ _
  have h1 : hat n m r ≤ 1 := by
    unfold hat; apply max_le (by norm_num); linarith [abs_nonneg ((n : ℝ) * r - m)]
  rw [abs_of_nonneg h0]; exact h1

lemma lip_mul {E : Type*} [PseudoMetricSpace E] (f g : E → ℝ) (Kf Kg : NNReal)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hf1 : ∀ x, |f x| ≤ 1)
    (hg1 : ∀ x, |g x| ≤ 1) : LipschitzWith (Kf + Kg) (fun x => f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  have h1 : |f x * (g x - g y)| ≤ Kg * dist x y := by
    rw [abs_mul]
    calc |f x| * |g x - g y| ≤ 1 * |g x - g y| :=
          mul_le_mul_of_nonneg_right (hf1 x) (abs_nonneg _)
      _ = dist (g x) (g y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kg * dist x y := hg.dist_le_mul x y
  have h2 : |g y * (f x - f y)| ≤ Kf * dist x y := by
    rw [abs_mul]
    calc |g y| * |f x - f y| ≤ 1 * |f x - f y| :=
          mul_le_mul_of_nonneg_right (hg1 y) (abs_nonneg _)
      _ = dist (f x) (f y) := by rw [one_mul, Real.dist_eq]
      _ ≤ Kf * dist x y := hf.dist_le_mul x y
  calc |f x * (g x - g y) + g y * (f x - f y)| ≤ |f x * (g x - g y)| + |g y * (f x - f y)| :=
        abs_add_le _ _
    _ ≤ Kg * dist x y + Kf * dist x y := add_le_add h1 h2
    _ = ↑(Kf + Kg) * dist x y := by push_cast; ring

lemma coord_hat_lip (n k : ℕ) (j : Fin 3) :
    LipschitzWith (n : NNReal) (fun x : EuclideanSpace ℝ (Fin 3) => hat n k (x j)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (hat n k (x j)) (hat n k (y j)) ≤ n * dist (x j) (y j) := (hat_lip n k).dist_le_mul _ _
    _ ≤ n * dist x y := mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y j) (by positivity)

lemma nodal3_lip (n : ℕ) (m : Node 3 n) : ∃ C, LipschitzWith C (nodal 3 n m) := by
  have e : nodal 3 n m = fun x => (hat n ((m 0 : ℕ) + 1) (x 0) * hat n ((m 1 : ℕ) + 1) (x 1)) *
      hat n ((m 2 : ℕ) + 1) (x 2) := by
    funext x; simp [nodal, Fin.prod_univ_three]
  rw [e]
  have h01 := lip_mul _ _ _ _ (coord_hat_lip n ((m 0 : ℕ) + 1) 0) (coord_hat_lip n ((m 1 : ℕ) + 1) 1)
    (fun x => hat_abs_le _ _ _) (fun x => hat_abs_le _ _ _)
  refine ⟨_, lip_mul _ _ _ _ h01 (coord_hat_lip n ((m 2 : ℕ) + 1) 2) (fun x => ?_)
    (fun x => hat_abs_le _ _ _)⟩
  rw [abs_mul]
  have := hat_abs_le n ((m 0 : ℕ) + 1) (x 0)
  have := hat_abs_le n ((m 1 : ℕ) + 1) (x 1)
  nlinarith [abs_nonneg (hat n ((m 0 : ℕ) + 1) (x 0)), abs_nonneg (hat n ((m 1 : ℕ) + 1) (x 1))]

lemma lineDeriv3 (n : ℕ) (m : Node 3 n) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lineDeriv ℝ (nodal 3 n m) x (EuclideanSpace.single i 1) =
      ∏ j, (if j = i then deriv (hat n ((m j : ℕ) + 1)) (x j) else hat n ((m j : ℕ) + 1) (x j)) := by
  unfold lineDeriv
  set C := ∏ j ∈ Finset.univ.erase i, hat n ((m j : ℕ) + 1) (x j) with hC
  have e : (fun t : ℝ => nodal 3 n m (x + t • EuclideanSpace.single i 1)) =
      fun t => hat n ((m i : ℕ) + 1) (x i + t) * C := by
    funext t
    simp only [nodal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
  rw [e, deriv_mul_const_field, deriv_comp_const_add, add_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma transfer3 (F : Fin 3 → ℝ → ℝ) :
    ∫ x in openUnitCube 3, ∏ j, F j (x j) = ∏ j, ∫ t in Set.Ioo (0 : ℝ) 1, F j t := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openUnitCube 3 = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs]
  refine (hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => ∏ j, F j (y j)) _).trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod F]

lemma volume_cube : volume (openUnitCube 3) ≠ ⊤ := by
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hs : openUnitCube 3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  rw [hs, hm.measure_preimage (MeasurableSet.nullMeasurableSet
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)), Real.volume_pi_Ioo]
  simp

lemma int_prod3 (F : Fin 3 → ℝ → ℝ) (hF : ∀ j, Measurable (F j)) (K : ℝ)
    (hK : ∀ j t, |F j t| ≤ K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) => ∏ j, F j (x j)) (openUnitCube 3) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 0)
  refine Measure.integrableOn_of_bounded (M := K ^ 3) volume_cube ?_ ?_
  · refine (Finset.measurable_prod _ fun j _ => (hF j).comp ?_).aestronglyMeasurable
    exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x j)).measurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ j, |F j (x j)| ≤ ∏ _j : Fin 3, K :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hK j (x j))
      _ = K ^ 3 := by simp

theorem poly_int (a b c0 c1 c2 : ℝ) : ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2) =
    c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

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

lemma spec_in {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hherm : M.IsHermitian) (lo hi : ℝ)
    (hq : ∀ v : ι → ℝ, lo * ∑ i, v i ^ 2 ≤ ∑ i, v i * ∑ j, M i j * v j ∧
      ∑ i, v i * ∑ j, M i j * v j ≤ hi * ∑ i, v i ^ 2) :
    ∀ x ∈ spectrum ℝ M, lo ≤ x ∧ x ≤ hi := by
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


/-! ### The 3D Laplacian as a Kronecker sum -/

/-- `P^(3)_{mm'} = Σ_i ∏_j (P^(1) if j = i else M^(1))_{m_j m'_j}`. -/
lemma lap3_entry (n : ℕ) (hn : 2 ≤ n) (m m' : Node 3 n) :
    lapMat 3 n m m' = ∑ i : Fin 3, ∏ j : Fin 3,
      (if j = i then T n (m j) (m' j) else e1 n (m j) (m' j)) := by
  have hn1 : 1 ≤ n := by omega
  let G : Node 3 n → Fin 3 → Fin 3 → ℝ → ℝ := fun m i j t =>
    if j = i then deriv (hat n ((m j : ℕ) + 1)) t else hat n ((m j : ℕ) + 1) t
  have hae : ∀ (m : Node 3 n) (i : Fin 3), wpartialD 3 i (nodal 3 n m) =ᵐ[volume.restrict (openUnitCube 3)]
      fun x => ∏ j, G m i j (x j) := by
    intro m i
    obtain ⟨C, hC⟩ := nodal3_lip n m
    have h := weakDeriv_ae_eq (openUnitCube 3) (isOpen_cube 3) (Pi.single i 1) (nodal 3 n m) _
      (hasWeakDeriv_lip (openUnitCube 3) (nodal 3 n m) hC i)
    refine h.trans (Filter.Eventually.of_forall fun x => ?_)
    exact lineDeriv3 n m x i
  have hall : ∀ᵐ x ∂(volume.restrict (openUnitCube 3)), ∀ i : Fin 3,
      wpartialD 3 i (nodal 3 n m) x = ∏ j, G m i j (x j) ∧
      wpartialD 3 i (nodal 3 n m') x = ∏ j, G m' i j (x j) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hae m i, hae m' i] with x h1 h2
    exact ⟨h1, h2⟩
  have hF : ∀ i, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) =>
      ∏ j, (G m i j (x j) * G m' i j (x j))) (openUnitCube 3) := by
    intro i
    refine int_prod3 (fun j t => G m i j t * G m' i j t) (fun j => ?_) ((n : ℝ) * n) (fun j t => ?_)
    · simp only [G]
      split_ifs
      · exact (measurable_deriv _).mul (measurable_deriv _)
      · exact (by unfold hat; fun_prop : Continuous fun t =>
          hat n ((m j : ℕ) + 1) t * hat n ((m' j : ℕ) + 1) t).measurable
    · simp only [G]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (by simpa using hat_deriv_bound n _ t) (by simpa using hat_deriv_bound n _ t)
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        have := hat_abs_le n ((m j : ℕ) + 1) t
        have := hat_abs_le n ((m' j : ℕ) + 1) t
        nlinarith [abs_nonneg (hat n ((m j : ℕ) + 1) t), abs_nonneg (hat n ((m' j : ℕ) + 1) t)]
  unfold lapMat
  rw [integral_congr_ae (g := fun x => ∑ i : Fin 3, ∏ j, (G m i j (x j) * G m' i j (x j))) ?_]
  · rw [integral_finsetSum _ fun i _ => hF i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transfer3 (fun j t => G m i j t * G m' i j t)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [G]
    by_cases hj : j = i
    · simp only [hj, if_true]
      rw [int01 n hn _ _ (by have := (m i).isLt; omega) (by have := (m' i).isLt; omega)]
      unfold T
      set a := m i
      set b := m' i
      by_cases h1 : a = b
      · rw [if_pos h1, h1]
        have e1' : ¬ ((b : ℕ) + 1 = b) := by omega
        have e2' : ¬ ((b : ℕ) = b + 1) := by omega
        simp only [if_true, eq_false e1', eq_false e2', if_false]
        ring
      · rw [if_neg h1]
        have h1' : (a : ℕ) ≠ (b : ℕ) := fun h => h1 (Fin.ext h)
        by_cases h2 : (b : ℕ) + 1 = a
        · have h3 : (b : ℕ) ≠ (a : ℕ) + 1 := by omega
          rw [if_pos (Or.inl h2.symm)]
          simp only [eq_false h1', eq_true h2, eq_false h3, if_true, if_false]
          ring
        · by_cases h3 : (b : ℕ) = (a : ℕ) + 1
          · rw [if_pos (Or.inr h3)]
            simp only [eq_false h1', eq_false h2, eq_true h3, if_true, if_false]
            ring
          · have h4 : ¬ ((a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1) := by omega
            rw [if_neg h4]
            simp only [eq_false h1', eq_false h2, eq_false h3, if_false]
            ring
    · simp only [hj, if_false]
      exact hat_int n _ _ (by have := (m j).isLt; omega) (by have := (m' j).isLt; omega)
  · filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hx i).1, (hx i).2, ← Finset.prod_mul_distrib]

/-! ### The 1D mass matrix in terms of `T` -/

/-- `M^(1)` as a matrix on `Fin (n-1)`. -/
noncomputable def M1 (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun a b => e1 n a b

lemma M1_eq (n : ℕ) (hn : 1 ≤ n) :
    M1 n = (1 / (6 * n : ℝ)) • ((6 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) -
      (1 / (n : ℝ)) • T n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  ext a b
  simp only [M1, e1, T, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : a = b
  · subst h1; simp; field_simp; ring
  · have h1' : (a : ℕ) ≠ (b : ℕ) := fun h => h1 (Fin.ext h)
    by_cases h2 : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
    · have h2' : (a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1 := by omega
      simp only [h1, h1', h2, h2', if_false, if_true]
      field_simp; ring
    · have h2' : ¬ ((a : ℕ) = (b : ℕ) + 1 ∨ (b : ℕ) = (a : ℕ) + 1) := by omega
      simp only [h1, h1', h2, h2', if_false]
      ring

lemma qf_smul_sub (n : ℕ) (v : Fin (n - 1) → ℝ) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (c d : ℝ) :
    ∑ a, v a * ∑ b, (c • ((d : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) - A)) a b * v b =
      c * (d * ∑ a, v a ^ 2 - ∑ a, v a * ∑ b, A a b * v b) := by
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma M1_quad (n : ℕ) (hn : 2 ≤ n) (v : Fin (n - 1) → ℝ) :
    1 / (3 * n : ℝ) * ∑ a, v a ^ 2 ≤ ∑ a, v a * ∑ b, M1 n a b * v b ∧
      ∑ a, v a * ∑ b, M1 n a b * v b ≤ 1 / (n : ℝ) * ∑ a, v a ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : ∑ a, v a * ∑ b, M1 n a b * v b =
      1 / (6 * n : ℝ) * (6 * ∑ a, v a ^ 2 - ∑ a, v a * ∑ b, ((1 / (n : ℝ)) • T n) a b * v b) := by
    rw [M1_eq n (by omega), qf_smul_sub]
  have e2 : ∑ a, v a * ∑ b, ((1 / (n : ℝ)) • T n) a b * v b =
      1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, e2]
  have hl := quad_lower n hn v
  have hu := quad_upper n hn v
  have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  constructor
  · rw [show 1 / (6 * n : ℝ) = 1 / 6 * (1 / n) by field_simp]
    have : 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b ≤ 4 * ∑ a, v a ^ 2 := by
      calc 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b ≤ 1 / (n : ℝ) * (4 * n * ∑ a, v a ^ 2) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = 4 * ∑ a, v a ^ 2 := by field_simp
    have h3 : 1 / (3 * n : ℝ) = 1 / 6 * (1 / n) * 2 := by field_simp; ring
    rw [h3]
    have : 0 ≤ 1 / 6 * (1 / (n : ℝ)) := by positivity
    nlinarith
  · have hQ : 0 ≤ ∑ a, v a * ∑ b, T n a b * v b :=
      le_trans (mul_nonneg (by positivity) hs) hl
    have : 0 ≤ 1 / (n : ℝ) * ∑ a, v a * ∑ b, T n a b * v b := mul_nonneg (by positivity) hQ
    have h3 : 1 / (6 * n : ℝ) * 6 = 1 / n := by field_simp
    have : 0 ≤ 1 / (6 * n : ℝ) := by positivity
    nlinarith

lemma herm_of_symm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h : ∀ a b, A a b = A b a) :
    A.IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, h]

lemma T_entry_symm (n : ℕ) (a b : Fin (n - 1)) : T n a b = T n b a := by
  have := (T_symm n).apply a b
  simpa using this.symm

lemma M1_entry_symm (n : ℕ) (a b : Fin (n - 1)) : M1 n a b = M1 n b a := by
  simp only [M1, e1]
  split_ifs <;> first | rfl | (exfalso; omega)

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

lemma qf_sub {ι : Type*} [Fintype ι] (T U : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (T - U) v = qf T v - qf U v := by
  simp only [qf, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma qf_smul {ι : Type*} [Fintype ι] (c : ℝ) (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (c • T) v = c * qf T v := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring

lemma qf_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    qf (1 : Matrix ι ι ℝ) v = ∑ m, v m ^ 2 := by
  simp only [qf, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma qf_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (T : κ → Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (∑ k, T k) v = ∑ k, qf (T k) v := by
  unfold qf
  simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ m, ∑ m', ∑ k, v m * (T k m m' * v m') = ∑ m, ∑ k, ∑ m', v m * (T k m m' * v m') :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ m', v m * (T k m m' * v m') := Finset.sum_comm

lemma psd_of_qf {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : ∀ a b, A a b = A b a)
    (hq : ∀ v, 0 ≤ qf A v) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_symm A hA) fun v => by
    rw [← qf_eq_dot]; exact hq v

/-! ### PSD bounds for `T` and `M1` -/

lemma T_lo (n : ℕ) (hn : 2 ≤ n) : (T n - (1 / (n : ℝ)) • 1).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := quad_lower n hn v
    simp only [qf]; linarith

lemma T_hi (n : ℕ) (hn : 2 ≤ n) : ((4 * (n : ℝ)) • 1 - T n).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := quad_upper n hn v
    simp only [qf]; linarith

lemma T_psd (n : ℕ) (hn : 2 ≤ n) : (T n).PosSemidef := by
  have h := (T_lo n hn).add ((Matrix.PosSemidef.one).smul (by positivity : (0 : ℝ) ≤ 1 / n))
  simpa using h

lemma M1_lo (n : ℕ) (hn : 2 ≤ n) : (M1 n - (1 / (3 * n : ℝ)) • 1).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, M1_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := (M1_quad n hn v).1
    simp only [qf]; linarith

lemma M1_hi (n : ℕ) (hn : 2 ≤ n) : ((1 / (n : ℝ)) • 1 - M1 n).PosSemidef := by
  refine psd_of_qf _ (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, M1_entry_symm n a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [qf_sub, qf_smul, qf_one]
    have := (M1_quad n hn v).2
    simp only [qf]; linarith

lemma M1_psd (n : ℕ) (hn : 2 ≤ n) : (M1 n).PosSemidef := by
  have h := (M1_lo n hn).add ((Matrix.PosSemidef.one).smul (by positivity : (0 : ℝ) ≤ 1 / (3 * n)))
  simpa using h

/-! ### Hadamard products of pullbacks -/

lemma had3_lower {ι : Type*} [Fintype ι] (X0 X1 X2 D0 D1 D2 : Matrix ι ι ℝ) (c0 c1 c2 : ℝ)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hX1 : X1.PosSemidef) (hX2 : X2.PosSemidef)
    (hD0 : D0.PosSemidef) (hD1 : D1.PosSemidef) (hE0 : (X0 - c0 • D0).PosSemidef)
    (hE1 : (X1 - c1 • D1).PosSemidef) (hE2 : (X2 - c2 • D2).PosSemidef) (v : ι → ℝ) :
    c0 * c1 * c2 * qf (D0 ⊙ D1 ⊙ D2) v ≤ qf (X0 ⊙ X1 ⊙ X2) v := by
  have hsplit : X0 ⊙ X1 ⊙ X2 = (X0 - c0 • D0) ⊙ X1 ⊙ X2 + (c0 • D0) ⊙ (X1 - c1 • D1) ⊙ X2 +
      (c0 • D0) ⊙ (c1 • D1) ⊙ (X2 - c2 • D2) + (c0 * c1 * c2) • (D0 ⊙ D1 ⊙ D2) := by
    ext a b
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have h1 := qf_nonneg _ ((hE0.hadamard hX1).hadamard hX2) v
  have h2 := qf_nonneg _ (((hD0.smul hc0).hadamard hE1).hadamard hX2) v
  have h3 := qf_nonneg _ (((hD0.smul hc0).hadamard (hD1.smul hc1)).hadamard hE2) v
  rw [hsplit, qf_add, qf_add, qf_add, qf_smul]
  linarith

lemma had3_upper {ι : Type*} [Fintype ι] (X0 X1 X2 D0 D1 D2 : Matrix ι ι ℝ) (C0 C1 C2 : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hX0 : X0.PosSemidef) (hX1 : X1.PosSemidef)
    (hD1 : D1.PosSemidef) (hD2 : D2.PosSemidef) (hF0 : (C0 • D0 - X0).PosSemidef)
    (hF1 : (C1 • D1 - X1).PosSemidef) (hF2 : (C2 • D2 - X2).PosSemidef) (v : ι → ℝ) :
    qf (X0 ⊙ X1 ⊙ X2) v ≤ C0 * C1 * C2 * qf (D0 ⊙ D1 ⊙ D2) v := by
  have hsplit : (C0 * C1 * C2) • (D0 ⊙ D1 ⊙ D2) = X0 ⊙ X1 ⊙ X2 +
      (C0 • D0 - X0) ⊙ (C1 • D1) ⊙ (C2 • D2) + X0 ⊙ (C1 • D1 - X1) ⊙ (C2 • D2) +
      X0 ⊙ X1 ⊙ (C2 • D2 - X2) := by
    ext a b
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have h1 := qf_nonneg _ ((hF0.hadamard (hD1.smul hC1)).hadamard (hD2.smul hC2)) v
  have h2 := qf_nonneg _ ((hX0.hadamard hF1).hadamard (hD2.smul hC2)) v
  have h3 := qf_nonneg _ ((hX0.hadamard hX1).hadamard hF2) v
  have := congrArg (fun M => qf M v) hsplit
  simp only [qf_add, qf_smul] at this
  linarith

/-- Pullback of a matrix on `Fin (n-1)` along the coordinate `j`. -/
def pb {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    Matrix (Node 3 n) (Node 3 n) ℝ :=
  A.submatrix (fun m => m j) (fun m => m j)

lemma pb_psd {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (hA : A.PosSemidef) :
    (pb j A).PosSemidef := hA.submatrix _

lemma pb_sub_smul {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (c : ℝ) :
    pb j A - c • pb j 1 = pb j (A - c • 1) := by
  ext m m'; simp [pb]

lemma pb_smul_sub {n : ℕ} (j : Fin 3) (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (c : ℝ) :
    c • pb j 1 - pb j A = pb j (c • 1 - A) := by
  ext m m'; simp [pb]

lemma pb_one_had {n : ℕ} :
    (pb 0 (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) ⊙ pb 1 1 ⊙ pb 2 1 =
      (1 : Matrix (Node 3 n) (Node 3 n) ℝ) := by
  ext m m'
  simp only [pb, Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : m = m'
  · subst h; simp
  · have : ∃ j, m j ≠ m' j := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    obtain ⟨j, hj⟩ := this
    rw [if_neg h]
    fin_cases j <;> simp_all


/-! ### `P^(3)` as a sum of Hadamard products -/

/-- The 1D factor of the `i`-th Kronecker term in direction `j`. -/
noncomputable def Afac (n : ℕ) (i j : Fin 3) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  if j = i then T n else M1 n

noncomputable def Kterm (n : ℕ) (i : Fin 3) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  pb 0 (Afac n i 0) ⊙ pb 1 (Afac n i 1) ⊙ pb 2 (Afac n i 2)

lemma lap3_eq (n : ℕ) (hn : 2 ≤ n) : lapMat 3 n = ∑ i, Kterm n i := by
  ext m m'
  rw [lap3_entry n hn, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Kterm, pb, Matrix.hadamard_apply, Matrix.submatrix_apply, Fin.prod_univ_three, Afac]
  split_ifs <;> rfl


lemma Afac_psd (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) : (Afac n i j).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_psd n hn
  · exact M1_psd n hn

lemma Afac_lo (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) :
    (Afac n i j - (if j = i then 1 / (n : ℝ) else 1 / (3 * n : ℝ)) • 1).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_lo n hn
  · exact M1_lo n hn

lemma Afac_hi (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3) :
    ((if j = i then 4 * (n : ℝ) else 1 / (n : ℝ)) • 1 - Afac n i j).PosSemidef := by
  unfold Afac; split_ifs
  · exact T_hi n hn
  · exact M1_hi n hn

lemma Kterm_bounds (n : ℕ) (hn : 2 ≤ n) (i : Fin 3) (v : Node 3 n → ℝ) :
    1 / (9 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2 ≤ qf (Kterm n i) v ∧
      qf (Kterm n i) v ≤ 4 / (n : ℝ) * ∑ m, v m ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : Fin 3 → ℝ := fun j => if j = i then 1 / (n : ℝ) else 1 / (3 * n : ℝ)
  let C : Fin 3 → ℝ := fun j => if j = i then 4 * (n : ℝ) else 1 / (n : ℝ)
  have hc : ∀ j, 0 ≤ c j := fun j => by simp only [c]; split_ifs <;> positivity
  have hC : ∀ j, 0 ≤ C j := fun j => by simp only [C]; split_ifs <;> positivity
  have hD : ∀ j : Fin 3, (pb j (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).PosSemidef :=
    fun j => pb_psd j 1 Matrix.PosSemidef.one
  have hlo := had3_lower (pb 0 (Afac n i 0)) (pb 1 (Afac n i 1)) (pb 2 (Afac n i 2))
    (pb 0 1) (pb 1 1) (pb 2 1) (c 0) (c 1) (c 2) (hc 0) (hc 1)
    (pb_psd 1 _ (Afac_psd n hn i 1)) (pb_psd 2 _ (Afac_psd n hn i 2)) (hD 0) (hD 1)
    (by rw [pb_sub_smul]; exact pb_psd 0 _ (Afac_lo n hn i 0))
    (by rw [pb_sub_smul]; exact pb_psd 1 _ (Afac_lo n hn i 1))
    (by rw [pb_sub_smul]; exact pb_psd 2 _ (Afac_lo n hn i 2)) v
  have hhi := had3_upper (pb 0 (Afac n i 0)) (pb 1 (Afac n i 1)) (pb 2 (Afac n i 2))
    (pb 0 1) (pb 1 1) (pb 2 1) (C 0) (C 1) (C 2) (hC 1) (hC 2)
    (pb_psd 0 _ (Afac_psd n hn i 0)) (pb_psd 1 _ (Afac_psd n hn i 1)) (hD 1) (hD 2)
    (by rw [pb_smul_sub]; exact pb_psd 0 _ (Afac_hi n hn i 0))
    (by rw [pb_smul_sub]; exact pb_psd 1 _ (Afac_hi n hn i 1))
    (by rw [pb_smul_sub]; exact pb_psd 2 _ (Afac_hi n hn i 2)) v
  rw [pb_one_had, qf_one] at hlo hhi
  have hc3 : c 0 * c 1 * c 2 = 1 / (9 * (n : ℝ) ^ 3) := by
    simp only [c]; fin_cases i <;> simp <;> field_simp <;> ring
  have hC3 : C 0 * C 1 * C 2 = 4 / (n : ℝ) := by
    simp only [C]; fin_cases i <;> simp <;> field_simp <;> ring
  rw [hc3] at hlo
  rw [hC3] at hhi
  exact ⟨hlo, hhi⟩

lemma lap3_quad (n : ℕ) (hn : 2 ≤ n) (v : Node 3 n → ℝ) :
    1 / (3 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2 ≤ ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ∧
      ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ≤ 12 / (n : ℝ) * ∑ m, v m ^ 2 := by
  have hq : ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' = ∑ i, qf (Kterm n i) v := by
    rw [← qf_sum, ← lap3_eq n hn]; rfl
  rw [hq]
  have h0 := Kterm_bounds n hn 0 v
  have h1 := Kterm_bounds n hn 1 v
  have h2 := Kterm_bounds n hn 2 v
  rw [Fin.sum_univ_three]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · have : 1 / (3 * (n : ℝ) ^ 3) = 3 * (1 / (9 * (n : ℝ) ^ 3)) := by field_simp; ring
    rw [this]; linarith
  · have : 12 / (n : ℝ) = 3 * (4 / (n : ℝ)) := by ring
    rw [this]; linarith

/-! ### Tensor eigenvectors -/

lemma M1_eig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    M1 n *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      (1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) •
        (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  rw [M1_eq n hn, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, T_eig n θ hθ, smul_smul, ← sub_smul, smul_smul]

lemma Afac_eig (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) (i j : Fin 3) :
    Afac n i j *ᵥ (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) =
      (if j = i then (n : ℝ) * (2 - 2 * Real.cos θ)
        else 1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) •
        (fun b : Fin (n - 1) => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) := by
  unfold Afac; split_ifs
  · exact T_eig n θ hθ
  · exact M1_eig n hn θ hθ

lemma lap3_eig_gen (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 1) → ℝ) (lam mu : ℝ)
    (heig : ∀ i j, Afac n i j *ᵥ u = (if j = i then lam else mu) • u) :
    lapMat 3 n *ᵥ (fun m : Node 3 n => ∏ j, u (m j)) =
      (3 * lam * mu ^ 2) • (fun m : Node 3 n => ∏ j, u (m j)) := by
  funext m
  rw [lap3_eq n hn, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hK : ∀ i, (Kterm n i *ᵥ fun m : Node 3 n => ∏ j, u (m j)) m =
      ∏ j, ((if j = i then lam else mu) * u (m j)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Kterm, pb, Matrix.hadamard_apply, Matrix.submatrix_apply]
    have e : ∀ m' : Node 3 n, Afac n i 0 (m 0) (m' 0) * Afac n i 1 (m 1) (m' 1) *
        Afac n i 2 (m 2) (m' 2) * ∏ j, u (m' j) = ∏ j, (Afac n i j (m j) (m' j) * u (m' j)) := by
      intro m'; simp only [Fin.prod_univ_three]; ring
    simp only [e]
    rw [← Fintype.prod_sum (fun j b => Afac n i j (m j) b * u b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := congrFun (heig i j) (m j)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  simp only [hK]
  simp only [Finset.prod_mul_distrib, Fin.sum_univ_three, Fin.prod_univ_three]
  simp
  ring

lemma lap3_eig (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : Real.sin (n * θ) = 0) :
    lapMat 3 n *ᵥ (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * θ)) =
      (3 * ((n : ℝ) * (2 - 2 * Real.cos θ)) *
        (1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ)))) ^ 2) •
        (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * θ)) :=
  lap3_eig_gen n hn (fun b => Real.sin (((b : ℕ) + 1 : ℕ) * θ)) _ _
    (fun i j => Afac_eig n (by omega) θ hθ i j)


lemma lap3_symm (n : ℕ) (hn : 2 ≤ n) : (lapMat 3 n).IsHermitian := by
  refine herm_of_symm _ fun m m' => ?_
  rw [lap3_entry n hn, lap3_entry n hn]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact T_entry_symm n _ _
  · exact M1_entry_symm n _ _

lemma lap3_spec (n : ℕ) (hn : 2 ≤ n) :
    1 / 3 * (1 / (n : ℝ)) ^ 3 ≤ eigMin (lapMat 3 n) ∧
      eigMin (lapMat 3 n) ≤ 3 * Real.pi ^ 2 * (1 / (n : ℝ)) ^ 3 ∧
      2 / 3 * (1 / (n : ℝ)) ≤ eigMax (lapMat 3 n) ∧ eigMax (lapMat 3 n) ≤ 12 * (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hin := spec_in (lapMat 3 n) (lap3_symm n hn) (1 / (3 * (n : ℝ) ^ 3)) (12 / (n : ℝ))
    (lap3_quad n hn)
  have hbb : BddBelow (spectrum ℝ (lapMat 3 n)) := ⟨_, fun x hx => (hin x hx).1⟩
  have hba : BddAbove (spectrum ℝ (lapMat 3 n)) := ⟨_, fun x hx => (hin x hx).2⟩
  have hpi_n : 0 < Real.pi / n := div_pos Real.pi_pos hnpos
  have hpi_n' : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hsin : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hpi_n hpi_n'
  have hθ1 : Real.sin (n * (Real.pi / n)) = 0 := by
    rw [mul_div_cancel₀ _ hnpos.ne']; exact Real.sin_pi
  have hθ2 : Real.sin (n * ((n - 1 : ℝ) * Real.pi / n)) = 0 := by
    rw [show (n : ℝ) * ((n - 1 : ℝ) * Real.pi / n) = ((n - 1 : ℕ) : ℝ) * Real.pi by
      push_cast [show 1 ≤ n by omega]; field_simp]
    exact Real.sin_nat_mul_pi _
  let m0 : Node 3 n := fun _ => ⟨0, by omega⟩
  have hw1 : (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) * (Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h m0
    simp only [Pi.zero_apply, m0, zero_add, Nat.cast_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at this
    exact absurd this (pow_pos hsin 3).ne'
  have hw2 : (fun m : Node 3 n => ∏ j, Real.sin ((((m j : ℕ) + 1 : ℕ) : ℝ) *
      ((n - 1 : ℝ) * Real.pi / n))) ≠ 0 := by
    intro h
    have := congrFun h m0
    simp only [Pi.zero_apply, m0, zero_add, Nat.cast_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at this
    rw [show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.sin_pi_sub] at this
    exact absurd this (pow_pos hsin 3).ne'
  have hm1 := mem_spectrum_of_eig _ _ hw1 _ (lap3_eig n hn (Real.pi / n) hθ1)
  have hm2 := mem_spectrum_of_eig _ _ hw2 _ (lap3_eig n hn ((n - 1 : ℝ) * Real.pi / n) hθ2)
  have hne : (spectrum ℝ (lapMat 3 n)).Nonempty := ⟨_, hm1⟩
  have hmu : ∀ θ : ℝ, 1 / (6 * n : ℝ) * (6 - 1 / (n : ℝ) * ((n : ℝ) * (2 - 2 * Real.cos θ))) =
      (4 + 2 * Real.cos θ) / (6 * n) := by
    intro θ; field_simp; ring
  have hc1 := Real.cos_le_one (Real.pi / n)
  have hc2 := Real.neg_one_le_cos (Real.pi / n)
  have hcos0 : 0 ≤ Real.cos (Real.pi / n) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le_csInf hne fun x hx => (hin x hx).1
    calc 1 / 3 * (1 / (n : ℝ)) ^ 3 = 1 / (3 * (n : ℝ) ^ 3) := by field_simp
      _ ≤ _ := this
  · refine (csInf_le hbb hm1).trans ?_
    rw [hmu]
    have hlam0 : 0 ≤ (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) := by nlinarith
    have hlam1 : (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) ≤ Real.pi ^ 2 * (1 / (n : ℝ)) := by
      have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)
      calc (n : ℝ) * (2 - 2 * Real.cos (Real.pi / n)) ≤ (n : ℝ) * ((Real.pi / n) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hnpos.le
        _ = Real.pi ^ 2 * (1 / (n : ℝ)) := by field_simp
    have hmu0 : 0 ≤ (4 + 2 * Real.cos (Real.pi / n)) / (6 * n) := by
      apply div_nonneg (by linarith) (by positivity)
    have hmu1 : (4 + 2 * Real.cos (Real.pi / n)) / (6 * n) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnpos]; nlinarith
    calc 3 * ((n : ℝ) * (2 - 2 * Real.cos (Real.pi / n))) *
          ((4 + 2 * Real.cos (Real.pi / n)) / (6 * n)) ^ 2
        ≤ 3 * (Real.pi ^ 2 * (1 / (n : ℝ))) * (1 / (n : ℝ)) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlam1 (by norm_num))
            (pow_le_pow_left₀ hmu0 hmu1 2) (sq_nonneg _) (by positivity)
      _ = 3 * Real.pi ^ 2 * (1 / (n : ℝ)) ^ 3 := by ring
  · refine le_trans ?_ (le_csSup hba hm2)
    rw [hmu, show (n - 1 : ℝ) * Real.pi / n = Real.pi - Real.pi / n by field_simp, Real.cos_pi_sub]
    have hlam : 2 * (n : ℝ) ≤ (n : ℝ) * (2 - 2 * -Real.cos (Real.pi / n)) := by nlinarith
    have hmu : 1 / (3 * n : ℝ) ≤ (4 + 2 * -Real.cos (Real.pi / n)) / (6 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc 2 / 3 * (1 / (n : ℝ)) = 3 * (2 * (n : ℝ)) * (1 / (3 * n : ℝ)) ^ 2 := by
          field_simp
      _ ≤ 3 * ((n : ℝ) * (2 - 2 * -Real.cos (Real.pi / n))) *
          ((4 + 2 * -Real.cos (Real.pi / n)) / (6 * n)) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num))
            (pow_le_pow_left₀ (by positivity) hmu 2) (sq_nonneg _) (by nlinarith)
  · have := csSup_le hne fun x hx => (hin x hx).2
    calc eigMax (lapMat 3 n) ≤ 12 / (n : ℝ) := this
      _ = 12 * (1 / (n : ℝ)) := by ring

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

/-- A function constant on each material region is a.e.-strongly measurable on `Ω`. -/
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


/-! ### The diffusion coefficient -/

lemma D_image_finite (data : NeutronData) : (data.D '' closedCube).Finite := by
  have : data.D '' closedCube ⊆ ⋃ r, data.D '' data.region r := by
    rw [← data.region_cover, Set.image_iUnion]
  refine Set.Finite.subset (Set.finite_iUnion fun r => ?_) this
  apply Set.Subsingleton.finite
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact data.D_const r x hx y hy

lemma closedCube_nonempty : closedCube.Nonempty := ⟨0, fun i => by simp⟩

lemma Dmin_pos (data : NeutronData) : 0 < data.Dmin := by
  have hmem := (closedCube_nonempty.image data.D).csInf_mem (D_image_finite data)
  obtain ⟨x, hx, hxe⟩ := hmem
  unfold NeutronData.Dmin
  rw [← hxe]
  exact data.D_pos x hx

lemma Dmin_le (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.Dmin ≤ data.D x :=
  csInf_le (D_image_finite data).bddBelow ⟨x, hx, rfl⟩

lemma le_Dmax (data : NeutronData) (x : E3) (hx : x ∈ closedCube) : data.D x ≤ data.Dmax :=
  le_csSup (D_image_finite data).bddAbove ⟨x, hx, rfl⟩

lemma Dmax_pos (data : NeutronData) : 0 < data.Dmax := by
  have h0 : (0 : E3) ∈ closedCube := fun i => by simp
  exact (data.D_pos _ h0).trans_le (le_Dmax data _ h0)

/-! ### Gradients of the nodal functions -/

noncomputable def Gf (n : ℕ) (m : Node 3 n) (i j : Fin 3) (t : ℝ) : ℝ :=
  if j = i then deriv (hat n ((m j : ℕ) + 1)) t else hat n ((m j : ℕ) + 1) t

noncomputable def gfun (n : ℕ) (m : Node 3 n) (i : Fin 3) (x : E3) : ℝ := ∏ j, Gf n m i j (x j)

lemma Gf_meas (n : ℕ) (m : Node 3 n) (i j : Fin 3) : Measurable (Gf n m i j) := by
  unfold Gf
  split_ifs
  · exact measurable_deriv _
  · exact (by unfold hat; fun_prop : Continuous fun t => hat n ((m j : ℕ) + 1) t).measurable

lemma gfun_meas (n : ℕ) (m : Node 3 n) (i : Fin 3) : Measurable (gfun n m i) :=
  Finset.measurable_prod _ fun j _ => (Gf_meas n m i j).comp
    (by fun_prop : Continuous (fun x : E3 => x j)).measurable

lemma Gf_bound (n : ℕ) (hn : 1 ≤ n) (m : Node 3 n) (i j : Fin 3) (t : ℝ) : |Gf n m i j t| ≤ n := by
  unfold Gf
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  split_ifs
  · simpa using hat_deriv_bound n ((m j : ℕ) + 1) t
  · exact (hat_abs_le n _ t).trans hn'

lemma gfun_bound (n : ℕ) (hn : 1 ≤ n) (m : Node 3 n) (i : Fin 3) (x : E3) :
    |gfun n m i x| ≤ (n : ℝ) ^ 3 := by
  unfold gfun
  rw [Finset.abs_prod]
  calc ∏ j, |Gf n m i j (x j)| ≤ ∏ _j : Fin 3, (n : ℝ) :=
        Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => Gf_bound n hn m i j _)
    _ = (n : ℝ) ^ 3 := by simp

lemma wpartial_ae3 (n : ℕ) (m : Node 3 n) (i : Fin 3) :
    wpartial i (nodal 3 n m) =ᵐ[volume.restrict Omega] gfun n m i := by
  obtain ⟨C, hC⟩ := nodal3_lip n m
  have h := weakDeriv_ae_eq (openUnitCube 3) (isOpen_cube 3) (Pi.single i 1) (nodal 3 n m) _
    (hasWeakDeriv_lip (openUnitCube 3) (nodal 3 n m) hC i)
  refine h.trans (Filter.Eventually.of_forall fun x => ?_)
  exact lineDeriv3 n m x i

lemma grad_ae (n : ℕ) (m m' : Node 3 n) :
    ∀ᵐ x ∂(volume.restrict Omega), ∀ i : Fin 3,
      wpartial i (nodal 3 n m) x = gfun n m i x ∧ wpartial i (nodal 3 n m') x = gfun n m' i x := by
  rw [ae_all_iff]
  intro i
  filter_upwards [wpartial_ae3 n m i, wpartial_ae3 n m' i] with x h1 h2
  exact ⟨h1, h2⟩

lemma stiff_entry (data : NeutronData) (n : ℕ) (m m' : Node 3 n) :
    stiffMat data n m m' = ∫ x in Omega, data.D x * ∑ i, gfun n m i x * gfun n m' i x := by
  unfold stiffMat gradDot
  refine integral_congr_ae ?_
  filter_upwards [grad_ae n m m'] with x hx
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hx i).1, (hx i).2]

lemma lap_entry3 (n : ℕ) (m m' : Node 3 n) :
    lapMat 3 n m m' = ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, gfun n m i x * gfun n m' i x := by
  unfold lapMat
  refine integral_congr_ae ?_
  filter_upwards [grad_ae n m m'] with x hx
  simp only [one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (hx i).1 (hx i).2

lemma int_wgg (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (m m' : Node 3 n) (i : Fin 3) :
    IntegrableOn (fun x => wt x * (gfun n m i x * gfun n m' i x)) Omega := by
  have hmeas : AEStronglyMeasurable (fun x => wt x * (gfun n m i x * gfun n m' i x))
      (volume.restrict Omega) :=
    hwt.mul ((gfun_meas n m i).mul (gfun_meas n m' i)).aestronglyMeasurable
  have h : IntegrableOn (fun x => wt x * (gfun n m i x * gfun n m' i x)) Set.univ
      (volume.restrict Omega) := by
    refine Measure.integrableOn_of_bounded (M := K * ((n : ℝ) ^ 3 * (n : ℝ) ^ 3)) ?_ hmeas ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact volume_Omega
    · rw [Measure.restrict_univ]
      filter_upwards [ae_restrict_mem measurableSet_Omega] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hK x hx) (mul_le_mul (gfun_bound n hn m i x) (gfun_bound n hn m' i x)
        (abs_nonneg _) (by positivity)) (by positivity)
        ((abs_nonneg _).trans (hK x hx))
  simpa [IntegrableOn, Measure.restrict_univ] using h

lemma grad_expand (n : ℕ) (wt : E3 → ℝ) (v : Node 3 n → ℝ) (x : E3) :
    wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 =
      ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
  calc wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2
      = ∑ i, ∑ m, ∑ m', v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        ring
    _ = ∑ m, ∑ i, ∑ m', v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := Finset.sum_comm
    _ = ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm

lemma quad_grad (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    ∑ m, v m * ∑ m', (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) * v m' =
      ∫ x in Omega, wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
  have hint := int_wgg wt hwt K hK n hn
  calc ∑ m, v m * ∑ m', (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) * v m'
      = ∑ m, ∑ m', ∑ i, ∫ x in Omega, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have e2 : (∫ x in Omega, wt x * ∑ i, gfun n m i x * gfun n m' i x) =
            ∑ i, ∫ x in Omega, wt x * (gfun n m i x * gfun n m' i x) := by
          simp only [Finset.mul_sum]
          exact integral_finsetSum _ fun i _ => hint m m' i
        rw [e2, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]; ring
    _ = ∫ x in Omega, ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun m' _ => ?_
            rw [integral_finsetSum]
            intro i _
            exact (hint m m' i).const_mul _
          · intro m' _
            exact integrable_finsetSum _ fun i _ => (hint m m' i).const_mul _
        · intro m _
          exact integrable_finsetSum _ fun m' _ => integrable_finsetSum _ fun i _ =>
            (hint m m' i).const_mul _
    _ = ∫ x in Omega, wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
        congr 1; ext x; rw [grad_expand]

lemma int_wS (wt : E3 → ℝ) (hwt : AEStronglyMeasurable wt (volume.restrict Omega)) (K : ℝ)
    (hK : ∀ x ∈ Omega, |wt x| ≤ K) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    IntegrableOn (fun x => wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2) Omega := by
  have hint := int_wgg wt hwt K hK n hn
  have e : (fun x => wt x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2) =
      fun x => ∑ m, ∑ m', ∑ i, v m * v m' * (wt x * (gfun n m i x * gfun n m' i x)) := by
    ext x; exact grad_expand n wt v x
  rw [e]
  exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ =>
    integrable_finsetSum _ fun i _ => (hint m m' i).const_mul _

lemma stiff_compare (data : NeutronData) (n : ℕ) (hn : 1 ≤ n) (v : Node 3 n → ℝ) :
    data.Dmin * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' ≤
        ∑ m, v m * ∑ m', stiffMat data n m m' * v m' ∧
      ∑ m, v m * ∑ m', stiffMat data n m m' * v m' ≤
        data.Dmax * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' := by
  set dmin := data.Dmin
  set dmax := data.Dmax
  have hdmin : 0 < dmin := Dmin_pos data
  have hdmax : 0 < dmax := Dmax_pos data
  have hD_meas := aesm_of_const data data.D data.D_const
  have hD_bdd : ∀ x ∈ Omega, |data.D x| ≤ dmax := by
    intro x hx
    rw [abs_of_pos (data.D_pos x (Omega_sub hx))]
    exact le_Dmax data x (Omega_sub hx)
  have h1 : AEStronglyMeasurable (fun _ : E3 => (1 : ℝ)) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have h1b : ∀ x ∈ Omega, |(fun _ : E3 => (1 : ℝ)) x| ≤ 1 := by intro x _; simp
  have hcmin : AEStronglyMeasurable (fun _ : E3 => dmin) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcmax : AEStronglyMeasurable (fun _ : E3 => dmax) (volume.restrict Omega) :=
    aestronglyMeasurable_const
  have hcminb : ∀ x ∈ Omega, |(fun _ : E3 => dmin) x| ≤ dmin := by
    intro x _; simp [abs_of_pos hdmin]
  have hcmaxb : ∀ x ∈ Omega, |(fun _ : E3 => dmax) x| ≤ dmax := by
    intro x _; simp [abs_of_pos hdmax]
  have hP : ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' =
      ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    rw [← quad_grad _ h1 1 h1b n hn v]
    simp only [lap_entry3]
  have hL : ∑ m, v m * ∑ m', stiffMat data n m m' * v m' =
      ∫ x in Omega, data.D x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    rw [← quad_grad _ hD_meas dmax hD_bdd n hn v]
    simp only [stiff_entry]
  have hconst : ∀ c : ℝ, ∫ x in Omega, (fun _ : E3 => c) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 =
      c * ∫ x in Omega, (fun _ : E3 => (1 : ℝ)) x * ∑ i, (∑ m, v m * gfun n m i x) ^ 2 := by
    intro c
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hS : ∀ x, 0 ≤ ∑ i, (∑ m, v m * gfun n m i x) ^ 2 :=
    fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rw [hP, hL, ← hconst dmin]
    exact setIntegral_mono_on (int_wS _ hcmin dmin hcminb n hn v)
      (int_wS _ hD_meas dmax hD_bdd n hn v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (Dmin_le data x (Omega_sub hx)) (hS x))
  · rw [hP, hL, ← hconst dmax]
    exact setIntegral_mono_on (int_wS _ hD_meas dmax hD_bdd n hn v)
      (int_wS _ hcmax dmax hcmaxb n hn v) measurableSet_Omega
      (fun x hx => mul_le_mul_of_nonneg_right (le_Dmax data x (Omega_sub hx)) (hS x))

lemma stiff_symm (data : NeutronData) (n : ℕ) : (stiffMat data n).IsHermitian := by
  refine herm_of_symm _ fun m m' => ?_
  unfold stiffMat gradDot
  congr 1; ext x
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma stiff_spec (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) :
    data.Dmin / 3 * (1 / (n : ℝ)) ^ 3 ≤ eigMin (stiffMat data n) ∧
      eigMax (stiffMat data n) ≤ 12 * data.Dmax * (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Nonempty (Node 3 n) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hdmin := Dmin_pos data
  have hdmax := Dmax_pos data
  obtain ⟨h1, -, -, h4⟩ := spec_bounds (stiffMat data n) (stiff_symm data n)
    (data.Dmin / 3 * (1 / (n : ℝ)) ^ 3) (12 * data.Dmax * (1 / (n : ℝ))) fun v => by
      obtain ⟨hl, hu⟩ := lap3_quad n hn v
      obtain ⟨cl, cu⟩ := stiff_compare data n (by omega) v
      constructor
      · calc data.Dmin / 3 * (1 / (n : ℝ)) ^ 3 * ∑ i, v i ^ 2
            = data.Dmin * (1 / (3 * (n : ℝ) ^ 3) * ∑ i, v i ^ 2) := by field_simp
          _ ≤ data.Dmin * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' :=
              mul_le_mul_of_nonneg_left hl hdmin.le
          _ ≤ _ := cl
      · calc ∑ m, v m * ∑ m', stiffMat data n m m' * v m'
            ≤ data.Dmax * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' := cu
          _ ≤ data.Dmax * (12 / (n : ℝ) * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left hu hdmax.le
          _ = 12 * data.Dmax * (1 / (n : ℝ)) * ∑ i, v i ^ 2 := by ring
  exact ⟨h1, h4⟩



/-! ### Invertibility of the stiffness matrix -/

lemma stiff_lower (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) (v : Node 3 n → ℝ) :
    data.Dmin / (3 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2 ≤ ∑ m, v m * ∑ m', stiffMat data n m m' * v m' := by
  obtain ⟨hl, -⟩ := lap3_quad n hn v
  obtain ⟨cl, -⟩ := stiff_compare data n (by omega) v
  have hdmin := Dmin_pos data
  calc data.Dmin / (3 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2
      = data.Dmin * (1 / (3 * (n : ℝ) ^ 3) * ∑ m, v m ^ 2) := by ring
    _ ≤ data.Dmin * ∑ m, v m * ∑ m', lapMat 3 n m m' * v m' :=
        mul_le_mul_of_nonneg_left hl hdmin.le
    _ ≤ _ := cl

lemma stiff_det (data : NeutronData) (n : ℕ) (hn : 2 ≤ n) : IsUnit (stiffMat data n).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdmin := Dmin_pos data
  have h := stiff_lower data n hn v
  have h0 : ∑ m, v m * ∑ m', stiffMat data n m m' * v m' = 0 := by
    have : ∀ m, ∑ m', stiffMat data n m m' * v m' = 0 := fun m => congrFun hLv m
    simp [this]
  rw [h0] at h
  have hs : ∑ m, v m ^ 2 = 0 := by
    have hpos : 0 < data.Dmin / (3 * (n : ℝ) ^ 3) := by positivity
    have hs0 : 0 ≤ ∑ m, v m ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    nlinarith
  apply hv
  funext m
  have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (v m)).mp hs m (Finset.mem_univ m)
  simpa using this

/-! ### The interpolation operator on the same level is the identity -/

lemma hat_node (n j k : ℕ) (hn : n ≠ 0) :
    hat n k ((j : ℝ) / n) = if j = k then 1 else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold hat
  rw [mul_div_cancel₀ _ hn']
  split_ifs with h
  · subst h; simp
  · apply max_eq_left
    have : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [abs_of_pos (by linarith)]; linarith
    linarith

/-- The grid point of the node `m0`. -/
noncomputable def nodePt (d n : ℕ) (m0 : Node d n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (((m0 i : ℕ) + 1 : ℕ) : ℝ) / n)

lemma nodal_node (d n : ℕ) (hn : n ≠ 0) (m m0 : Node d n) :
    nodal d n m (nodePt d n m0) = if m = m0 then 1 else 0 := by
  unfold nodal nodePt
  simp only [PiLp.toLp_apply]
  simp only [hat_node n _ _ hn]
  by_cases h : m = m0
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ m0 i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg]
    intro he
    apply hi
    exact Fin.ext (by omega)

lemma nodePt_mem (d L : ℕ) (m0 : Node d (2 ^ L)) : nodePt d (2 ^ L) m0 ∈ closedUnitCube d := by
  intro i
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hlt := (m0 i).isLt
  have h1 : (m0 i : ℕ) + 1 ≤ 2 ^ L := by omega
  simp only [nodePt, PiLp.toLp_apply]
  push_cast
  constructor
  · positivity
  · rw [div_le_one hpos]
    exact_mod_cast h1

lemma interp_unique (d L : ℕ) (I : Matrix (Node d (2 ^ L)) (Node d (2 ^ L)) ℝ)
    (hI : IsInterpolation d L L I) : I = 1 := by
  have hn : (2 ^ L : ℕ) ≠ 0 := by positivity
  have hfix : ∀ u : Node d (2 ^ L) → ℝ, I *ᵥ u = u := by
    intro u
    funext m0
    have h := hI u _ (nodePt_mem d L m0)
    simp only [nodal_node d _ hn, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    exact h
  ext i j
  have := congrFun (hfix (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Matrix.one_apply]

lemma interp_self (d L : ℕ) : interp d L L = 1 := by
  have hex : ∃ I, IsInterpolation d L L I := ⟨1, fun u x _ => by simp⟩
  unfold interp
  rw [dif_pos hex]
  exact interp_unique d L _ hex.choose_spec

lemma interp_id (l L : ℕ) (h : l = L) (v : Node 3 (2 ^ L) → ℝ)
    (hv : ∀ x : Node 3 (2 ^ l), ∑ a, interp 3 l L a x * v a = 0) : v = 0 := by
  subst h
  funext x
  have := hv x
  simp only [interp_self, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this

/-! ### The BPX matrix has full row rank -/

lemma bpx_entry (L : ℕ) (a : Node 3 (2 ^ L)) (b : MLIdx 3 L) :
    bpx 3 L a b = (2 : ℝ) ^ (-((((b.1 : ℕ) + 1 : ℕ) : ℝ) * (2 - (3 : ℝ)) / 2)) *
      interp 3 ((b.1 : ℕ) + 1) L a b.2 := by
  rw [bpx, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, interpRow, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (Finset.Icc 1 L) ((b.1 : ℕ) + 1)]
  rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by have := b.1.isLt; omega⟩)]
  norm_num

lemma bpxT_inj (L : ℕ) (hL : 1 ≤ L) (v : Node 3 (2 ^ L) → ℝ) (hv : (bpx 3 L)ᵀ *ᵥ v = 0) :
    v = 0 := by
  let s : Fin L := ⟨L - 1, by omega⟩
  apply interp_id ((s : ℕ) + 1) L (by simp [s]; omega) v
  intro x
  have h := congrFun hv ⟨s, x⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bpx_entry, Pi.zero_apply] at h
  have hc : (2 : ℝ) ^ (-((((s : ℕ) + 1 : ℕ) : ℝ) * (2 - (3 : ℝ)) / 2)) ≠ 0 := by positivity
  have e : ∑ a, (2 : ℝ) ^ (-((((s : ℕ) + 1 : ℕ) : ℝ) * (2 - (3 : ℝ)) / 2)) *
      interp 3 ((s : ℕ) + 1) L a x * v a =
      (2 : ℝ) ^ (-((((s : ℕ) + 1 : ℕ) : ℝ) * (2 - (3 : ℝ)) / 2)) *
        ∑ a, interp 3 ((s : ℕ) + 1) L a x * v a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e] at h
  exact (mul_eq_zero.mp h).resolve_left hc

lemma bpx_gram_det (L : ℕ) (hL : 1 ≤ L) : IsUnit (bpx 3 L * (bpx 3 L)ᵀ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  apply bpxT_inj L hL v
  rw [← Matrix.mulVec_mulVec] at hFv
  have h0 : ((bpx 3 L)ᵀ *ᵥ v) ⬝ᵥ ((bpx 3 L)ᵀ *ᵥ v) = 0 := by
    have : v ⬝ᵥ (bpx 3 L *ᵥ ((bpx 3 L)ᵀ *ᵥ v)) = 0 := by rw [hFv]; simp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
    exact this
  exact dotProduct_self_eq_zero.mp h0

/-! ### Moore–Penrose algebra -/

lemma mp_unique {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) (X Y : Matrix q p ℝ)
    (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have e1 : X = X * A * Y := by
    calc X = X * (A * X) := by rw [← Matrix.mul_assoc]; exact hX2.symm
      _ = X * (A * X)ᵀ := by rw [hX3]
      _ = X * (Xᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
      _ = X * (Xᵀ * (A * Y * A)ᵀ) := by rw [hY1]
      _ = X * ((A * X)ᵀ * (A * Y)ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * ((A * X) * (A * Y)) := by rw [hX3, hY3]
      _ = (X * A * X) * A * Y := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hX2]
  have e2 : Y = X * A * Y := by
    calc Y = (Y * A) * Y := hY2.symm
      _ = (Y * A)ᵀ * Y := by rw [hY4]
      _ = (Aᵀ * Yᵀ) * Y := by rw [Matrix.transpose_mul]
      _ = ((A * X * A)ᵀ * Yᵀ) * Y := by rw [hX1]
      _ = ((X * A)ᵀ * (Y * A)ᵀ) * Y := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((X * A) * (Y * A)) * Y := by rw [hX4, hY4]
      _ = X * A * (Y * A * Y) := by simp only [Matrix.mul_assoc]
      _ = X * A * Y := by rw [hY2]
  rw [e1, ← e2]

lemma pinv_eq {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) (X : Matrix q p ℝ)
    (h : IsMoorePenrose A X) : pinv A = X := by
  have hex : ∃ X, IsMoorePenrose A X := ⟨X, h⟩
  unfold pinv
  rw [dif_pos hex]
  exact mp_unique A _ X hex.choose_spec h

lemma main_alg {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] (F : Matrix p q ℝ)
    (L : Matrix p p ℝ) (hL : IsUnit L.det) (hP : IsUnit (F * Fᵀ).det) :
    F * pinv (Fᵀ * L * F) * Fᵀ = L⁻¹ := by
  have hPs : (F * Fᵀ)ᵀ = F * Fᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPi : ((F * Fᵀ)⁻¹)ᵀ = (F * Fᵀ)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPs]
  have hPP : ∀ M : Matrix p q ℝ, F * (Fᵀ * ((F * Fᵀ)⁻¹ * M)) = M := by
    intro M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
  have hPP2 : ∀ M : Matrix p p ℝ, F * (Fᵀ * ((F * Fᵀ)⁻¹ * M)) = M := by
    intro M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
  have hPP' : ∀ M : Matrix p q ℝ, (F * Fᵀ)⁻¹ * (F * (Fᵀ * M)) = M := by
    intro M
    rw [← Matrix.mul_assoc F, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  have hPP'2 : (F * Fᵀ)⁻¹ * (F * Fᵀ) = 1 := Matrix.nonsing_inv_mul _ hP
  have hLL : ∀ M : Matrix p q ℝ, L * (L⁻¹ * M) = M := by
    intro M; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.one_mul]
  have hLL' : ∀ M : Matrix p q ℝ, L⁻¹ * (L * M) = M := by
    intro M; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL, Matrix.one_mul]
  set X := Fᵀ * ((F * Fᵀ)⁻¹ * (L⁻¹ * ((F * Fᵀ)⁻¹ * F))) with hX
  have hAX : Fᵀ * L * F * X = Fᵀ * ((F * Fᵀ)⁻¹ * F) := by
    simp only [hX, Matrix.mul_assoc, hPP, hLL]
  have hXA : X * (Fᵀ * L * F) = Fᵀ * ((F * Fᵀ)⁻¹ * F) := by
    simp only [hX, Matrix.mul_assoc, hPP', hLL']
  have hsym : (Fᵀ * ((F * Fᵀ)⁻¹ * F))ᵀ = Fᵀ * ((F * Fᵀ)⁻¹ * F) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPi, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hMP : IsMoorePenrose (Fᵀ * L * F) X := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAX]; simp only [Matrix.mul_assoc, hPP']
    · rw [hXA]
      simp only [hX, Matrix.mul_assoc, hPP]
    · rw [hAX, hsym]
    · rw [hXA, hsym]
  rw [pinv_eq _ X hMP]
  simp only [hX, Matrix.mul_assoc, hPP2]
  rw [hPP'2, Matrix.mul_one]

end T9Aux

open T9Aux in
/-- **Theorem 9** (arXiv:2604.05098v2, p. 28). `F (Fᵀ L F)⁺ Fᵀ = L⁻¹` for the stiffness matrix
`L` at mesh size `2^{-L_v}` and the modified BPX preconditioner `F = F^3_{L_v}`. -/
theorem solution (data : NeutronData) (Lv : ℕ) (hLv : 1 ≤ Lv) :
    bpx 3 Lv * pinv ((bpx 3 Lv)ᵀ * stiffMat data (2 ^ Lv) * bpx 3 Lv) * (bpx 3 Lv)ᵀ =
      (stiffMat data (2 ^ Lv))⁻¹ := by
  have hn : 2 ≤ 2 ^ Lv := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Lv := Nat.pow_le_pow_right (by norm_num) hLv
  exact main_alg _ _ (stiff_det data _ hn) (bpx_gram_det Lv hLv)
