-- Prove2me | solution 1 for NMAffExt.LBP.theorem_4_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:13:19.54418+00:00
-- url     : https://prove2.me/submissions/84cc72f9-bec5-4223-9a23-496b9e37093a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_90.hex_ef.Def_NMAffExt_LBP_Basic
import Definitions.hex_cf.hex_73.Def_NMAffExt_LBP_Program
import Definitions.hex_b9.hex_f9.Def_NMAffExt_LBP_SectionDecorrelation
import Theorems.hex_2e.hex_b6.Thm_NMAffExt_LBP_lemma_4_6
import Theorems.hex_e6.hex_37.Thm_NMAffExt_LBP_lemma_4_7

set_option autoImplicit false

namespace T48Lib
open NMAffExt.LBP Matrix

lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  have key : ∀ x y : ZMod 2, (x + y = 0 ↔ (x = 0 ↔ y = 0)) := by decide
  unfold sgn
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [if_pos ((key x y).2 (by tauto)), if_pos hx, if_pos hy]; norm_num
  · rw [if_neg (fun h => hy (((key x y).1 h).1 hx)), if_pos hx, if_neg hy]; norm_num
  · rw [if_neg (fun h => hx (((key x y).1 h).2 hy)), if_neg hx, if_pos hy]; norm_num
  · rw [if_pos ((key x y).2 (by tauto)), if_neg hx, if_neg hy]; norm_num

lemma abs_sgn (z : ZMod 2) : |sgn z| = 1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_sq (z : ZMod 2) : sgn z * sgn z = 1 := by
  unfold sgn; split_ifs <;> simp

lemma card_vec (d : ℕ) : (Fintype.card (Fin d → ZMod 2) : ℝ) = 2 ^ d := by
  simp [ZMod.card]

/-- The per-cut-node estimate (Cauchy–Schwarz + section decorrelation). -/
lemma term_bound (n k : ℕ) (hkn : k < n) (δ : ℝ) (f : (Fin n → ZMod 2) → ZMod 2)
    (hf : HasSectionDecorrelation k δ f) (Q : Matrix (Fin k) (Fin n) (ZMod 2))
    (σ : (Fin (n - k) → ZMod 2) → (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (hσ : ∀ b, QuadExt.Main.IsAffineMap (σ b) ∧ ∀ a, Q *ᵥ σ b a = a)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (Set.range (σ b)) (Set.range (σ b')))
    (Pv : (Fin (n - k) → ZMod 2) → ZMod 2) (A : Finset (Fin k → ZMod 2)) :
    0 ≤ δ ∧
    (∑ a ∈ A, ∑ b, sgn (f (σ b a) + Pv b)) ^ 2
      ≤ A.card * (2 ^ k * (2 ^ (n - k) + (2 ^ (n - k)) ^ 2 * δ)) := by
  classical
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Q)) = k := by
    have : LinearMap.range (Matrix.mulVecLin Q) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro a; exact ⟨σ 0 a, by rw [Matrix.mulVecLin_apply]; exact (hσ 0).2 a⟩
    rw [this, finrank_top, Module.finrank_fin_fun]
  -- the pairwise correlation bound
  have hpair : ∀ b b', b ≠ b' →
      |∑ a : Fin k → ZMod 2, sgn (f (σ b a)) * sgn (f (σ b' a))| ≤ 2 ^ k * δ := by
    intro b b' hbb
    have h := hf (Matrix.mulVecLin Q) hrank (σ b) (σ b') (hσ b).1 (hσ b').1
      (fun a => by rw [Matrix.mulVecLin_apply]; exact (hσ b).2 a)
      (fun a => by rw [Matrix.mulVecLin_apply]; exact (hσ b').2 a) (hdisj b b' hbb)
    unfold avg at h
    rw [card_vec, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k),
      div_le_iff₀ (by positivity)] at h
    simp only [sgn_add] at h
    linarith
  have hδ : 0 ≤ δ := by
    have hne : (0 : Fin (n - k) → ZMod 2) ≠ fun _ => 1 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    have := hpair _ _ hne
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith [abs_nonneg (∑ a : Fin k → ZMod 2, sgn (f (σ 0 a)) * sgn (f (σ (fun _ => 1) a)))]
  refine ⟨hδ, ?_⟩
  set S : (Fin k → ZMod 2) → ℝ := fun a => ∑ b, sgn (Pv b) * sgn (f (σ b a)) with hS
  have hT : ∑ a ∈ A, ∑ b, sgn (f (σ b a) + Pv b) = ∑ a ∈ A, S a := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [sgn_add, mul_comm]
  rw [hT]
  have h1 : (∑ a ∈ A, S a) ^ 2 ≤ A.card * ∑ a ∈ A, S a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) S
    simpa using this
  have h2 : ∑ a ∈ A, S a ^ 2 ≤ ∑ a, S a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => sq_nonneg _)
  have h3 : ∑ a, S a ^ 2 ≤ 2 ^ k * (2 ^ (n - k) + (2 ^ (n - k)) ^ 2 * δ) := by
    have hexp : ∑ a, S a ^ 2 = ∑ b, ∑ b', sgn (Pv b) * sgn (Pv b') *
        ∑ a, sgn (f (σ b a)) * sgn (f (σ b' a)) := by
      rw [show ∑ a, S a ^ 2 = ∑ a, ∑ b, ∑ b', (sgn (Pv b) * sgn (f (σ b a))) *
          (sgn (Pv b') * sgn (f (σ b' a))) from by simp only [hS, sq, Finset.sum_mul_sum]]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a _ => ?_))
      ring
    rw [hexp]
    have hterm : ∀ b b', sgn (Pv b) * sgn (Pv b') *
        ∑ a, sgn (f (σ b a)) * sgn (f (σ b' a))
        ≤ (if b = b' then (2 : ℝ) ^ k else 0) + 2 ^ k * δ := by
      intro b b'
      by_cases hb : b = b'
      · subst hb
        simp only [if_true, sgn_sq, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          card_vec, mul_one]
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ k) hδ]
      · rw [if_neg hb, zero_add]
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
        exact hpair b b' hb
    calc ∑ b, ∑ b', sgn (Pv b) * sgn (Pv b') * ∑ a, sgn (f (σ b a)) * sgn (f (σ b' a))
        ≤ ∑ b : Fin (n - k) → ZMod 2, ∑ b' : Fin (n - k) → ZMod 2,
            ((if b = b' then (2 : ℝ) ^ k else 0) + 2 ^ k * δ) :=
          Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun b' _ => hterm b b'))
      _ = 2 ^ k * (2 ^ (n - k) + (2 ^ (n - k)) ^ 2 * δ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec]
          ring
  have hA0 : (0 : ℝ) ≤ A.card := by positivity
  calc (∑ a ∈ A, S a) ^ 2 ≤ A.card * ∑ a ∈ A, S a ^ 2 := h1
    _ ≤ A.card * (2 ^ k * (2 ^ (n - k) + (2 ^ (n - k)) ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hA0

end T48Lib

open NMAffExt.LBP T48Lib Matrix in
theorem solution (n k : ℕ) (δ : ℝ) (f : (Fin n → ZMod 2) → ZMod 2)
    (hk : 1 ≤ k) (hkn : k < n) (hf : HasSectionDecorrelation k δ f)
    (s : ℕ) (P : Program n s) (hP : P.IsWeaklyReadOnce) :
    corr f P.eval ≤ Real.sqrt (2 * s * (δ + (2 : ℝ) ^ (-((n : ℤ) - k)))) := by
  classical
  obtain ⟨C, hC⟩ := lemma_4_6
  obtain ⟨s', P', hWRO, hFull, hEval, _, V, W, hVcard, hUniq, hW, hA⟩ := hC n s k P hP hk hkn
  -- bases of the cut spans
  have hbasis : ∀ v, ∃ Qv : Matrix (Fin k) (Fin n) (ZMod 2), v ∈ V → RowsBasis Qv (W v) := by
    intro v
    by_cases hv : v ∈ V
    · let B := Module.finBasisOfFinrankEq (ZMod 2) (W v) (hW v hv).1
      refine ⟨fun i => (B i : Fin n → ZMod 2), fun _ => ⟨?_, ?_⟩⟩
      · exact B.linearIndependent.map' (W v).subtype (Submodule.ker_subtype _)
      · have : Set.range (fun i => (B i : Fin n → ZMod 2)) = (W v).subtype '' Set.range B := by
          rw [← Set.range_comp]; rfl
        rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
    · exact ⟨0, fun h => absurd h hv⟩
  choose Qm hQb using hbasis
  obtain ⟨A, hReach, _, hSum⟩ := hA Qm (fun v hv => hQb v hv)
  -- the affine sections at each cut node
  have h47 : ∀ v, ∃ σ : (Fin (n - k) → ZMod 2) → (Fin k → ZMod 2) → (Fin n → ZMod 2),
      ∃ Pv : (Fin (n - k) → ZMod 2) → ZMod 2, v ∈ V →
      ((∀ b, QuadExt.Main.IsAffineMap (σ b) ∧ ∀ a, Qm v *ᵥ σ b a = a) ∧
      (∀ b b', b ≠ b' → Disjoint (Set.range (σ b)) (Set.range (σ b'))) ∧
      Function.Bijective (fun p : (Fin k → ZMod 2) × (Fin (n - k) → ZMod 2) => σ p.2 p.1) ∧
      (∀ a b, P'.evalFrom v (σ b a) = Pv b) ∧
      (∀ x, P'.Reaches x v → P'.evalFrom v x = P'.eval x)) := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨σ, h1, h2, _, h4, Pv, h5, h6⟩ :=
        lemma_4_7 n k s' P' hWRO hFull hk hkn v (W v) (hW v hv).1 (hW v hv).2 (Qm v) (hQb v hv)
      exact ⟨σ, Pv, fun _ => ⟨h1, h2, h4, h5, h6⟩⟩
    · exact ⟨fun _ _ => 0, fun _ => 0, fun h => absurd h hv⟩
  choose σ Pv hσ using h47
  have hnk : 2 ^ n = (2 : ℝ) ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
  let h : (Fin n → ZMod 2) → ℝ := fun x => sgn (f x + P.eval x)
  let T : Fin s' → ℝ := fun v => ∑ a ∈ A v, ∑ b, sgn (f (σ v b a) + Pv v b)
  -- decomposition of the sum along the cut
  have hdecomp : ∑ x, h x = ∑ v ∈ V, T v := by
    have e1 : ∀ x, h x = ∑ v ∈ V, if P'.Reaches x v then h x else 0 := by
      intro x
      obtain ⟨v0, ⟨hv0, hr0⟩, hu⟩ := hUniq x
      rw [Finset.sum_eq_single v0]
      · rw [if_pos hr0]
      · intro v hv hne; rw [if_neg]; intro hr; exact hne (hu v ⟨hv, hr⟩)
      · intro h'; exact absurd hv0 h'
    rw [Finset.sum_congr rfl (fun x _ => e1 x), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    obtain ⟨hs1, _, hbij, hev, hev2⟩ := hσ v hv
    rw [← Fintype.sum_bijective _ hbij (fun p => if P'.Reaches (σ v p.2 p.1) v
        then h (σ v p.2 p.1) else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    show _ = ∑ a ∈ A v, _
    rw [← Finset.univ_inter (A v), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : a ∈ A v
    · rw [if_pos ha]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hr : P'.Reaches (σ v b a) v := by
        rw [hReach v hv, (hs1 b).2 a]; exact ha
      rw [if_pos hr]
      show sgn (f _ + P.eval _) = _
      rw [← hEval, ← hev2 _ hr, hev a b]
    · rw [if_neg ha]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hr : ¬ P'.Reaches (σ v b a) v := by
        rw [hReach v hv, (hs1 b).2 a]; exact ha
      rw [if_neg hr]
  -- per-node estimates
  have hδ : 0 ≤ δ := by
    obtain ⟨v0, ⟨hv0, _⟩, _⟩ := hUniq 0
    obtain ⟨hs1, hs2, _⟩ := hσ v0 hv0
    exact (term_bound n k hkn δ f hf (Qm v0) (σ v0) hs1 hs2 (Pv v0) (A v0)).1
  set X : ℝ := δ + (2 : ℝ) ^ (-((n : ℤ) - k)) with hX
  have hXeq : X = δ + ((2 : ℝ) ^ (n - k))⁻¹ := by
    rw [hX]; congr 1
    rw [show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
  have hX0 : 0 ≤ X := by rw [hXeq]; positivity
  let t : Fin s' → ℝ := fun v => |T v| / 2 ^ n
  have ht : ∀ v ∈ V, t v ^ 2 ≤ ((A v).card / 2 ^ k) * X := by
    intro v hv
    obtain ⟨hs1, hs2, _⟩ := hσ v hv
    have hb := (term_bound n k hkn δ f hf (Qm v) (σ v) hs1 hs2 (Pv v) (A v)).2
    show (|T v| / 2 ^ n) ^ 2 ≤ _
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity), hXeq, hnk]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h2d : (0 : ℝ) < 2 ^ (n - k) := by positivity
    calc T v ^ 2 ≤ (A v).card * (2 ^ k * (2 ^ (n - k) + (2 ^ (n - k)) ^ 2 * δ)) := hb
      _ = (A v).card / 2 ^ k * (δ + (2 ^ (n - k))⁻¹) * (2 ^ k * 2 ^ (n - k)) ^ 2 := by
          field_simp; ring
  have hcorr : corr f P.eval ≤ ∑ v ∈ V, t v := by
    unfold corr avg
    rw [card_vec]
    show |(∑ x, h x) / 2 ^ n| ≤ _
    rw [hdecomp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n), div_le_iff₀ (by positivity),
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    show |T v| = |T v| / 2 ^ n * 2 ^ n
    field_simp
  have hsq : (∑ v ∈ V, t v) ^ 2 ≤ 2 * s * X := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) t
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum : ∑ v ∈ V, t v ^ 2 ≤ X := by
      calc ∑ v ∈ V, t v ^ 2 ≤ ∑ v ∈ V, ((A v).card / 2 ^ k) * X := Finset.sum_le_sum ht
        _ = X := by rw [← Finset.sum_mul, hSum, one_mul]
    have hV : (V.card : ℝ) ≤ 2 * s := by exact_mod_cast hVcard
    calc (∑ v ∈ V, t v) ^ 2 ≤ V.card * ∑ v ∈ V, t v ^ 2 := hcs
      _ ≤ V.card * X := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2 * s * X := mul_le_mul_of_nonneg_right hV hX0
  have hnn : 0 ≤ ∑ v ∈ V, t v := Finset.sum_nonneg (fun v _ => by positivity)
  calc corr f P.eval ≤ ∑ v ∈ V, t v := hcorr
    _ ≤ Real.sqrt (2 * s * X) := Real.le_sqrt_of_sq_le hsq
