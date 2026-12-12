-- Prove2me | solution 1 for MindUploadOpen.DirectionalGluing.all_component_supports_glue_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T14:34:55.923297+00:00
-- url     : https://prove2.me/submissions/cd4227fd-f7e0-423f-874e-c2b23fe01c8e

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

open MindUploadOpen.DirectionalGluing


open Filter Topology Set
open scoped BigOperators Matrix

private theorem positive_solution_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (y x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (he : A *ᵥ x = y)
    (hboundary : ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → A *ᵥ z = y → ∀ i, 0 < z i) :
    A.det ≠ 0 := by
  classical
  intro hd
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hd
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  obtain ⟨v, hv, i, hvi⟩ : ∃ v : ι → ℝ, A *ᵥ v = 0 ∧ ∃ i, v i < 0 := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨v, hv, i, h⟩
    · exact ⟨-v, by rw [Matrix.mulVec_neg, hv, neg_zero], i, by simpa using neg_lt_zero.mpr h⟩
  let T := Finset.univ.filter (fun i => v i < 0)
  let R := T.image (fun i => x i / (-v i))
  have hR : R.Nonempty := ⟨x i / (-v i), Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, rfl⟩⟩
  let τ := R.min' hR
  have hτm : τ ∈ R := Finset.min'_mem R hR
  obtain ⟨j, hj, hτj⟩ := Finset.mem_image.mp hτm
  have hvj := (Finset.mem_filter.mp hj).2
  have hτ : 0 ≤ τ := by rw [← hτj]; exact (div_pos (hx j) (neg_pos.mpr hvj)).le
  let z : ι → ℝ := x + τ • v
  have hz : ∀ i, 0 ≤ z i := by
    intro k
    change 0 ≤ x k + τ * v k
    by_cases hkv : v k < 0
    · have hm : τ ≤ x k / (-v k) := Finset.min'_le R _
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkv⟩, rfl⟩)
      have hn := (le_div_iff₀ (neg_pos.mpr hkv)).mp hm
      linarith
    · exact add_nonneg (hx k).le (mul_nonneg hτ (le_of_not_gt hkv))
  have hze : A *ᵥ z = y := by
    simp [z, Matrix.mulVec_add, Matrix.mulVec_smul, he, hv]
  have hjzero : z j = 0 := by
    change x j + τ * v j = 0
    have heq : τ * (-v j) = x j := (eq_div_iff (ne_of_gt (neg_pos.mpr hvj))).mp hτj.symm
    linarith
  exact (ne_of_gt (hboundary z hz hze j)) hjzero

theorem positive_matrix_continuation {ι : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι]
    (A : unitInterval → Matrix ι ι ℝ) (hA : Continuous A)
    (θ c : ℝ) (hc : 0 < c) (hle : ∀ t i j, c ≤ A t i j)
    (hboundary : ∀ (t : unitInterval) (x : ι → ℝ),
      (∀ i, 0 ≤ x i) → A t *ᵥ x = (fun _ => θ) → ∀ i, 0 < x i)
    (hstart : ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ A 0 *ᵥ x = (fun _ => θ)) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A 1 *ᵥ x = (fun _ => θ) := by
  classical
  let y : ι → ℝ := fun _ => θ
  let K := Set.pi (Set.univ : Set ι) (fun _ => Set.Icc 0 (θ / c))
  let S : Set unitInterval := {t | ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ A t *ᵥ x = y}
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let F : Set (unitInterval × (ι → ℝ)) := {p | A p.1 *ᵥ p.2 = y}
  have hF : IsClosed F := by
    apply isClosed_eq _ continuous_const
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    apply continuous_finsetSum
    intro j _
    exact ((hA.matrix_elem i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  have hS : S = Prod.fst '' (F ∩ (Set.univ ×ˢ K)) := by
    ext t
    constructor
    · rintro ⟨x, hxn, hxe⟩
      refine ⟨(t, x), ⟨hxe, Set.mem_univ t, ?_⟩, rfl⟩
      intro i _
      refine ⟨hxn i, (le_div_iff₀ hc).mpr ?_⟩
      have hr : ∑ j : ι, A t i j * x j = θ := congrFun hxe i
      calc
        x i * c ≤ A t i i * x i := by rw [mul_comm (x i) c]; exact mul_le_mul_of_nonneg_right (hle t i i) (hxn i)
        _ ≤ ∑ j : ι, A t i j * x j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hc.le.trans (hle t i j)) (hxn j)) (Finset.mem_univ i)
        _ = θ := hr
    · rintro ⟨⟨s, x⟩, ⟨hf, _, hk⟩, rfl⟩
      exact ⟨x, fun i => (hk i (Set.mem_univ i)).1, hf⟩
  have hclosed : IsClosed S := by
    rw [hS]
    exact (((isCompact_univ.prod hK).inter_left hF).image continuous_fst).isClosed
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨x, hx, hxe⟩ := ht
    have hxp := hboundary t x hx hxe
    have hdet := positive_solution_det (A t) y x hxp hxe (hboundary t)
    let z (s : unitInterval) : ι → ℝ := (A s)⁻¹ *ᵥ y
    have hzAt : ContinuousAt z t := by
      have hu : ContinuousAt (fun s => (A s)⁻¹) t :=
        (continuousAt_matrix_inv (A t) (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hA.continuousAt
      apply continuousAt_pi.mpr
      intro i
      simp only [z, Matrix.mulVec, dotProduct]
      change Tendsto _ _ _
      apply tendsto_finsetSum
      intro j _
      exact ((((continuous_apply j).continuousAt).comp ((continuous_apply i).continuousAt.comp hu))).mul continuousAt_const
    have hunit : IsUnit (A t).det := isUnit_iff_ne_zero.mpr hdet
    have hzt : z t = x := by
      dsimp [z]
      rw [← hxe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hpos : ∀ᶠ s in 𝓝 t, ∀ i, 0 < z s i := by
      rw [Filter.eventually_all]
      intro i
      have hi : 0 < z t i := hzt.symm ▸ hxp i
      have hh : ContinuousAt (fun s => z s i) t :=
        (continuous_apply i).continuousAt.comp hzAt
      exact continuousAt_const.eventually_lt hh hi
    have he : ∀ᶠ s in 𝓝 t, (A s).det ≠ 0 :=
      hA.matrix_det.continuousAt.eventually_ne hdet
    filter_upwards [hpos, he] with s hs hd
    refine ⟨z s, fun i => (hs i).le, ?_⟩
    show A s *ᵥ ((A s)⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have hall : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hstart⟩
  have h1 : (1 : unitInterval) ∈ S := hall.symm ▸ Set.mem_univ _
  obtain ⟨x, hx, he⟩ := h1
  exact ⟨x, hboundary 1 x hx he, he⟩



private theorem nextComponent_injective {N : ℕ} :
    Function.Injective (@nextComponent N) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  have h := congrArg Fin.val hab
  change (a.val + 1) % (N + 1) = (b.val + 1) % (N + 1) at h
  apply Fin.ext
  by_cases ha' : a.val + 1 < N + 1
  · rw [Nat.mod_eq_of_lt ha'] at h
    by_cases hb' : b.val + 1 < N + 1
    · rw [Nat.mod_eq_of_lt hb'] at h
      omega
    · have he : b.val + 1 = N + 1 := by omega
      rw [he, Nat.mod_self] at h
      omega
  · have he : a.val + 1 = N + 1 := by omega
    rw [he, Nat.mod_self] at h
    by_cases hb' : b.val + 1 < N + 1
    · rw [Nat.mod_eq_of_lt hb'] at h
      omega
    · omega

private theorem follows_empty {N : ℕ} (Q : Fin (N + 1) → Prop)
    [DecidablePred Q] (a b : Fin (N + 1)) (ha : ¬ Q a) (hb : Q b) :
    ∃ p, ¬ Q p ∧ Q (nextComponent p) := by
  let walk (t : ℕ) : Fin (N + 1) :=
    ⟨(a.val + t) % (N + 1), Nat.mod_lt _ (Nat.zero_lt_succ N)⟩
  have hzero : walk 0 = a := by
    apply Fin.ext
    change (a.val + 0) % (N + 1) = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  have hstep (t : ℕ) : nextComponent (walk t) = walk (t + 1) := by
    apply Fin.ext
    change ((a.val + t) % (N + 1) + 1) % (N + 1) =
      (a.val + (t + 1)) % (N + 1)
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hex : ∃ t, Q (walk t) := by
    let t := b.val + (N + 1) - a.val
    have hsum : a.val + t = b.val + (N + 1) := by
      dsimp [t]
      have h := a.isLt
      omega
    have ht : walk t = b := by
      apply Fin.ext
      change (a.val + t) % (N + 1) = b.val
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    exact ⟨t, ht ▸ hb⟩
  have hmin := Nat.find_spec hex
  cases ht : Nat.find hex with
  | zero =>
      rw [ht, hzero] at hmin
      exact (ha hmin).elim
  | succ t =>
      have hp : ¬ Q (walk t) := Nat.find_min hex (by omega)
      rw [ht] at hmin
      exact ⟨walk t, hp, hstep t ▸ hmin⟩

private structure CycleRows {N : ℕ} (R : ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop where
  forward : ∀ i, M (nextComponent i) i < M i i
  backward : ∀ i, M (nextComponent i) (nextComponent i) ≤ M i (nextComponent i)
  outside : ∀ i j, j ≠ i → j ≠ nextComponent i → nextComponent j ≠ i → M i j = R
  upper : ∀ i j, M i j ≤ R

private theorem cycle_rows_solve {N : ℕ} (R c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hM : CycleRows R M) (hlower : ∀ i j, c ≤ M i j) :
    ∃ x : Fin (N + 1) → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = (fun _ => θ) := by
  classical
  let s := @nextComponent N
  let ι := Fin (N + 1)
  have hi : Function.Injective s := nextComponent_injective
  have hs : Function.Surjective s := Finite.surjective_of_injective hi
  have hfixed (i : ι) : s i ≠ i := by
    intro e
    have h := hM.forward i
    change M (s i) i < M i i at h
    rw [e] at h
    exact (lt_irrefl _ h)
  have htwo (i : ι) : s (s i) ≠ i := by
    intro e
    have h := hM.backward (s i)
    change M (s (s i)) (s (s i)) ≤ M (s i) (s (s i)) at h
    rw [e] at h
    exact (not_lt_of_ge h) (hM.forward i)
  have hR : 0 < R := hc.trans_le ((hlower 0 0).trans (hM.upper 0 0))
  let L : Matrix ι ι ℝ := fun i j => R - if s j = i then R / 2 else 0
  have hL : CycleRows R L := by
    constructor
    · intro i
      change R - (if s i = s i then R / 2 else 0) < R - if s i = i then R / 2 else 0
      simp [hfixed i]
      linarith
    · intro i
      change R - (if s (s i) = s i then R / 2 else 0) ≤ R - if s (s i) = i then R / 2 else 0
      simp [hfixed (s i), htwo i]
    · intro i j _ _ h
      change R - (if s j = i then R / 2 else 0) = R
      change s j ≠ i at h
      simp [h]
    · intro i j
      change R - (if s j = i then R / 2 else 0) ≤ R
      split <;> linarith
  let A (t : unitInterval) : Matrix ι ι ℝ := fun i j =>
    (1 - (t : ℝ)) * L i j + (t : ℝ) * M i j
  have hA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : unitInterval =>
      (1 - (t : ℝ)) * L i j + (t : ℝ) * M i j)
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hAt (t : unitInterval) : CycleRows R (A t) := by
    have ht := t.property
    have ht0 : 0 ≤ (t : ℝ) := ht.1
    have ht1 : (t : ℝ) ≤ 1 := ht.2
    constructor
    · intro i
      have h1 := hL.forward i
      have h2 := hM.forward i
      change (1 - (t : ℝ)) * L (s i) i + (t : ℝ) * M (s i) i <
        (1 - (t : ℝ)) * L i i + (t : ℝ) * M i i
      by_cases ht' : (t : ℝ) = 0
      · simpa [ht'] using h1
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht1))
          (mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht0 (Ne.symm ht')))
    · intro i
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hL.backward i) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left (hM.backward i) ht0)
    · intro i j h₁ h₂ h₃
      change (1 - (t : ℝ)) * L i j + (t : ℝ) * M i j = R
      rw [hL.outside i j h₁ h₂ h₃, hM.outside i j h₁ h₂ h₃]
      ring
    · intro i j
      change (1 - (t : ℝ)) * L i j + (t : ℝ) * M i j ≤ R
      calc
        _ ≤ (1 - (t : ℝ)) * R + (t : ℝ) * R := add_le_add
          (mul_le_mul_of_nonneg_left (hL.upper i j) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (hM.upper i j) ht0)
        _ = R := by ring
  have hAlower (t : unitInterval) (i j : ι) : min c (R / 2) ≤ A t i j := by
    let b := min c (R / 2)
    have hbL : b ≤ L i j := by
      refine (min_le_right _ _).trans ?_
      change R / 2 ≤ R - if s j = i then R / 2 else 0
      split <;> linarith
    have hbM : b ≤ M i j := (min_le_left _ _).trans (hlower i j)
    have ht := t.property
    calc
      b = (1 - (t : ℝ)) * b + (t : ℝ) * b := by ring
      _ ≤ A t i j := add_le_add
        (mul_le_mul_of_nonneg_left hbL (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hbM ht.1)
  have hboundary (t : unitInterval) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
      (he : A t *ᵥ x = fun _ => θ) : ∀ i, 0 < x i := by
    have hn : ∃ b, 0 < x b := by
      by_contra! h
      have hx0 : x = 0 := funext fun i => le_antisymm (h i) (hx i)
      have e := congrFun he (0 : ι)
      rw [hx0, Matrix.mulVec_zero] at e
      exact (ne_of_gt hθ) e.symm
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := hn
    obtain ⟨p, hp, hpn⟩ := follows_empty (fun i => 0 < x i) a b ha hb
    let i := s p
    have hp0 : x p = 0 := le_antisymm (le_of_not_gt hp) (hx p)
    have hp_lt : 0 < x i := hpn
    have hg := hAt t
    have hcomp (j : ι) : A t (s i) j * x j ≤ A t i j * x j := by
      by_cases hj : j = i
      · subst j
        exact mul_le_mul_of_nonneg_right (hg.forward i).le (hx i)
      by_cases hj' : j = s i
      · subst j
        exact mul_le_mul_of_nonneg_right (hg.backward i) (hx (s i))
      by_cases heq : s j = i
      · have hjp : j = p := hi heq
        rw [hjp, hp0, mul_zero, mul_zero]
      · rw [hg.outside i j hj hj' heq]
        exact mul_le_mul_of_nonneg_right (hg.upper (s i) j) (hx j)
    have hless : (A t *ᵥ x) (s i) < (A t *ᵥ x) i := by
      change (∑ j : ι, A t (s i) j * x j) < ∑ j : ι, A t i j * x j
      exact Finset.sum_lt_sum (fun j _ => hcomp j)
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right (hg.forward i) hp_lt⟩
    rw [he] at hless
    exact (lt_irrefl θ) hless
  let k := (Fintype.card ι : ℝ) * R - R / 2
  have hk (i : ι) : ∑ j : ι, L i j = k := by
    obtain ⟨j₀, hj₀⟩ := hs i
    have hu : (∑ j : ι, if s j = i then R / 2 else 0) = R / 2 := by
      rw [Finset.sum_eq_single j₀ (fun j _ hj => if_neg (fun h => hj (hi (h.trans hj₀.symm))))
        (fun h => (h (Finset.mem_univ j₀)).elim), if_pos hj₀]
    change (∑ j : ι, (R - (if s j = i then R / 2 else 0))) = k
    rw [Finset.sum_sub_distrib, hu]
    simp [k, nsmul_eq_mul]
  have hkpos : 0 < k := by
    rw [← hk (0 : ι)]
    exact Finset.sum_pos (fun j _ => by
      change 0 < R - if s j = (0 : ι) then R / 2 else 0
      split <;> linarith) Finset.univ_nonempty
  have hstart : ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ A 0 *ᵥ x = (fun _ => θ) := by
    refine ⟨fun _ => θ / k, fun _ => (div_pos hθ hkpos).le, ?_⟩
    ext i
    change (∑ j : ι, A 0 i j * (θ / k)) = θ
    rw [← Finset.sum_mul]
    have h0 (j : ι) : A 0 i j = L i j := by simp [A]
    simp_rw [h0]
    rw [hk i]
    calc
      k * (θ / k) = θ / k * k := mul_comm _ _
      _ = θ := div_mul_cancel₀ θ hkpos.ne'
  obtain ⟨x, hx, he⟩ := positive_matrix_continuation A hA θ _ (lt_min hc (by linarith)) hAlower hboundary hstart
  have h1 : A 1 = M := by
    ext i j
    simp [A]
  rw [h1] at he
  exact ⟨x, hx, he⟩

open MindUploadOpen.CTLNGrowth

private theorem dominates_rows {n : ℕ} (B : NonEdgeMatrix n) (ε δ : ℝ)
    (he : 0 < ε) (hd : 0 < δ) (T : Finset (Fin n)) (j k : Fin n)
    (hj : j ∈ T) (hdom : GraphicalDominates B T k j) :
    systemMatrix B ε δ k j < systemMatrix B ε δ j j ∧
      ∀ u ∈ T, systemMatrix B ε δ k u ≤ systemMatrix B ε δ j u := by
  obtain ⟨_, harrow, hjk, hkj⟩ := hdom
  have ejk := hjk hj
  have hjne : j ≠ k := ejk.1
  have hs : systemMatrix B ε δ k j < systemMatrix B ε δ j j := by
    simp [systemMatrix, hjne.symm, ejk.2, he]
  refine ⟨hs, fun u hu => ?_⟩
  by_cases huj : u = j
  · subst u
    exact hs.le
  by_cases huk : u = k
  · subst u
    have ht : B j k = true := by
      cases hb : B j k with
      | false => exact (hkj hu ⟨huj, hb⟩).elim
      | true => rfl
    simpa [systemMatrix, Ne.symm huj, ht] using hd.le
  · cases hju : B j u with
    | false =>
        have hku := (harrow u hu huj huk ⟨huj, hju⟩).2
        simp [systemMatrix, Ne.symm huj, Ne.symm huk, hju, hku]
    | true =>
        cases hku : B k u with
        | true => simp [systemMatrix, Ne.symm huj, Ne.symm huk, hju, hku]
        | false =>
            simp only [systemMatrix, Ne.symm huj, Ne.symm huk, hju, hku,
              if_false, if_true, Bool.false_eq_true]
            linarith

set_option linter.unusedVariables false in
theorem solution
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hcycle : DirectionalCycle B P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n))
    (hcomponents : ∀ i, FixedSupportIn B ε δ θ (P i) (σ ∩ P i)) :
    FixedSupportIn B ε δ θ Finset.univ σ := by
  classical
  let A := systemMatrix B ε δ
  let R := 1 + δ
  let c := 1 - ε
  let ι := Fin (N + 1)
  let τ (i : ι) := σ ∩ P i
  let s := @nextComponent N
  obtain ⟨hp, hdir, hlocal⟩ := hcycle
  choose part hpart using hp.2
  have hunique {i j : ι} {u : Fin n} (hi : u ∈ P i) (hj : u ∈ P j) : i = j :=
    ((hpart u).2 i hi).trans ((hpart u).2 j hj).symm
  choose rep hrep using hp.1
  choose x hx0 hxpos hxact hxlow using fun i => (hcomponents i).2
  have hτn (i : ι) : (τ i).Nonempty := by
    by_contra! he
    have hv := hxlow i (rep i) (hrep i) (by simpa [τ] using (show rep i ∉ τ i by simp [he]))
    change θ ≤ ∑ u ∈ τ i, A (rep i) u * x i u at hv
    simp [he] at hv
    linarith
  have hc : 0 < c := by
    have hd := hlegal.2.1
    have hh : ε < 1 := hlegal.2.2.trans ((div_lt_iff₀ (by linarith)).2 (by linarith))
    dsimp [c]
    linarith
  have hA (v u : Fin n) : c ≤ A v u ∧ A v u ≤ R := by
    dsimp [A, c, R]
    unfold systemMatrix
    obtain ⟨he, hd, _⟩ := hlegal
    split
    · constructor <;> linarith
    · split <;> constructor <;> linarith
  let m (i : ι) := ∑ u ∈ τ i, x i u
  have hm (i : ι) : 0 < m i := Finset.sum_pos (fun u hu => hxpos i u hu) (hτn i)
  let w (i : ι) (u : Fin n) := x i u / m i
  have hw (i : ι) (u : Fin n) (hu : u ∈ τ i) : 0 < w i u := div_pos (hxpos i u hu) (hm i)
  have hw0 (i : ι) (u : Fin n) (hu : u ∉ τ i) : w i u = 0 := by
    simp [w, hx0 i u hu]
  have hws (i : ι) : ∑ u ∈ τ i, w i u = 1 := by
    change (∑ u ∈ τ i, x i u / m i) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (hm i).ne'
  let Row (v : Fin n) (i : ι) := ∑ u ∈ τ i, A v u * w i u
  have hrow (v : Fin n) (i : ι) :
      Row v i = (∑ u ∈ τ i, A v u * x i u) / m i := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    exact (mul_assoc (A v u) (x i u) (m i)⁻¹).symm
  have hdiag (i : ι) (v : Fin n) (hv : v ∈ τ i) : Row v i = θ / m i := by
    rw [hrow]
    rw [hxact i v hv]
  have hdiagLower (i : ι) (v : Fin n) (hv : v ∈ P i) : θ / m i ≤ Row v i := by
    by_cases h : v ∈ τ i
    · exact (hdiag i v h).ge
    · rw [hrow]
      exact div_le_div_of_nonneg_right (hxlow i v hv h) (hm i).le
  have hcol (i : ι) (v v' : Fin n) (hv : v ∈ P i) (hv' : v' ∈ P i)
      (u : Fin n) (hu : u ∉ P i) : A v u = A v' u := by
    have hne : v ≠ u := fun e => hu (e ▸ hv)
    have hne' : v' ≠ u := fun e => hu (e ▸ hv')
    rcases hsimple i u hu with hall | hnone
    · simp [A, systemMatrix, hne, hne', (hall v hv).2, (hall v' hv').2]
    · have hb (z : Fin n) (hz : z ∈ P i) : B z u = true := by
        cases e : B z u with
        | false => exact (hnone z hz ⟨fun e' => hu (e'.symm ▸ hz), e⟩).elim
        | true => rfl
      simp [A, systemMatrix, hne, hne', hb v hv, hb v' hv']
  let M : Matrix ι ι ℝ := fun i j => if i = j then θ / m i else Row (rep i) j
  have hoff {i j : ι} (hij : i ≠ j) {v : Fin n} (hv : v ∈ P i) : M i j = Row v j := by
    change (if i = j then θ / m i else Row (rep i) j) = Row v j
    rw [if_neg hij]
    apply Finset.sum_congr rfl
    intro u hu
    have huj : u ∈ P j := (Finset.mem_inter.mp hu).2
    have hui : u ∉ P i := fun ha => hij (hunique ha huj)
    rw [hcol i (rep i) v (hrep i) hv u hui]
  have hMeq (i j : ι) (v : Fin n) (hv : v ∈ τ i) : M i j = Row v j := by
    by_cases hij : i = j
    · subst j
      change (if i = i then θ / m i else Row (rep i) i) = Row v i
      rw [if_pos rfl, hdiag i v hv]
    · exact hoff hij (Finset.mem_inter.mp hv).2
  have hMle (i j : ι) (v : Fin n) (hv : v ∈ P i) : M i j ≤ Row v j := by
    by_cases hij : i = j
    · subst j
      change (if i = i then θ / m i else Row (rep i) i) ≤ Row v i
      rw [if_pos rfl]
      exact hdiagLower i v hv
    · exact (hoff hij hv).le
  have hbound (i j : ι) : c ≤ M i j ∧ M i j ≤ R := by
    obtain ⟨v, hv⟩ := hτn i
    rw [hMeq i j v hv]
    constructor
    · calc
        c = ∑ u ∈ τ j, c * w j u := by rw [← Finset.mul_sum, hws, mul_one]
        _ ≤ Row v j := Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_right (hA v u).1 (hw j u hu).le
    · calc
        Row v j ≤ ∑ u ∈ τ j, R * w j u := Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_right (hA v u).2 (hw j u hu).le
        _ = R := by rw [← Finset.mul_sum, hws, mul_one]
  have hflow (i : ι) :
      M (s i) i < M i i ∧ M (s i) (s i) ≤ M i (s i) := by
    have hne : i ≠ s i := by
      intro he
      have hd := (hdir i).2.2.1
      change Disjoint (P i) (P (s i)) at hd
      rw [← he] at hd
      exact Finset.disjoint_left.mp hd (hrep i) (hrep i)
    let T := τ i ∪ τ (s i)
    have hT : T ⊆ P i ∪ P (s i) := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).2
    have hTn : ¬ T ⊆ P (s i) := by
      obtain ⟨u, hu⟩ := hτn i
      intro hh
      exact hne (hunique (Finset.mem_inter.mp hu).2 (hh (Finset.mem_union_left _ hu)))
    obtain ⟨j, hj, k, hk, hdom⟩ := (hdir i).2.2.2 T hT hTn
    obtain ⟨hjT, hjP⟩ := Finset.mem_inter.mp hj
    have hjτ : j ∈ τ i := by
      rcases Finset.mem_union.mp hjT with h | h
      · exact h
      · exact (hne (hunique hjP (Finset.mem_inter.mp h).2)).elim
    obtain ⟨hstrict, hweak⟩ := dominates_rows B ε δ hlegal.1 hlegal.2.1 T j k hjT hdom
    have hless : Row k i < Row j i := Finset.sum_lt_sum
      (fun u hu => mul_le_mul_of_nonneg_right (hweak u (Finset.mem_union_left _ hu)) (hw i u hu).le)
      ⟨j, hjτ, mul_lt_mul_of_pos_right hstrict (hw i j hjτ)⟩
    have hkP : k ∈ P (s i) := by
      rcases Finset.mem_union.mp hk with h | h
      · rw [← hMeq i i j hjτ] at hless
        exact (not_lt_of_ge (hMle i i k h) hless).elim
      · exact h
    refine ⟨?_, ?_⟩
    · rw [hoff hne.symm hkP, hMeq i i j hjτ]
      exact hless
    · rw [hoff hne hjP]
      exact (hMle (s i) (s i) k hkP).trans (Finset.sum_le_sum
        (fun u hu => mul_le_mul_of_nonneg_right (hweak u (Finset.mem_union_right _ hu)) (hw (s i) u hu).le))
  have hout (i j : ι) (hji : j ≠ i) (hjn : j ≠ s i) (hni : s j ≠ i) : M i j = R := by
    rw [hoff (Ne.symm hji) (hrep i)]
    have hv (u : Fin n) (hu : u ∈ τ j) : A (rep i) u = R := by
      have huj : u ∈ P j := (Finset.mem_inter.mp hu).2
      have heq : rep i ≠ u := fun e => hji (hunique huj (e ▸ hrep i))
      have he : ¬ Edge B u (rep i) := by
        intro e
        obtain ⟨r, hu', hv'⟩ := hlocal u (rep i) e
        rcases Finset.mem_union.mp hu' with hu' | hu' <;>
          rcases Finset.mem_union.mp hv' with hv' | hv'
        · exact hji ((hunique huj hu').trans (hunique (hrep i) hv').symm)
        · exact hni ((congrArg s (hunique huj hu')).trans (hunique (hrep i) hv').symm)
        · exact hjn ((hunique huj hu').trans (congrArg s (hunique (hrep i) hv')).symm)
        · exact hji ((hunique huj hu').trans (hunique (hrep i) hv').symm)
      have hb : B (rep i) u = true := by
        cases h : B (rep i) u with
        | false => exact (he ⟨heq.symm, h⟩).elim
        | true => rfl
      simp [A, R, systemMatrix, heq, hb]
    calc
      Row (rep i) j = ∑ u ∈ τ j, R * w j u :=
        Finset.sum_congr rfl (fun u hu => by rw [hv u hu])
      _ = R := by rw [← Finset.mul_sum, hws, mul_one]
  have hM : CycleRows R M :=
    ⟨fun i => (hflow i).1, fun i => (hflow i).2, hout, fun i j => (hbound i j).2⟩
  obtain ⟨y, hypos, hyeq⟩ := cycle_rows_solve R c θ hc hθ M hM (fun i j => (hbound i j).1)
  let Z (u : Fin n) := y (part u) * w (part u) u
  have hpart_eq {i : ι} {u : Fin n} (hu : u ∈ P i) : part u = i :=
    ((hpart u).2 i hu).symm
  have hdis : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint τ := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro u ha hb
    exact hab (hunique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2)
  have hUnion : (Finset.univ.biUnion τ) = σ := by
    ext u
    constructor
    · intro hu
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_inter.mp hi).1
    · intro hu
      exact Finset.mem_biUnion.mpr
        ⟨part u, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hu, (hpart u).1⟩⟩
  have hsum (v : Fin n) : ∑ u ∈ σ, A v u * Z u = ∑ j : ι, Row v j * y j := by
    rw [← hUnion, Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    change A v u * (y (part u) * w (part u) u) = A v u * w j u * y j
    rw [hpart_eq (Finset.mem_inter.mp hu).2]
    ring
  refine ⟨Finset.subset_univ _, Z, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hn : u ∉ τ (part u) := fun h => hu (Finset.mem_inter.mp h).1
    simp [Z, hw0 _ _ hn]
  · intro u hu
    exact mul_pos (hypos _) (hw _ _ (Finset.mem_inter.mpr ⟨hu, (hpart u).1⟩))
  · intro v hv
    change (∑ u ∈ σ, A v u * Z u) = θ
    rw [hsum]
    have he : (∑ j : ι, M (part v) j * y j) = θ := congrFun hyeq (part v)
    rw [← he]
    apply Finset.sum_congr rfl
    intro j _
    rw [hMeq (part v) j v (Finset.mem_inter.mpr ⟨hv, (hpart v).1⟩)]
  · intro v _ _
    change θ ≤ ∑ u ∈ σ, A v u * Z u
    rw [hsum]
    have he : (∑ j : ι, M (part v) j * y j) = θ := congrFun hyeq (part v)
    rw [← he]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hMle (part v) j v (hpart v).1) (hypos j).le
