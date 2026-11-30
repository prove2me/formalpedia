-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:33:23.799541+00:00
-- url     : https://prove2.me/submissions/4ab5eb23-8b78-45c1-bc39-66878f232cec

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

section lipschitz

variable [PseudoMetricSpace X]

theorem dualF_lipschitz (C : ι → X) (β : ι → ℝ) (x y : X) :
    |dualF (powCost 1 C) β x - dualF (powCost 1 C) β y| ≤ dist x y := by
  have key : ∀ x y : X, dualF (powCost 1 C) β x ≤ dualF (powCost 1 C) β y + dist x y := by
    intro x y
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
      (fun i => powCost 1 C y i + β i)
    have h1 := dualF_le (powCost 1 C) β x i
    have h2 : dualF (powCost 1 C) β y = powCost 1 C y i + β i := hi
    simp only [powCost, pow_one] at h1 h2 ⊢
    have := dist_triangle x y (C i)
    linarith
  rw [abs_le]; constructor
  · have := key y x; rw [dist_comm] at this; linarith
  · linarith [key x y]

theorem pair_diff_le {R R' : WSet X} (hR : IsNonneg R) (hR' : IsNonneg R')
    (hm : mass R = mass R') (f : X → ℝ) (hf : ∀ x y, |f x - f y| ≤ dist x y) (a : X) :
    |wsum R f - wsum R' f| ≤ wsum R (fun x => dist x a) + wsum R' (fun x => dist x a) := by
  have e : wsum R f - wsum R' f =
      wsum R (fun x => f x - f a) - wsum R' (fun x => f x - f a) := by
    rw [wsum_fsub, wsum_fsub, wsum_const, wsum_const, hm]; ring
  have b1 : |wsum R (fun x => f x - f a)| ≤ wsum R (fun x => dist x a) := by
    rw [abs_le]; constructor
    · have hneg : wsum R (fun x => -dist x a) = - wsum R (fun x => dist x a) := by
        have := wsum_fsmul R (-1) (fun x => dist x a); simpa using this
      rw [← hneg]
      exact wsum_mono hR fun x _ => by have := hf x a; rw [abs_le] at this; linarith
    · exact wsum_mono hR fun x _ => (le_abs_self _).trans (hf x a)
  have b2 : |wsum R' (fun x => f x - f a)| ≤ wsum R' (fun x => dist x a) := by
    rw [abs_le]; constructor
    · have hneg : wsum R' (fun x => -dist x a) = - wsum R' (fun x => dist x a) := by
        have := wsum_fsmul R' (-1) (fun x => dist x a); simpa using this
      rw [← hneg]
      exact wsum_mono hR' fun x _ => by have := hf x a; rw [abs_le] at this; linarith
    · exact wsum_mono hR' fun x _ => (le_abs_self _).trans (hf x a)
  rw [e]
  exact (abs_sub _ _).trans (add_le_add b1 b2)

end lipschitz

end CapCoreset
end

section
namespace CapCoreset

open Finset

section pairs

variable {X : Type*}

lemma wsum_lin (W : WSet X) (p q : ℝ) (u v : X → ℝ) :
    wsum W (fun x => p * u x + q * v x) = p * wsum W u + q * wsum W v := by
  rw [wsum_fadd, wsum_fsmul, wsum_fsmul]

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

end pairs

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

noncomputable def clip (a t : ℝ) : ℝ := max (-a) (min a t)

lemma doubling_iter {X : Type*} [PseudoMetricSpace X] {q : ℕ} (hX : HasDoublingDim X q)
    (n : ℕ) (x : X) (r : ℝ) :
    ∃ T : Finset X, T.card ≤ (2 ^ q) ^ n ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ T, Metric.closedBall y (r / 2 ^ n) := by
  classical
  induction n with
  | zero => exact ⟨{x}, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, hcov⟩ := ih
    choose S hS hSc using fun y : X => hX y (r / 2 ^ n)
    refine ⟨T.biUnion S, ?_, ?_⟩
    · calc (T.biUnion S).card ≤ T.card * 2 ^ q :=
            Finset.card_biUnion_le_card_mul _ _ _ fun y _ => hS y
        _ ≤ (2 ^ q) ^ n * 2 ^ q := Nat.mul_le_mul_right _ hT
        _ = (2 ^ q) ^ (n + 1) := by ring
    · intro p hp
      obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.mp (hcov hp)
      obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp (hSc y hpy)
      refine Set.mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hy, hw⟩, ?_⟩
      have : r / 2 ^ n / 2 = r / 2 ^ (n + 1) := by rw [pow_succ, div_div]
      rwa [this] at hpw

lemma count_bound_73 (m n q : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) :
    (2 * m + m * m * ((2 * n + 1) * (2 ^ q) ^ n) : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
  set X0 : ℝ := 2 * (m + 1) / ρ with hX0def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2ρ : 4 < 2 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  have hm1 : (m : ℝ) + 1 ≤ X0 := by
    rw [hX0def, mul_comm, mul_div_assoc]
    nlinarith
  have hX0 : 4 ≤ X0 := by
    have : 2 / ρ ≤ X0 := by
      rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
    linarith
  have hX1 : 1 ≤ X0 := by linarith
  have h2n : (2 : ℝ) ^ n ≤ X0 ^ 3 := by
    have : 16 / ρ ≤ 8 * X0 := by
      have : 2 / ρ ≤ X0 := by rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
      calc 16 / ρ = 8 * (2 / ρ) := by ring
        _ ≤ 8 * X0 := by linarith
    have hsq : 16 ≤ X0 ^ 2 := by nlinarith
    have : 8 * X0 ≤ X0 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ X0)]
    linarith
  have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn' : (2 * n + 1 : ℝ) ≤ X0 ^ 4 := by
    have : (2 * n + 1 : ℝ) ≤ 3 * 2 ^ n := by linarith
    nlinarith
  have hq : ((2 : ℝ) ^ q) ^ n ≤ (X0 ^ 3) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h2n q
  set Pq : ℝ := ((2 : ℝ) ^ q) ^ n
  have hPq1 : 1 ≤ Pq := one_le_pow₀ (one_le_pow₀ (by norm_num))
  set Pn : ℝ := 2 * n + 1
  have hPn1 : 1 ≤ Pn := by simp only [Pn]; linarith
  have hP1 : 1 ≤ Pn * Pq := by nlinarith
  have step1 : (2 * m + m * m * (Pn * Pq) : ℝ) ≤ 3 * (m + 1) ^ 2 * (Pn * Pq) := by
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 2 * (m + 1) ^ 2)]
  have step2 : 3 * ((m : ℝ) + 1) ^ 2 * (Pn * Pq) ≤ X0 * X0 ^ 2 * (X0 ^ 4 * (X0 ^ 3) ^ q) := by
    have h3 : (3 : ℝ) ≤ X0 := by linarith
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ X0 ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
    gcongr
  have step3 : X0 * X0 ^ 2 * (X0 ^ 4 * (X0 ^ 3) ^ q) = X0 ^ (7 + 3 * q) := by
    rw [← pow_mul]; ring
  have step4 : X0 ^ (7 + 3 * q) ≤ X0 ^ (7 * (q + 1)) := pow_le_pow_right₀ hX1 (by omega)
  linarith

lemma single_centre_of_covers {X : Type*} [PseudoMetricSpace X] (S : Finset X)
    (hS : S.Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (n : ℕ) (hn : 8 / ρ ≤ 2 ^ n)
    (G : ℕ) (cov : X → ℤ → Finset X) (hcovc : ∀ y t, (cov y t).card ≤ G)
    (hcov : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4)) :
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      𝓑.card ≤ 2 * S.card + S.card * S.card * ((2 * n + 1) * G) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set tL : X × X → ℤ := fun p => Int.log 2 (ρ * dist p.1 p.2 / 4)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + ρ / 4) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => (cov p.1 (tL p + j)).image fun w => fun x => dist x w + ρ * (2 : ℝ) ^ (tL p + j) / 4
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, w, -, rfl⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · have : 0 ≤ dist x w := dist_nonneg; positivity
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * G) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * G)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ G fun j _ => ?_).trans ?_
        · exact Finset.card_image_le.trans (hcovc _ _)
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤ 2 * m + m * m * ((2 * n + 1) * G) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    exact hcard
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    ·
      refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, ρ * dist y z / 4 ≤ D ∧ D ≤ 4 * dist y z / ρ
    ·
      obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by
        by_contra hL; push Not at hL
        have : L = 0 := le_antisymm hL dist_nonneg
        rw [this, mul_zero, zero_div] at h2; linarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < ρ * L / 4 := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : ρ * L / 4 < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (ρ * L / 4); simpa using this
        have h16 : 16 / ρ ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
          have : (8 / ρ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
          rw [← pow_mul, mul_comm] at this
          refine le_trans ?_ this
          rw [div_pow]; gcongr; norm_num
        have hB : D ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := by
          calc D ≤ 4 * L / ρ := h2
            _ = ρ * L / 4 * (16 / ρ ^ 2) := by field_simp; ring
            _ ≤ _ := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      have hcball : c ∈ Metric.closedBall y (2 * (2 : ℝ) ^ τ) := by
        rw [Metric.mem_closedBall, ← hDdef]
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      obtain ⟨w, hw, hcw⟩ := Set.mem_iUnion₂.mp (hcov y τ hcball)
      rw [Metric.mem_closedBall] at hcw
      have hs0 : 0 < (2 : ℝ) ^ τ := by positivity
      have hcw' : dist c w ≤ ρ * 2 ^ τ / 4 := hcw
      refine ⟨fun x => dist x w + ρ * (2 : ℝ) ^ τ / 4, ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩⟩)
        · rw [hj]; exact hw
        · simp only [hj]
      · have hb0 : 0 ≤ dist x w + ρ * (2 : ℝ) ^ τ / 4 := by
          have := (dist_nonneg : 0 ≤ dist x w); positivity
        rw [max_eq_right hb0]
        have t1 := dist_triangle x w c
        have t2 := dist_triangle x c w
        rw [dist_comm w c] at t1
        have hsx : (2 : ℝ) ^ τ ≤ dist x c := hτ1.trans (hDx x hx)
        constructor
        · linarith
        · nlinarith
    ·
      push Not at hmid
      refine ⟨fun x => (1 + ρ / 4) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + ρ / 4) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      by_cases hnear : ρ * dist y x / 4 ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hLD : Lx ≤ ρ * D / 4 := by
          rw [div_lt_iff₀ hρ0] at hfar; nlinarith
        have hbu : (1 + ρ / 4) * Lx ≤ (1 + ρ / 4) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        rw [max_eq_left hbu]
        constructor
        · nlinarith
        · nlinarith
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); nlinarith
        · refine max_le (by nlinarith) ?_
          nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]

theorem lemma_7_3 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q : ℕ),
    HasDoublingDim X q → ∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 →
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤ C * (q + 1) * Real.log (2 * (S.card + 1) / ρ) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  refine ⟨7, by norm_num, ?_⟩
  intro X _ q hX S ρ hρ0 hρ
  classical
  have hlogpos : 0 ≤ Real.log (2 * (S.card + 1) / ρ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hρ0]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩

  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  have hρn : 2 / (2 : ℝ) ^ n ≤ ρ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ ρ / 4)
    have e : ρ / 4 * (8 / ρ) = 2 := by field_simp; norm_num
    linarith
  choose cov hcovc hcov using fun (y : X) (t : ℤ) => doubling_iter hX n y (2 * (2 : ℝ) ^ t)
  have hcov' : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4) := by
    intro y t
    refine (hcov y t).trans (Set.iUnion₂_mono fun w _ => Metric.closedBall_subset_closedBall ?_)
    calc 2 * (2 : ℝ) ^ t / 2 ^ n = 2 ^ t * (2 / 2 ^ n) := by ring
      _ ≤ 2 ^ t * (ρ / 4) := by gcongr
      _ = ρ * 2 ^ t / 4 := by ring
  obtain ⟨𝓑, h𝓑0, hcard, h𝓑⟩ := single_centre_of_covers S hS hρ0 hρ n hn _ cov hcovc hcov'
  refine ⟨𝓑, h𝓑0, ?_, h𝓑⟩
  set m := S.card
  have hreal : (𝓑.card : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
    refine le_trans ?_ (count_bound_73 m n q hρ0 hρ hn16)
    exact_mod_cast hcard
  rcases Nat.eq_zero_or_pos 𝓑.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · calc Real.log 𝓑.card ≤ Real.log ((2 * (m + 1) / ρ) ^ (7 * (q + 1))) :=
        Real.log_le_log (by exact_mod_cast h0) hreal
      _ = 7 * (q + 1) * Real.log (2 * (m + 1) / ρ) := by
        rw [Real.log_pow]; push_cast; ring

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

noncomputable def θ (s : ℝ) (h : ℕ) : ℝ := s * (1 + γ) ^ h

abbrev Tst := {x // x ∈ S} × Fin (H + 1)

open Classical in

noncomputable def pat (s : ℝ) (c : X) : Finset (Tst S H) :=
  univ.filter fun p => dist p.1.1 c ≤ θ γ s p.2.val

open Classical in

noncomputable def Φ (y : X) (s : ℝ) (A : Finset (Tst S H)) : X → ℝ := fun x =>
  if hx : x ∈ S then
    if dist x y ≤ s / γ then
      if hne : (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ A).Nonempty then
        (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ A).inf' hne
          fun h => θ γ s h.val
      else θ γ s H
    else (1 + 2 * γ) * dist x y
  else 0

open Classical in

noncomputable def fam (y : X) (s : ℝ) : Finset (X → ℝ) :=
  ((univ : Finset (Finset (Tst S H))).filter fun A => ∃ c, pat S γ H s c = A).image
    (Φ S γ H y s)

lemma Φ_mem_fam (y : X) (s : ℝ) (c : X) : Φ S γ H y s (pat S γ H s c) ∈ fam S γ H y s := by
  classical
  unfold fam
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩, rfl⟩

lemma sum_choose_le (N q : ℕ) : ∑ k ∈ Iic q, N.choose k ≤ (2 * (N + 1)) ^ q := by
  calc ∑ k ∈ Iic q, N.choose k ≤ ∑ _k ∈ Iic q, (N + 1) ^ q :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ q := Finset.mem_Iic.mp hk
          calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
            _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
            _ ≤ (N + 1) ^ q := Nat.pow_le_pow_right (by omega) hk'
    _ = (q + 1) * (N + 1) ^ q := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ 2 ^ q * (N + 1) ^ q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ q := (mul_pow _ _ _).symm

lemma card_fam_le {q : ℕ} (hX : HasDistPseudoDim X q) (y : X) (s : ℝ) :
    (fam S γ H y s).card ≤ (2 * (S.card * (H + 1) + 1)) ^ q := by
  classical
  set 𝒜 : Finset (Finset (Tst S H)) :=
    (univ : Finset (Finset (Tst S H))).filter fun A => ∃ c, pat S γ H s c = A with h𝒜
  have hvc : 𝒜.vcDim ≤ q := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    let e : Fin t.card ≃ t := t.equivFin.symm
    refine hX t.card (fun i => (e i).1.1.1) (fun i => θ γ s (e i).1.2.val) fun pt => ?_
    set t' : Finset (Tst S H) := t.filter fun a => ∃ ha : a ∈ t, pt (t.equivFin ⟨a, ha⟩) = true
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨c, fun i => ?_⟩
    have hmem : ((e i : Tst S H) ∈ pat S γ H s c) ↔ ((e i : Tst S H) ∈ t') := by
      rw [← htu, Finset.mem_inter]
      exact ⟨fun h => ⟨(e i).2, h⟩, fun h => h.2⟩
    have h1 : ((e i : Tst S H) ∈ pat S γ H s c) ↔ dist (e i).1.1.1 c ≤ θ γ s (e i).1.2.val := by
      simp [pat]
    have h2 : ((e i : Tst S H) ∈ t') ↔ pt i = true := by
      simp only [t', Finset.mem_filter]
      constructor
      · rintro ⟨-, ha, h⟩
        have : t.equivFin ⟨(e i : Tst S H), ha⟩ = i := by
          simp only [e, Subtype.coe_eta, Equiv.apply_symm_apply]
        rwa [this] at h
      · intro h
        refine ⟨(e i).2, (e i).2, ?_⟩
        simp only [e, Subtype.coe_eta, Equiv.apply_symm_apply]; exact h
    rw [← h1, hmem, h2]
  have hcard : Fintype.card (Tst S H) = S.card * (H + 1) := by
    simp [Tst, Fintype.card_prod, Fintype.card_coe]
  calc (fam S γ H y s).card ≤ 𝒜.card := Finset.card_image_le
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card (Tst S H)).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic q, (Fintype.card (Tst S H)).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ (2 * (Fintype.card (Tst S H) + 1)) ^ q := sum_choose_le _ _
    _ = _ := by rw [hcard]

lemma mem_pat {s : ℝ} {c : X} {p : Tst S H} :
    p ∈ pat S γ H s c ↔ dist p.1.1 c ≤ θ γ s p.2.val := by
  classical simp [pat]

lemma Φ_near {y c x : X} {s : ℝ} (hx : x ∈ S) (hγ : 0 ≤ γ) (hnear : dist x y ≤ s / γ)
    (hs : s ≤ dist x c) (hH : dist x c ≤ θ γ s H) :
    dist x c ≤ Φ S γ H y s (pat S γ H s c) x ∧
      Φ S γ H y s (pat S γ H s c) x ≤ (1 + γ) * dist x c := by
  classical
  have hF : ∀ h : Fin (H + 1), ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c ↔
      dist x c ≤ θ γ s h.val := fun h => mem_pat S γ H
  have hne : (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c).Nonempty :=
    ⟨Fin.last H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF _).mpr hH⟩⟩
  have hΦ : Φ S γ H y s (pat S γ H s c) x =
      (univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c).inf' hne
        fun h => θ γ s h.val := by
    unfold Φ; rw [dif_pos hx, if_pos hnear, dif_pos hne]
  rw [hΦ]
  constructor
  · refine Finset.le_inf' _ _ fun h hh => ?_
    exact (hF h).mp (Finset.mem_filter.mp hh).2
  · set F := univ.filter fun h : Fin (H + 1) => ((⟨x, hx⟩, h) : Tst S H) ∈ pat S γ H s c
    have h0 := Finset.min'_mem F hne
    refine (Finset.inf'_le _ h0).trans ?_
    set h₀ := F.min' hne
    have hd0 : 0 ≤ dist x c := dist_nonneg
    rcases Nat.eq_zero_or_eq_succ_pred h₀.val with hz | hk
    · rw [hz]; simp only [θ, pow_zero, mul_one]; nlinarith
    · set k := h₀.val.pred
      have hkH : k < H + 1 := by have := h₀.isLt; omega
      have hnot : (⟨k, hkH⟩ : Fin (H + 1)) ∉ F := by
        intro hm
        have := Finset.min'_le F _ hm
        rw [Fin.le_def] at this
        simp only at this
        omega
      have hlt : θ γ s k < dist x c := by
        by_contra hc; push Not at hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF _).mpr hc⟩)
      rw [hk]
      simp only [θ, pow_succ] at hlt ⊢
      have : 0 ≤ 1 + γ := by linarith
      nlinarith

lemma Φ_far {y c x : X} {s : ℝ} (hx : x ∈ S) (hfar : ¬ dist x y ≤ s / γ) :
    Φ S γ H y s (pat S γ H s c) x = (1 + 2 * γ) * dist x y := by
  classical
  unfold Φ; rw [dif_pos hx, if_neg hfar]

lemma Φ_nonneg {y : X} {s : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (A : Finset (Tst S H)) (x : X) :
    0 ≤ Φ S γ H y s A x := by
  classical
  have hθ : ∀ h : ℕ, 0 ≤ θ γ s h := fun h => by unfold θ; positivity
  unfold Φ
  split_ifs with h1 h2 h3
  · exact Finset.le_inf' _ _ fun h _ => hθ _
  · exact hθ _
  · have : 0 ≤ dist x y := dist_nonneg; positivity
  · exact le_rfl

end PD83

lemma count_bound_83 (m n q H : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) (hH : (H : ℝ) ≤ 192 / ρ ^ 2 + 1) :
    (2 * m + m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) : ℝ) ≤
      (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
  set X0 : ℝ := 2 * (m + 1) / ρ with hX0def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2ρ : 4 < 2 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  have hρX : 2 / ρ ≤ X0 := by rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
  have hm1 : (m : ℝ) + 1 ≤ X0 := by
    rw [hX0def, mul_comm, mul_div_assoc]; nlinarith
  have hX0 : 4 ≤ X0 := by linarith
  have hX1 : 1 ≤ X0 := by linarith
  have hsq : 16 ≤ X0 ^ 2 := by nlinarith
  have hcube : 64 ≤ X0 ^ 3 := by nlinarith

  have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn' : (2 * n + 1 : ℝ) ≤ X0 ^ 4 := by
    have h16 : 16 / ρ = 8 * (2 / ρ) := by ring
    have : (2 * n + 1 : ℝ) ≤ 3 * 2 ^ n := by linarith
    have : (3 : ℝ) * 2 ^ n ≤ 24 * X0 := by nlinarith
    nlinarith

  have hH2 : (H : ℝ) + 1 ≤ 50 * (2 / ρ) ^ 2 := by
    have e : 50 * (2 / ρ) ^ 2 = 200 / ρ ^ 2 := by ring
    have : 8 ≤ 8 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [e]
    have : 192 / ρ ^ 2 + 8 / ρ ^ 2 = 200 / ρ ^ 2 := by ring
    linarith
  have hT : (2 * (m * (H + 1) + 1) : ℝ) ≤ X0 ^ 7 := by
    have h1 : (m * ((H : ℝ) + 1) + 1) ≤ (m + 1) * ((H : ℝ) + 1) := by nlinarith
    have h2 : (2 : ℝ) * ((m + 1) * ((H : ℝ) + 1)) ≤ X0 * (100 * X0 ^ 2) := by
      have : (H : ℝ) + 1 ≤ 50 * X0 ^ 2 := by
        refine hH2.trans ?_
        gcongr
      have : (0 : ℝ) ≤ H + 1 := by positivity
      nlinarith
    have h3 : (100 : ℝ) ≤ X0 ^ 4 := by nlinarith
    calc (2 * (m * (H + 1) + 1) : ℝ) ≤ X0 * (100 * X0 ^ 2) := by linarith
      _ ≤ X0 * (X0 ^ 4 * X0 ^ 2) := by gcongr
      _ = X0 ^ 7 := by ring
  set Pq : ℝ := (2 * (m * (H + 1) + 1)) ^ q
  have hPq1 : 1 ≤ Pq := one_le_pow₀ (by nlinarith)
  have hPq : Pq ≤ X0 ^ (7 * q) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hT q
  set Pn : ℝ := 2 * n + 1
  have hPn1 : 1 ≤ Pn := by simp only [Pn]; linarith
  have hP1 : 1 ≤ Pn * Pq := by nlinarith
  have step1 : (2 * m + m * m * (Pn * Pq) : ℝ) ≤ 3 * (m + 1) ^ 2 * (Pn * Pq) := by
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 2 * (m + 1) ^ 2)]
  have step2 : 3 * ((m : ℝ) + 1) ^ 2 * (Pn * Pq) ≤ X0 * X0 ^ 2 * (X0 ^ 4 * X0 ^ (7 * q)) := by
    have h3 : (3 : ℝ) ≤ X0 := by linarith
    have hsq' : ((m : ℝ) + 1) ^ 2 ≤ X0 ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
    gcongr
  have step3 : X0 * X0 ^ 2 * (X0 ^ 4 * X0 ^ (7 * q)) = X0 ^ (7 * (q + 1)) := by
    rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  linarith

set_option maxHeartbeats 1000000 in

theorem lemma_8_3 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q : ℕ),
    HasDistPseudoDim X q → ∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 →
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤ C * (q + 1) * Real.log (2 * (S.card + 1) / ρ) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  refine ⟨7, by norm_num, ?_⟩
  intro X _ q hX S ρ hρ0 hρ
  classical
  have hlogpos : 0 ≤ Real.log (2 * (S.card + 1) / ρ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hρ0]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩
  set γ : ℝ := ρ / 8 with hγdef
  have hγ0 : 0 < γ := by positivity

  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  have hγn : 1 ≤ γ * 2 ^ n := by
    have := mul_le_mul_of_nonneg_left hn hγ0.le
    have e : γ * (8 / ρ) = 1 := by rw [hγdef]; field_simp
    linarith

  set H : ℕ := ⌈192 / ρ ^ 2⌉₊ with hHdef
  have hH : (H : ℝ) ≤ 192 / ρ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHγ : 3 / γ ≤ H * γ := by
    have h1 : 192 / ρ ^ 2 ≤ H := Nat.le_ceil _
    have e : 3 / γ = 192 / ρ ^ 2 * γ := by rw [hγdef]; field_simp; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_right h1 hγ0.le
  set tL : X × X → ℤ := fun p => Int.log 2 (γ * dist p.1 p.2)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + γ) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => PD83.fam S γ H p.1 ((2 : ℝ) ^ (tL p + j))
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, hb⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · unfold PD83.fam at hb
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hb
      exact PD83.Φ_nonneg S γ H (by positivity) hγ0.le A x
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ ((2 * (m * (H + 1) + 1)) ^ q)
          fun j _ => ?_).trans ?_
        · exact PD83.card_fam_le S γ H hX _ _
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤
        2 * m + m * m * ((2 * n + 1) * (2 * (m * (H + 1) + 1)) ^ q) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    have hreal : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ (2 * (m + 1) / ρ) ^ (7 * (q + 1)) := by
      refine le_trans ?_ (count_bound_83 m n q H hρ0 hρ hn16 hH)
      exact_mod_cast hcard
    rcases Nat.eq_zero_or_pos (B₁ ∪ B₂ ∪ B₃).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log (B₁ ∪ B₂ ∪ B₃).card ≤ Real.log ((2 * (m + 1) / ρ) ^ (7 * (q + 1))) :=
            Real.log_le_log (by exact_mod_cast h0) hreal
        _ = 7 * (q + 1) * Real.log (2 * (m + 1) / ρ) := by
            rw [Real.log_pow]; push_cast; ring
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    · refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, γ * dist y z ≤ D ∧ γ * D ≤ dist y z
    · obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by nlinarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < γ * L := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : γ * L < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (γ * L); simpa using this
        have hγ2 : 1 ≤ γ ^ 2 * (2 : ℝ) ^ (2 * n) := by
          have : (1 : ℝ) ≤ (γ * 2 ^ n) ^ 2 := one_le_pow₀ hγn
          calc (1 : ℝ) ≤ (γ * 2 ^ n) ^ 2 := this
            _ = γ ^ 2 * (2 : ℝ) ^ (2 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 2]
        have hB : D ≤ γ * L * (2 : ℝ) ^ (2 * n) := by
          have h3 : γ * (γ * D) ≤ γ * L := mul_le_mul_of_nonneg_left h2 hγ0.le
          have h4 : D ≤ D * (γ ^ 2 * (2 : ℝ) ^ (2 * n)) := by nlinarith
          calc D ≤ D * (γ ^ 2 * (2 : ℝ) ^ (2 * n)) := h4
            _ = γ * (γ * D) * (2 : ℝ) ^ (2 * n) := by ring
            _ ≤ γ * L * (2 : ℝ) ^ (2 * n) := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ γ * L * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      set s : ℝ := (2 : ℝ) ^ τ with hs
      have hs0 : 0 < s := by positivity
      have h2s : D < 2 * s := by
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      refine ⟨PD83.Φ S γ H y s (PD83.pat S γ H s c), ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            ?_⟩⟩)
        simp only [hj]
        exact PD83.Φ_mem_fam S γ H y s c
      · rw [max_eq_right (PD83.Φ_nonneg S γ H hs0.le hγ0.le _ x)]
        have hsx : s ≤ dist x c := hτ1.trans (hDx x hx)
        have t1 : dist x c ≤ dist x y + D := by
          have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
        have t2 : dist x y ≤ dist x c + D := dist_triangle x c y
        by_cases hnear : dist x y ≤ s / γ
        · have hγx : γ * dist x y ≤ s := by rwa [le_div_iff₀ hγ0, mul_comm] at hnear
          have hθ : dist x c ≤ PD83.θ γ s H := by
            have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ γ) H
            unfold PD83.θ
            have h3 : 3 * s ≤ s * (H * γ) * γ := by
              have := mul_le_mul_of_nonneg_left hHγ hs0.le
              rw [mul_div_assoc', div_le_iff₀ hγ0] at this
              linarith
            have : γ * dist x c ≤ 3 * s := by nlinarith
            have : s * (1 + H * γ) ≤ s * (1 + γ) ^ H := mul_le_mul_of_nonneg_left hb hs0.le
            nlinarith
          obtain ⟨b1, b2⟩ := PD83.Φ_near S γ H hx hγ0.le hnear hsx hθ
          refine ⟨b1, b2.trans ?_⟩
          have := (dist_nonneg : 0 ≤ dist x c)
          nlinarith
        · rw [PD83.Φ_far S γ H hx hnear]
          push Not at hnear
          have hγx : s < γ * dist x y := by rwa [div_lt_iff₀ hγ0, mul_comm] at hnear
          have hLx0 : 0 ≤ dist x y := dist_nonneg
          constructor
          · nlinarith
          · nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]
    · push Not at hmid
      refine ⟨fun x => (1 + γ) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + γ) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      have hγρ : γ ≤ ρ := by rw [hγdef]; linarith
      have hγ1 : γ ≤ 1 := by linarith
      have hdc0 : 0 ≤ dist x c := dist_nonneg
      have hu : (1 + γ) * D ≤ (1 + ρ) * dist x c := by
        have a1 : γ * D ≤ γ * dist x c := mul_le_mul_of_nonneg_left hxc hγ0.le
        have a2 : γ * dist x c ≤ ρ * dist x c := mul_le_mul_of_nonneg_right hγρ hdc0
        linarith
      by_cases hnear : γ * dist y x ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hγD : γ * D ≤ D := by
          have := mul_le_mul_of_nonneg_right hγ1 hD0; linarith
        have hbu : (1 + γ) * Lx ≤ (1 + γ) * D :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [max_eq_left hbu]
        exact ⟨by linarith, hu⟩
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); linarith
        · refine max_le hu ?_
          have a1 : (1 + ρ) * (Lx - D) ≤ (1 + ρ) * dist x c :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have a2 : (1 + ρ) * (Lx - γ * Lx) ≤ (1 + ρ) * (Lx - D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have a3 : 0 ≤ Lx * ρ * (3 / 4 - ρ / 8) :=
            mul_nonneg (mul_nonneg hLx0 hρ0.le) (by linarith)
          have e : (1 + ρ) * (Lx - γ * Lx) - (1 + γ) * Lx = Lx * ρ * (3 / 4 - ρ / 8) := by
            rw [hγdef]; ring
          linarith only [a1, a2, a3, e]

section proj
variable {d : ℕ}

lemma log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

end proj

open Classical in

lemma affine_patterns_card {ιp : Type*} [Fintype ιp] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → (ιp → ℝ) →ᵃ[ℝ] ℝ) :
    ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤
      (2 * (Fintype.card ι + 1)) ^ (Fintype.card ιp + 1) := by
  classical
  set 𝒜 : Finset (Finset ι) :=
    (univ : Finset (Finset ι)).filter fun A => ∃ θ, A = univ.filter (fun i => 0 ≤ F i θ) with h𝒜
  have hinj : ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤ 𝒜.card := by
    refine Finset.card_le_card_of_injOn (fun β => univ.filter (fun i => β i = true)) ?_ ?_
    · intro β hβ
      obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hβ).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, θ, ?_⟩
      ext i; simp [hθ i]
    · intro β _ β' _ h
      funext i
      have := congrArg (fun A : Finset ι => i ∈ A) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      cases hb : β i <;> cases hb' : β' i <;> simp_all
  have hdim : Module.finrank ℝ (Module.Dual ℝ (ιp → ℝ) × ℝ) = Fintype.card ιp + 1 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have hvc : 𝒜.vcDim ≤ Fintype.card ιp + 1 := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    by_contra hlt
    push Not at hlt
    let v : t → Module.Dual ℝ (ιp → ℝ) × ℝ := fun i => ((F i).linear, F i 0)
    have hnli : ¬ LinearIndependent ℝ v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hdim, Fintype.card_coe] at this
      omega
    obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hnli
    obtain ⟨c, hc, i0, hci0⟩ : ∃ c : t → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i0, 0 < c i0 := by
      rcases lt_or_gt_of_ne hi1 with h | h
      · refine ⟨-g, ?_, i1, by simp [h]⟩
        have e : ∑ i, (-g) i • v i = (-1 : ℝ) • ∑ i, g i • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]; congr 1; simp
        rw [e, hg, smul_zero]
      · exact ⟨g, hg, i1, h⟩
    set t' : Finset ι := t.filter fun i => ∃ h : i ∈ t, c ⟨i, h⟩ < 0
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨θ, rfl⟩ := (Finset.mem_filter.mp hu).2
    have key : ∀ i : t, (0 ≤ F i θ ↔ c i < 0) := by
      intro i
      have h1 := congrArg (fun A : Finset ι => (i : ι) ∈ A) htu
      simp only [t', mem_inter, mem_filter, mem_univ, true_and, eq_iff_iff] at h1
      constructor
      · intro h; obtain ⟨-, _, h'⟩ := h1.mp ⟨i.2, h⟩; exact h'
      · intro h; exact (h1.mpr ⟨i.2, i.2, h⟩).2
    have hnp : ∀ i : t, c i * F i θ ≤ 0 := by
      intro i
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le ((key i).mpr h)
      · simp [h]
      · have : F i θ < 0 := by
          by_contra h'; push Not at h'; have := (key i).mp h'; linarith
        exact (mul_neg_of_pos_of_neg h this).le
    have hneg0 : c i0 * F i0 θ < 0 := by
      have : F i0 θ < 0 := by
        by_contra h'; push Not at h'; have := (key i0).mp h'; linarith
      exact mul_neg_of_pos_of_neg hci0 this
    have hsum : ∑ i, c i * F i θ = 0 := by
      have h1 := congrArg (fun w : Module.Dual ℝ (ιp → ℝ) × ℝ => w.1 θ + w.2) hc
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        LinearMap.zero_apply, add_zero, v] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : F i θ = (F i).linear θ + F i 0 := by
        simpa using congrFun (AffineMap.decomp (F i)) θ
      rw [e]; ring
    have := Finset.single_le_sum (f := fun i => -(c i * F i θ)) (fun i _ => by
      have := hnp i; show 0 ≤ -(c i * F i θ); linarith) (mem_univ i0)
    simp only [Finset.sum_neg_distrib, hsum, neg_zero] at this
    linarith
  calc _ ≤ 𝒜.card := hinj
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card ι).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic (Fintype.card ιp + 1), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ _ := PD83.sum_choose_le _ _

lemma euc_norm_sq {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) : ‖x‖ ^ 2 = ∑ s, x s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma grid_net (D : ℕ) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin D)), (G.card : ℝ) ≤ (2 * R * (D + 1) / α + 3) ^ D ∧
      ∀ y : EuclideanSpace ℝ (Fin D), ‖y‖ ≤ R → ∃ u ∈ G, ‖y - u‖ ≤ α := by
  classical
  set δ : ℝ := α / (D + 1) with hδ
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hα hD1
  set n : ℕ := ⌈R / δ⌉₊ with hn
  let pt : (Fin D → Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin D) :=
    fun j => WithLp.toLp 2 (fun i => δ * (((j i : ℕ) : ℝ) - n))
  refine ⟨(univ : Finset (Fin D → Fin (2 * n + 1))).image pt, ?_, ?_⟩
  · have h1 : (((univ : Finset (Fin D → Fin (2 * n + 1))).image pt).card : ℝ) ≤
        ((2 * n + 1 : ℕ) : ℝ) ^ D := by
      have := Finset.card_image_le (s := (univ : Finset (Fin D → Fin (2 * n + 1)))) (f := pt)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ D)
    have hc : (n : ℝ) < R / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hR hδ0.le)
    have e : R / δ = R * (D + 1) / α := by rw [hδ]; field_simp
    push_cast
    rw [e] at hc
    have : 2 * R * (D + 1) / α = 2 * (R * (D + 1) / α) := by ring
    linarith
  · intro y hy
    have hyi : ∀ i, |y i| ≤ R := by
      intro i
      have h1 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [euc_norm_sq]
        exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have h2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      exact abs_le_of_sq_le_sq' (h1.trans h2) hR |> fun h => abs_le.mpr h
    have hRn : R / δ ≤ n := Nat.le_ceil _
    have hfl : ∀ i, -(n : ℤ) ≤ ⌊y i / δ⌋ ∧ ⌊y i / δ⌋ ≤ n := by
      intro i
      have hb := abs_le.mp (hyi i)
      have h1 : -(R / δ) ≤ y i / δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hb.1 hδ0.le
      have h2 : y i / δ ≤ R / δ := div_le_div_of_nonneg_right hb.2 hδ0.le
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · have := Int.floor_le (y i / δ)
        have : (⌊y i / δ⌋ : ℝ) ≤ n := by linarith
        exact_mod_cast this
    let j : Fin D → Fin (2 * n + 1) := fun i =>
      ⟨(⌊y i / δ⌋ + n).toNat, by have := hfl i; omega⟩
    refine ⟨pt j, Finset.mem_image_of_mem _ (mem_univ _), ?_⟩
    have hpt : ∀ i, (pt j) i = δ * ⌊y i / δ⌋ := by
      intro i
      show δ * ((((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) - n) = _
      have h0 : 0 ≤ ⌊y i / δ⌋ + n := by have := hfl i; omega
      have : (((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) = ((⌊y i / δ⌋ + n : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [this]; push_cast; ring
    have herr : ∀ i, (y i - (pt j) i) ^ 2 ≤ δ ^ 2 := by
      intro i
      rw [hpt]
      have h1 := Int.floor_le (y i / δ)
      have h2 := Int.lt_floor_add_one (y i / δ)
      have e1 : y i = δ * (y i / δ) := by field_simp
      have a1 : 0 ≤ y i - δ * ⌊y i / δ⌋ := by
        have := mul_le_mul_of_nonneg_left h1 hδ0.le; linarith
      have a2 : y i - δ * ⌊y i / δ⌋ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h2.le hδ0.le; nlinarith
      exact pow_le_pow_left₀ a1 a2 2
    have hsq : ‖y - pt j‖ ^ 2 ≤ α ^ 2 := by
      rw [euc_norm_sq]
      calc ∑ s, (y - pt j) s ^ 2 ≤ ∑ _s : Fin D, δ ^ 2 :=
            Finset.sum_le_sum fun s _ => by simpa using herr s
        _ = D * δ ^ 2 := by simp
        _ ≤ α ^ 2 := by
          rw [hδ, div_pow]
          have : (D : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hα.le two_ne_zero).mp hsq

lemma subspace_net {J : Type*} [Fintype J] (V : Submodule ℝ (J → ℝ)) {D : ℕ}
    (hD : Module.finrank ℝ V ≤ D) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ), (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ D ∧
      ∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 := by
  classical
  let e : (J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
  have he : ∀ x, ‖e x‖ ^ 2 = ∑ s, x s ^ 2 := fun x => by rw [euc_norm_sq]; rfl
  let V' : Submodule ℝ (EuclideanSpace ℝ J) := V.map (e : (J → ℝ) →ₗ[ℝ] _)
  have hD' : Module.finrank ℝ V' = Module.finrank ℝ V := LinearEquiv.finrank_map_eq e V
  let b := stdOrthonormalBasis ℝ V'
  obtain ⟨G, hG, hGnet⟩ := grid_net (Module.finrank ℝ V') hR hα
  refine ⟨G.image (fun y => e.symm ((b.repr.symm y : V') : EuclideanSpace ℝ J)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hG.trans ?_)
    have hVN : Module.finrank ℝ V ≤ Fintype.card J := by
      have := Submodule.finrank_le V; rwa [Module.finrank_fintype_fun_eq_card] at this
    have hb1 : (1 : ℝ) ≤ 2 * R * (Fintype.card J + 1) / α + 3 := by
      have : 0 ≤ 2 * R * (Fintype.card J + 1) / α := by positivity
      linarith
    calc (2 * R * (Module.finrank ℝ V' + 1) / α + 3) ^ Module.finrank ℝ V'
        ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ Module.finrank ℝ V' := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (Module.finrank ℝ V' : ℝ) ≤ Fintype.card J := by rw [hD']; exact_mod_cast hVN
          have : 2 * R * (Module.finrank ℝ V' + 1) ≤ 2 * R * (Fintype.card J + 1) := by
            have := mul_le_mul_of_nonneg_left (show (Module.finrank ℝ V' : ℝ) + 1 ≤ Fintype.card J + 1 by
              linarith) (show 0 ≤ 2 * R by linarith)
            linarith
          have := div_le_div_of_nonneg_right this hα.le
          linarith
      _ ≤ _ := pow_le_pow_right₀ hb1 (by rw [hD']; exact hD)
  · intro v hv hvR
    let w : V' := ⟨e v, Submodule.mem_map_of_mem hv⟩
    have hw : ‖b.repr w‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]
      have h1 : ‖w‖ ^ 2 ≤ R ^ 2 := by
        show ‖e v‖ ^ 2 ≤ R ^ 2
        rw [he]; exact hvR
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp h1
    obtain ⟨u, hu, hyu⟩ := hGnet _ hw
    refine ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    have h2 : ∑ s, (v s - (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) s) ^ 2 =
        ‖b.repr w - u‖ ^ 2 := by
      have : ‖b.repr w - u‖ = ‖w - b.repr.symm u‖ := by
        rw [← LinearIsometryEquiv.norm_map b.repr.symm, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
      have h3 : ‖w - b.repr.symm u‖ =
          ‖e v - ((b.repr.symm u : V') : EuclideanSpace ℝ J)‖ := rfl
      have hz : ((b.repr.symm u : V') : EuclideanSpace ℝ J) =
          e (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) :=
        (e.apply_symm_apply _).symm
      rw [this, h3, hz, ← map_sub, he]
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hyu 2

lemma affine_cone_sub {ιp J : Type*} [Fintype ιp] [Fintype J] (W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ)) :
    Module.finrank ℝ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} :
      Submodule ℝ (J → ℝ)) ≤ Fintype.card ιp + 1 ∧
    ∀ (θ : ιp → ℝ) (lam : ℝ), lam • W θ ∈
      (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)) := by
  constructor
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have := LinearMap.finrank_range_le W.linear
      rwa [Module.finrank_fintype_fun_eq_card] at this
    · exact (finrank_span_le_card ({W 0} : Set (J → ℝ))).trans (by simp)
  · intro θ lam
    have e : W θ = W.linear θ + W 0 := by simpa using congrFun (AffineMap.decomp W) θ
    rw [e, smul_add, ← map_smul]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma piecewise_net {ιp J : Type*} [Fintype ιp] [Fintype J] (w : (ιp → ℝ) → (J → ℝ))
    (𝒦 : Finset ((ιp → ℝ) →ᵃ[ℝ] (J → ℝ))) (h𝒦 : ∀ θ, ∃ W ∈ 𝒦, w θ = W θ)
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ), v = lam • w θ} α 𝒩 ∧
      (𝒩.card : ℝ) ≤ 𝒦.card * (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by
  classical
  have hW : ∀ W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ), ∃ 𝒩 : Finset (J → ℝ),
      (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) ∧
      ∀ v ∈ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)),
        ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 :=
    fun W => subspace_net _ (affine_cone_sub W).1 hR hα
  choose net hnet using hW
  refine ⟨𝒦.biUnion net, ?_, ?_⟩
  · rintro v ⟨hvR, θ, lam, rfl⟩
    obtain ⟨W, hW𝒦, hWθ⟩ := h𝒦 θ
    obtain ⟨u, hu, hd⟩ := (hnet W).2 _ (hWθ ▸ (affine_cone_sub W).2 θ lam) hvR
    exact ⟨u, Finset.mem_biUnion.mpr ⟨W, hW𝒦, hu⟩, hd⟩
  · calc ((𝒦.biUnion net).card : ℝ) ≤ ∑ W ∈ 𝒦, ((net W).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ 𝒦, (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) :=
          Finset.sum_le_sum fun W _ => (hnet W).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def sgnOf (b1 b2 : Bool) : SignType := if b1 then (if b2 then 0 else 1) else -1

lemma sign_eq_sgnOf (t : ℝ) : SignType.sign t = sgnOf (decide (0 ≤ t)) (decide (0 ≤ -t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : ¬ 0 ≤ t := not_le.mpr h
    simp [sgnOf, h1, sign_neg h]
  · simp [sgnOf, h]
  · have h2 : ¬ 0 ≤ -t := by linarith
    simp [sgnOf, h.le, h2, sign_pos h]

lemma clip_eq_cases (a t : ℝ) :
    clip a t = if 0 ≤ t - a then max (-a) a else if 0 ≤ t + a then t else -a := by
  unfold clip
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma bound_65 {p M K N H : ℕ} {R α : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (n : ℕ)
    (hn : (n : ℝ) ≤ (2 * (2 * H + 1)) ^ (p + 1) * (2 * (2 * N + 1)) ^ (p + 1) *
      (2 * R * (N + 1) / α + 3) ^ (p + 1)) :
    Real.log n ≤ 9 * (p + 1) * Real.log ((H + M + N + 2) * (K + 1) * (1 + R / α)) := by
  set X : ℝ := H + M + N + 2
  set Q : ℝ := X * (K + 1) * (1 + R / α) with hQ
  have hRα : 0 ≤ R / α := div_nonneg hR hα.le
  have hYZ : 1 ≤ ((K : ℝ) + 1) * (1 + R / α) := by
    have : (1 : ℝ) ≤ K + 1 := by have := (K.cast_nonneg : (0 : ℝ) ≤ K); linarith
    nlinarith
  have hXQ : X ≤ Q := by
    rw [hQ, mul_assoc]; have : 0 ≤ X := by positivity
    nlinarith
  have hX2 : 2 ≤ X := by
    have : (0 : ℝ) ≤ H + M + N := by positivity
    simp only [X]; linarith
  have hQ2 : 2 ≤ Q := hX2.trans hXQ
  have hH : (H : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ M + N := by positivity
    simp only [X]; linarith
  have hN : (N : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ H + M := by positivity
    simp only [X]; linarith
  have h1 : 2 * (2 * (H : ℝ) + 1) ≤ 4 * Q := by linarith
  have h2 : 2 * (2 * (N : ℝ) + 1) ≤ 4 * Q := by linarith
  have h3 : 2 * R * (N + 1) / α + 3 ≤ 4 * Q := by
    have e : 2 * R * (N + 1) / α = 2 * (N + 1) * (R / α) := by ring
    have a1 : (N + 1 : ℝ) * (1 + R / α) ≤ X * ((K + 1) * (1 + R / α)) :=
      mul_le_mul hN (by have : (0 : ℝ) ≤ K := K.cast_nonneg; nlinarith) (by linarith) (by positivity)
    have a2 : 0 ≤ (N : ℝ) * (R / α) := by positivity
    rw [e, hQ, mul_assoc]; nlinarith
  have hc : (n : ℝ) ≤ (4 * Q) ^ (3 * (p + 1)) := by
    have b1 : (0 : ℝ) ≤ 2 * (2 * H + 1) := by positivity
    have b2 : (0 : ℝ) ≤ 2 * (2 * N + 1) := by positivity
    have b3 : (0 : ℝ) ≤ 2 * R * (N + 1) / α + 3 := by positivity
    calc (n : ℝ) ≤ _ := hn
      _ = (2 * (2 * H + 1) * (2 * (2 * N + 1)) * (2 * R * (N + 1) / α + 3)) ^ (p + 1) := by
          rw [mul_pow (2 * (2 * (H : ℝ) + 1) * (2 * (2 * N + 1))), mul_pow (2 * (2 * (H : ℝ) + 1))]
      _ ≤ (4 * Q * (4 * Q) * (4 * Q)) ^ (p + 1) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul (mul_le_mul h1 h2 b2 (by linarith)) h3 b3 (by positivity)) _
      _ = (4 * Q) ^ (3 * (p + 1)) := by rw [pow_mul]; ring
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log Q := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_log (by norm_num) hQ2
    linarith
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have := Real.log_le_log (by exact_mod_cast hpos) hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    push_cast at this
    nlinarith

theorem lemma_6_5_gen {ιp ιM ιK ιH J : Type*} [Fintype ιp] [Fintype ιM] [Fintype ιK]
    [Fintype ιH] [Fintype J]
    (g : ιM → ιK → (ιp → ℝ) →ᵃ[ℝ] ℝ) (tests : ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ)
    (sel : (ιH → SignType) → ιM → ιK) (Λ : (ιM → ℝ) →ₗ[ℝ] (J → ℝ))
    (cap : Option (J → ℝ)) (R α : ℝ) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ),
          v = lam • (fun s => match cap with
            | none => Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x) θ) s
            | some a => clip (a s) (Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x)
                θ) s))} α 𝒩 ∧
      Real.log 𝒩.card ≤ 9 * (Fintype.card ιp + 1) * Real.log ((Fintype.card ιH +
        Fintype.card ιM + Fintype.card J + 2) * (Fintype.card ιK + 1) * (1 + R / α)) := by
  classical
  let F1 : Bool × ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun bh =>
    if bh.1 then tests bh.2 else -tests bh.2
  let P1 := (univ : Finset (Bool × ιH → Bool)).filter
    (fun β : Bool × ιH → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F1 i θ))
  have hP1 : (P1.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
    have := affine_patterns_card F1
    have hc : Fintype.card (Bool × ιH) = 2 * Fintype.card ιH := by simp [Fintype.card_prod]
    rw [hc] at this
    exact_mod_cast this
  let β1 : (ιp → ℝ) → (Bool × ιH → Bool) := fun θ i => decide (0 ≤ F1 i θ)
  have hβ1 : ∀ θ, β1 θ ∈ P1 := fun θ =>
    Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩
  let σOf : (Bool × ιH → Bool) → ιH → SignType := fun β h =>
    sgnOf (β (true, h)) (β (false, h))
  have hσ : ∀ θ, σOf (β1 θ) = fun h => SignType.sign (tests h θ) := by
    intro θ; funext h
    simp [σOf, β1, F1, sign_eq_sgnOf]
  let ψ : (ιH → SignType) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) := fun σ =>
    (Λ.toAffineMap).comp (AffineMap.pi fun x => g x (sel σ x))
  have hψ : ∀ σ θ, ψ σ θ = Λ (fun x => g x (sel σ x) θ) := fun _ _ => rfl
  have hA2 : (1 : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) :=
    one_le_pow₀ (by have := ((Fintype.card J).cast_nonneg : (0 : ℝ) ≤ Fintype.card J); linarith)
  have hA3 : (0 : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by positivity
  cases cap with
  | none =>
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ => ψ (σOf (β1 θ)) θ)
      (P1.image fun β => ψ (σOf β)) (fun θ => ⟨_, Finset.mem_image_of_mem _ (hβ1 θ), rfl⟩) hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have : ((P1.image fun β => ψ (σOf β)).card : ℝ) ≤ P1.card := by
        exact_mod_cast Finset.card_image_le
      have h0 : (0 : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (this.trans hP1) hA3
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 hA2) hA3
      linarith
  | some a =>
    let coord : J → (J → ℝ) →ᵃ[ℝ] ℝ := fun s => (LinearMap.proj s).toAffineMap
    let F2 : (ιH → SignType) → Bool × J → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun σ bs =>
      if bs.1 then (coord bs.2).comp (ψ σ) - AffineMap.const ℝ (ιp → ℝ) (a bs.2)
      else (coord bs.2).comp (ψ σ) + AffineMap.const ℝ (ιp → ℝ) (a bs.2)
    let P2 := fun σ => (univ : Finset (Bool × J → Bool)).filter
      (fun β : Bool × J → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F2 σ i θ))
    have hP2 : ∀ σ, ((P2 σ).card : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
      intro σ
      have := affine_patterns_card (F2 σ)
      have hc : Fintype.card (Bool × J) = 2 * Fintype.card J := by simp [Fintype.card_prod]
      rw [hc] at this
      exact_mod_cast this
    let Wc : (ιH → SignType) → (Bool × J → Bool) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) :=
      fun σ β => AffineMap.pi fun s =>
        if β (true, s) then AffineMap.const ℝ (ιp → ℝ) (max (-a s) (a s))
        else if β (false, s) then (coord s).comp (ψ σ)
        else AffineMap.const ℝ (ιp → ℝ) (-a s)
    let 𝒦 := P1.biUnion fun β => (P2 (σOf β)).image (Wc (σOf β))
    have h𝒦 : ∀ θ, ∃ W ∈ 𝒦, (fun s => clip (a s) (ψ (σOf (β1 θ)) θ s)) = W θ := by
      intro θ
      set σ := σOf (β1 θ)
      let β2 : Bool × J → Bool := fun i => decide (0 ≤ F2 σ i θ)
      refine ⟨Wc σ β2, Finset.mem_biUnion.mpr ⟨β1 θ, hβ1 θ, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩)⟩, ?_⟩
      funext s
      rw [clip_eq_cases]
      simp [Wc, β2, F2, coord]
      split_ifs <;> rfl
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ s => clip (a s) (ψ (σOf (β1 θ)) θ s))
      𝒦 h𝒦 hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have hK : (𝒦.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
        calc (𝒦.card : ℝ) ≤ ∑ β ∈ P1, (((P2 (σOf β)).image (Wc (σOf β))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _β ∈ P1, ((2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) : ℝ) := Finset.sum_le_sum fun β _ =>
              (Nat.cast_le.mpr Finset.card_image_le).trans (hP2 _)
          _ = P1.card * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hP1 (by positivity)
      exact mul_le_mul_of_nonneg_right hK hA3

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_mass (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    mass (A.pair T ω s) = mass (A.part s.1) / A.m T s.1 := by
  rw [pair, mass_smul, (A.pair_balanced T ω s).mass_eq, mul_one]

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

lemma clip_sub_le {a t N : ℝ} (hN : |N| ≤ a) :
    |clip a t - N| ≤ |t - N| ∧ |clip a t - N| ≤ 2 * a := by
  obtain ⟨h1, h2⟩ := abs_le.mp hN
  unfold clip
  constructor
  · rcases le_total a t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total (-a) t with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h']
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_le]; constructor
    · have := le_max_left (-a) (min a t); linarith
    · have := max_le (by linarith : -a ≤ a) (min_le_left a t); linarith

lemma sq_le_of_two_bounds {E u w A : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hA : |E| ≤ A)
    (huw : |E| ≤ u + w) : E ^ 2 ≤ 2 * u ^ 2 + 2 * A * w := by
  have hA0 : 0 ≤ A := (abs_nonneg E).trans hA
  rw [← sq_abs]
  set e := |E|
  have he : 0 ≤ e := abs_nonneg E
  rcases le_total w A with h | h
  ·
    nlinarith [mul_le_mul huw huw he (by positivity), sq_nonneg (u - w),
      mul_le_mul_of_nonneg_left h hw]
  ·
    nlinarith [mul_le_mul hA hA he hA0, mul_le_mul_of_nonneg_left h hA0]

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

theorem lemma_6_3_metric {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X}
    {αref : ℝ} (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (cs : Fin k → X)
    (β : Fin k → ℝ) (dhat : X → Fin k → ℝ) (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2)
    (hT : 1 ≤ T)
    (hd : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → ∀ i,
      0 ≤ dhat x i - dist x (cs i) ∧
        dhat x i - dist x (cs i) ≤ α * dist x (A.refc x) + α ^ 2 * dist x (cs i)) :
    ∑ s, (clip (2 * A.Φtot / T) (wsum (A.pair T ω s) (dualF dhat β) -
          wsum (A.pair T ω' s) (dualF dhat β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 cs) β) +
          wsum (A.sample T ω') (assignL (powCost 1 cs) β)) / T) -
        A.errVec T 1 ω ω' (powCost 1 cs) β s) ^ 2 ≤ 12 * α ^ 2 ∧
    ∑ s, (clip (2 * A.Φtot / T) (wsum (A.pair T ω s) (dualF dhat β) -
          wsum (A.pair T ω' s) (dualF dhat β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 cs) β) +
          wsum (A.sample T ω') (assignL (powCost 1 cs) β)) / T)) ^ 2 ≤ 12 := by
  set D := powCost 1 cs
  set F := dualF D β
  set Fh := dualF dhat β
  set ℓ := assignL D β
  set S := A.sample T ω
  set S' := A.sample T ω'
  set a : ℝ := 2 * A.Φtot / T
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / T
  have hT0 : 0 < T := by linarith
  have hDnn : ∀ x i, 0 ≤ D x i := fun x i => by simp only [D, powCost, pow_one]; exact dist_nonneg
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hDnn β

  have hpt : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
      0 ≤ Fh x - F x ∧ Fh x - F x ≤ α * dist x (A.refc x) + α ^ 2 * ℓ x := by
    intro x hx
    constructor
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
        fun i => dhat x i + β i
      have h1 : Fh x = dhat x i + β i := hi
      have h2 : F x ≤ D x i + β i := dualF_le D β x i
      have h3 := (hd x hx i).1
      simp only [D, powCost, pow_one] at h2
      linarith
    · obtain ⟨i, hi, hℓi⟩ := exists_assignL D β x
      have h1 : Fh x ≤ dhat x i + β i := dualF_le dhat β x i
      have h2 : D x i + β i = F x := mem_tight.mp hi
      have h3 := (hd x hx i).2
      have h4 : ℓ x = D x i := hℓi
      simp only [D, powCost, pow_one] at h2 h4
      rw [h4]; linarith
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; constructor <;> positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity
  set cs' : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  set ls : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ
  set N : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F
  set Nh : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh
  have hc0 : ∀ s, 0 ≤ cs' s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
  have hcT : ∀ s, cs' s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hls : ∀ s, 0 ≤ ls s := fun s =>
    add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
      (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
  have hsumc : ∑ s, cs' s ≤ A.Φtot := A.sum_cost_div_m_le T
  have hsuml : ∑ s, ls s = wsum S ℓ + wsum S' ℓ - 2 * wsum A.retained ℓ := by
    simp only [ls]; rw [Finset.sum_add_distrib, e1, e2]; ring

  have hN : ∀ s, |N s| ≤ 2 * cs' s := by
    intro s
    have h := pair_diff_le (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) F (dualF_lipschitz cs β) (A.center s.1)
    have c1 := A.pair_cost T ω s
    have c2 := A.pair_cost T ω' s
    simp only [pow_one] at c1 c2
    rw [c1, c2] at h
    simp only [cs']; linarith

  have side : ∀ (w : A.Ω T) s, (∀ x ∈ (A.pair T w s).support,
      ∃ s', x ∈ (A.pair T ω s').support ∨ x ∈ (A.pair T ω' s').support) →
      0 ≤ wsum (A.pair T w s) (fun x => Fh x - F x) ∧
        wsum (A.pair T w s) (fun x => Fh x - F x) ≤
          α * cs' s + α ^ 2 * wsum (A.pair T w s) ℓ := by
    intro w s hw
    constructor
    · exact wsum_nonneg (A.pair_nonneg T w s) fun x hx => (hpt x (hw x hx)).1
    · have c1 := A.pair_cost T w s
      simp only [pow_one] at c1
      calc wsum (A.pair T w s) (fun x => Fh x - F x)
          ≤ wsum (A.pair T w s) (fun x => α * dist x (A.center s.1) + α ^ 2 * ℓ x) := by
            refine wsum_mono (A.pair_nonneg T w s) fun x hx => ?_
            have := (hpt x (hw x hx)).2
            rwa [A.refc_spec s.1 x (A.pair_support T w s hx)] at this
        _ = α * cs' s + α ^ 2 * wsum (A.pair T w s) ℓ := by rw [wsum_lin, c1]
  have hNh : ∀ s, |Nh s - N s| ≤ α * cs' s + α ^ 2 * ls s := by
    intro s
    have s1 := side ω s fun x hx => ⟨s, Or.inl hx⟩
    have s2 := side ω' s fun x hx => ⟨s, Or.inr hx⟩
    have e : Nh s - N s = wsum (A.pair T ω s) (fun x => Fh x - F x) -
        wsum (A.pair T ω' s) (fun x => Fh x - F x) := by
      simp only [Nh, N, wsum_fsub]; ring
    rw [e, abs_le]; simp only [ls]
    have l1 : 0 ≤ α ^ 2 * wsum (A.pair T ω s) ℓ :=
      mul_nonneg (sq_nonneg α) (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
    have l2 : 0 ≤ α ^ 2 * wsum (A.pair T ω' s) ℓ :=
      mul_nonneg (sq_nonneg α) (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
    have l3 : 0 ≤ α * cs' s := mul_nonneg hα0.le (hc0 s)
    constructor <;> nlinarith

  have hEs : ∀ s, (clip a (Nh s) - N s) ^ 2 ≤ 8 * α ^ 2 * (A.Φtot / T) * (cs' s + ls s) := by
    intro s
    have hNa : |N s| ≤ a := (hN s).trans (by simp only [a]; have := hcT s; rw [mul_div_assoc]; linarith)
    obtain ⟨c1, c2⟩ := clip_sub_le (t := Nh s) hNa
    have hb := sq_le_of_two_bounds (mul_nonneg hα0.le (hc0 s)) (mul_nonneg (sq_nonneg α) (hls s))
      c2 (c1.trans (hNh s))
    have hcc : cs' s * cs' s ≤ A.Φtot / T * cs' s := mul_le_mul_of_nonneg_right (hcT s) (hc0 s)
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have : 2 * (α * cs' s) ^ 2 ≤ 2 * α ^ 2 * (A.Φtot / T) * cs' s := by
      nlinarith [mul_le_mul_of_nonneg_left hcc hα2]
    have : 2 * (2 * a) * (α ^ 2 * ls s) = 8 * α ^ 2 * (A.Φtot / T) * ls s := by
      simp only [a]; ring
    have : 0 ≤ α ^ 2 * (A.Φtot / T) * cs' s := by have := hc0 s; positivity
    nlinarith
  have hNs : ∀ s, N s ^ 2 ≤ 4 * (A.Φtot / T) * cs' s := by
    intro s
    have h1 : N s ^ 2 ≤ (2 * cs' s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN s) 2
    have := mul_le_mul_of_nonneg_right (hcT s) (hc0 s)
    nlinarith
  have hsumE : ∑ s, (clip a (Nh s) - N s) ^ 2 ≤ 8 * α ^ 2 * Den := by
    calc ∑ s, (clip a (Nh s) - N s) ^ 2 ≤ ∑ s, 8 * α ^ 2 * (A.Φtot / T) * (cs' s + ls s) :=
          Finset.sum_le_sum fun s _ => hEs s
      _ = 8 * α ^ 2 * (A.Φtot / T) * (∑ s, cs' s + ∑ s, ls s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 * α ^ 2 * (A.Φtot / T) * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by
          refine mul_le_mul_of_nonneg_left (by rw [hsuml]; linarith) (by positivity)
      _ = 8 * α ^ 2 * Den := by simp only [Den]; ring
  have hsumN : ∑ s, N s ^ 2 ≤ 4 * Den := by
    calc ∑ s, N s ^ 2 ≤ ∑ s, 4 * (A.Φtot / T) * cs' s := Finset.sum_le_sum fun s _ => hNs s
      _ = 4 * (A.Φtot / T) * ∑ s, cs' s := by rw [Finset.mul_sum]
      _ ≤ 4 * (A.Φtot / T) * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by gcongr; linarith
      _ = 4 * Den := by simp only [Den]; ring

  have hv : ∀ s, A.errVec T 1 ω ω' D β s = N s / Real.sqrt Den := by
    intro s; simp only [RefClustering.errVec, one_pow, mul_one]; rfl
  have hsq : ∀ y : ℝ, (y / Real.sqrt Den) ^ 2 = y ^ 2 / Den := fun y => by
    rw [div_pow, Real.sq_sqrt hDen.le]
  have hdiff : ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 =
      (∑ s, (clip a (Nh s) - N s) ^ 2) / Den := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv, div_sub_div_same, hsq]
  have hfirst : ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 ≤
      8 * α ^ 2 := by
    rw [hdiff, div_le_iff₀ hDen]; exact hsumE
  have hvnorm : ∑ s, (A.errVec T 1 ω ω' D β s) ^ 2 ≤ 4 := by
    simp only [hv, hsq]
    rw [← Finset.sum_div, div_le_iff₀ hDen]; exact hsumN
  refine ⟨hfirst.trans (by nlinarith [sq_nonneg α]), ?_⟩
  calc ∑ s, (clip a (Nh s) / Real.sqrt Den) ^ 2
      ≤ ∑ s, (2 * (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 +
          2 * (A.errVec T 1 ω ω' D β s) ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        nlinarith [sq_nonneg (clip a (Nh s) / Real.sqrt Den - 2 * A.errVec T 1 ω ω' D β s)]
    _ = 2 * ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 +
          2 * ∑ s, (A.errVec T 1 ω ω' D β s) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (8 * α ^ 2) + 2 * 4 := by gcongr
    _ ≤ 12 := by nlinarith

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma pair_support_card (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support.card ≤ 2 :=
  (Finset.card_le_card Finsupp.support_smul).trans (A.pair_balanced T ω s).card_le

lemma card_pairs_le (T : ℝ) (hT : 0 ≤ T) : (Fintype.card (A.Pairs T) : ℝ) ≤ T + k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  push_cast
  rcases Nat.eq_zero_or_pos A.κ with h0 | hpos
  · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hΦt := A.Φtot_pos_of ⟨0, hpos⟩
    have h1 : ∀ j, (A.m T j : ℝ) ≤ T * A.Φ j / A.Φtot + 1 := fun j =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (A.Φ_pos j).le) hΦt.le)).le
    calc ∑ j, (A.m T j : ℝ) ≤ ∑ j, (T * A.Φ j / A.Φtot + 1) := Finset.sum_le_sum fun j _ => h1 j
      _ = T + A.κ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          have : ∑ j, A.Φ j = A.Φtot := rfl
          rw [this, mul_div_assoc, div_self hΦt.ne', mul_one]
          simp
      _ ≤ T + k := by
          have : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
          linarith

noncomputable def pairPts (T : ℝ) (ω ω' : A.Ω T) : Finset X := by
  classical exact univ.biUnion fun s : A.Pairs T => (A.pair T ω s).support ∪ (A.pair T ω' s).support

lemma mem_pairPts (T : ℝ) (ω ω' : A.Ω T) (x : X)
    (hx : ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) :
    x ∈ A.pairPts T ω ω' := by
  classical
  obtain ⟨s, hs⟩ := hx
  unfold pairPts
  exact Finset.mem_biUnion.mpr ⟨s, mem_univ _, Finset.mem_union.mpr hs⟩

lemma pairPts_card (T : ℝ) (ω ω' : A.Ω T) (hT : 0 ≤ T) :
    ((A.pairPts T ω ω').card : ℝ) ≤ 4 * (T + k) := by
  classical
  have h1 : (A.pairPts T ω ω').card ≤ ∑ s : A.Pairs T,
      ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card := by
    unfold pairPts; exact Finset.card_biUnion_le
  have h2 : ∀ s : A.Pairs T, ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card ≤ 4 :=
    fun s => (Finset.card_union_le _ _).trans (by
      have := A.pair_support_card T ω s; have := A.pair_support_card T ω' s; omega)
  have h3 : (A.pairPts T ω ω').card ≤ 4 * Fintype.card (A.Pairs T) := by
    refine h1.trans ?_
    calc _ ≤ ∑ _s : A.Pairs T, 4 := Finset.sum_le_sum fun s _ => h2 s
      _ = 4 * Fintype.card (A.Pairs T) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h4 := A.card_pairs_le T hT
  have : ((A.pairPts T ω ω').card : ℝ) ≤ 4 * Fintype.card (A.Pairs T) := by exact_mod_cast h3
  linarith
end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

noncomputable def gAff (bval eval : Fin k → ιM → ℝ) (x : ιM) (j : Fin k × Bool) :
    (Fin k ⊕ Fin k → ℝ) →ᵃ[ℝ] ℝ :=
  if j.2 then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inr j.1)).toAffineMap +
      AffineMap.const ℝ _ (bval j.1 x + eval j.1 x)
  else (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inl j.1) +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inr j.1)).toAffineMap +
      AffineMap.const ℝ _ (eval j.1 x)

lemma gAff_apply (bval eval : Fin k → ιM → ℝ) (x : ιM) (j : Fin k × Bool)
    (θ : Fin k ⊕ Fin k → ℝ) :
    gAff bval eval x j θ = if j.2 then θ (Sum.inr j.1) + (bval j.1 x + eval j.1 x)
      else θ (Sum.inl j.1) + θ (Sum.inr j.1) + eval j.1 x := by
  unfold gAff; split_ifs <;> simp

noncomputable def tests (bval eval : Fin k → ιM → ℝ)
    (h : ιM × (Fin k × Bool) × (Fin k × Bool)) : (Fin k ⊕ Fin k → ℝ) →ᵃ[ℝ] ℝ :=
  gAff bval eval h.1 h.2.1 - gAff bval eval h.1 h.2.2

def cand (σ : ιM × (Fin k × Bool) × (Fin k × Bool) → SignType) (x : ιM) (i : Fin k) :
    Fin k × Bool := (i, decide (σ (x, (i, true), (i, false)) ≠ -1))

open Classical in

noncomputable def sel [NeZero k] (σ : ιM × (Fin k × Bool) × (Fin k × Bool) → SignType)
    (x : ιM) : Fin k × Bool :=
  cand σ x (if h : ∃ i0, ∀ i, σ (x, cand σ x i, cand σ x i0) ≠ -1 then h.choose else 0)

lemma sign_ne_neg_one {t : ℝ} : SignType.sign t ≠ -1 ↔ 0 ≤ t := by
  rw [Ne, sign_eq_neg_one_iff, not_lt]

lemma cand_val (bval eval : Fin k → ιM → ℝ) (θ : Fin k ⊕ Fin k → ℝ) (x : ιM) (i : Fin k) :
    gAff bval eval x (cand (fun h => SignType.sign (tests bval eval h θ)) x i) θ =
      max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x := by
  have e1 : gAff bval eval x (i, true) θ = θ (Sum.inr i) + (bval i x + eval i x) := by
    rw [gAff_apply]; rfl
  have e2 : gAff bval eval x (i, false) θ = θ (Sum.inl i) + θ (Sum.inr i) + eval i x := by
    rw [gAff_apply]; rfl
  have hs : SignType.sign (tests bval eval (x, (i, true), (i, false)) θ) ≠ -1 ↔
      θ (Sum.inl i) ≤ bval i x := by
    rw [sign_ne_neg_one]
    simp only [tests, AffineMap.coe_sub, Pi.sub_apply, e1, e2]
    constructor <;> intro h <;> linarith
  unfold cand
  by_cases h : θ (Sum.inl i) ≤ bval i x
  · rw [decide_eq_true (hs.mpr h), e1, max_eq_right h]; ring
  · rw [decide_eq_false (mt hs.mp h), e2, max_eq_left (le_of_not_ge h)]

lemma sel_val [NeZero k] (bval eval : Fin k → ιM → ℝ) (θ : Fin k ⊕ Fin k → ℝ) (x : ιM) :
    gAff bval eval x (sel (fun h => SignType.sign (tests bval eval h θ)) x) θ =
      univ.inf' univ_nonempty fun i =>
        max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x := by
  classical
  set σ := fun h => SignType.sign (tests bval eval h θ)
  set mv := fun i => max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x
  have key : ∀ i i0, σ (x, cand σ x i, cand σ x i0) ≠ -1 ↔ mv i0 ≤ mv i := by
    intro i i0
    have := cand_val bval eval θ x i
    have h0 := cand_val bval eval θ x i0
    simp only [σ, tests, AffineMap.coe_sub, Pi.sub_apply, sign_ne_neg_one] at this h0 ⊢
    rw [this, h0, sub_nonneg]
  have hex : ∃ i0, ∀ i, σ (x, cand σ x i, cand σ x i0) ≠ -1 := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ mv univ_nonempty
    exact ⟨i0, fun i => (key i i0).mpr (hi0 i (mem_univ i))⟩
  unfold sel
  rw [dif_pos hex, cand_val]
  have hc := hex.choose_spec
  refine le_antisymm (Finset.le_inf' _ _ fun i _ => (key i _).mp (hc i)) (Finset.inf'_le _ (mem_univ _))

lemma bound_72 {k q : ℕ} (hk : 1 ≤ k) {T α Cs : ℝ} (hT : 1 ≤ T) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) {QB Q2 P1 lB lN : ℝ} (hQB0 : 0 < QB) (hQB : QB ≤ 640 * (T + k) / α ^ 2)
    (hQ21 : 1 ≤ Q2) (hQ2 : Q2 ≤ 594 * k ^ 3 * (T + k) / α) (hP1 : P1 ≤ 2 * k + 1)
    (hB : lB ≤ Cs * (q + 1) * Real.log QB) (hN : lN ≤ 9 * P1 * Real.log Q2) :
    k * lB + lN ≤ (7 * Cs + 216) * k * (q + 1) * Real.log (2 * (T + k) * k / α) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := T + k with ht
  have ht2 : 2 ≤ t := by linarith
  set a : ℝ := 1 / α with ha
  have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hα0]; linarith
  set Z : ℝ := 2 * t * k / α with hZ
  have hZa : Z = 2 * t * k * a := by rw [hZ, ha]; ring
  have hZ4 : 4 ≤ Z := by
    rw [hZa]
    have h1 : 4 ≤ 2 * t * k := by nlinarith
    have : 0 ≤ 2 * t * k := by positivity
    nlinarith
  have hZ5 : 1024 ≤ Z ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hZ4 5
    norm_num at this; linarith
  have hL : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)

  have hQBZ : QB ≤ Z ^ 7 := by
    have h1 : 640 * t / α ^ 2 = 640 * (t * a ^ 2) := by rw [ha]; field_simp
    have h2 : t * a ^ 2 ≤ Z ^ 2 := by
      rw [hZa]
      have : 1 ≤ 4 * t * k ^ 2 := by nlinarith
      have hta : 0 ≤ t * a ^ 2 := by positivity
      nlinarith
    have h3 : 0 ≤ t * a ^ 2 := by positivity
    calc QB ≤ 640 * (t * a ^ 2) := by rw [← h1]; exact hQB
      _ ≤ Z ^ 5 * Z ^ 2 := mul_le_mul (by linarith) h2 h3 (by positivity)
      _ = Z ^ 7 := by ring
  have hQ2Z : Q2 ≤ Z ^ 8 := by
    have h1 : 594 * (k : ℝ) ^ 3 * t / α = 594 * (k ^ 3 * t * a) := by rw [ha]; field_simp
    have h2 : (k : ℝ) ^ 3 * t * a ≤ Z ^ 3 := by
      rw [hZa]
      have e : (2 * t * k * a) ^ 3 = 8 * t ^ 2 * a ^ 2 * (k ^ 3 * t * a) := by ring
      rw [e]
      have h4 : (1 : ℝ) ≤ t ^ 2 * a ^ 2 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
      have : 1 ≤ 8 * t ^ 2 * a ^ 2 := by linarith
      have h0 : 0 ≤ (k : ℝ) ^ 3 * t * a := by positivity
      nlinarith
    have h3 : 0 ≤ (k : ℝ) ^ 3 * t * a := by positivity
    calc Q2 ≤ 594 * (k ^ 3 * t * a) := by rw [← h1]; exact hQ2
      _ ≤ Z ^ 5 * Z ^ 3 := mul_le_mul (by linarith) h2 h3 (by positivity)
      _ = Z ^ 8 := by ring
  have hlQB : Real.log QB ≤ 7 * Real.log Z := by
    have e := Real.log_pow Z 7; push_cast at e
    rw [← e]; exact Real.log_le_log hQB0 hQBZ
  have hlQ2 : Real.log Q2 ≤ 8 * Real.log Z := by
    have e := Real.log_pow Z 8; push_cast at e
    rw [← e]; exact Real.log_le_log (by linarith) hQ2Z
  have hlQ20 : 0 ≤ Real.log Q2 := Real.log_nonneg hQ21
  have hq : (0 : ℝ) ≤ q + 1 := by positivity
  have e1 : k * lB ≤ k * (Cs * (q + 1) * (7 * Real.log Z)) := by
    refine mul_le_mul_of_nonneg_left (hB.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hlQB (by positivity)
  have e2 : lN ≤ 9 * (2 * k + 1) * (8 * Real.log Z) := by
    refine hN.trans ?_
    calc 9 * P1 * Real.log Q2 ≤ 9 * (2 * k + 1) * Real.log Q2 :=
          mul_le_mul_of_nonneg_right (by linarith) hlQ20
      _ ≤ _ := mul_le_mul_of_nonneg_left hlQ2 (by positivity)
  have e3 : 9 * (2 * (k : ℝ) + 1) * (8 * Real.log Z) ≤ 216 * k * (q + 1) * Real.log Z := by
    have c : 9 * (2 * (k : ℝ) + 1) * 8 ≤ 216 * k * (q + 1) := by
      have : (0 : ℝ) ≤ q := by positivity
      have : (216 : ℝ) * k ≤ 216 * k * (q + 1) := by nlinarith
      linarith
    calc 9 * (2 * (k : ℝ) + 1) * (8 * Real.log Z) = (9 * (2 * (k : ℝ) + 1) * 8) * Real.log Z := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c hL
  have : (7 * Cs + 216) * k * (q + 1) * Real.log Z =
      k * (Cs * (q + 1) * (7 * Real.log Z)) + 216 * k * (q + 1) * Real.log Z := by ring
  linarith

end L72

set_option maxHeartbeats 1000000 in

theorem cover_of_estimates {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X}
    {αref : ℝ} (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ) (hT : 1 ≤ T)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (𝓑 : Finset ((X → ℝ) × (X → ℝ)))
    (h𝓑 : ∀ c : X, ∃ be ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ A.pairPts T ω ω',
      0 ≤ max u (be.1 x) + be.2 x - dist x c ∧
        max u (be.1 x) + be.2 x - dist x c ≤ α / 8 * dist x (A.refc x) + (α / 8) ^ 2 * dist x c) :
    ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
      Real.log 𝒩.card ≤ k * Real.log 𝓑.card + 9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  set S : Finset X := A.pairPts T ω ω' with hS
  have hmemS : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → x ∈ S :=
    A.mem_pairPts T ω ω'
  have hSω : ∀ s, (A.pair T ω s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inl hx⟩
  have hSω' : ∀ s, (A.pair T ω' s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inr hx⟩
  have hPcard := A.card_pairs_le T (by linarith)
  have hScard : (S.card : ℝ) ≤ 4 * (T + k) := A.pairPts_card T ω ω' (by linarith)
  set a : ℝ := 2 * A.Φtot / T with ha
  let Λ : ({x // x ∈ S} → ℝ) →ₗ[ℝ] (A.Pairs T → ℝ) :=
    Matrix.mulVecLin (fun s (x : {x // x ∈ S}) => A.pair T ω s x - A.pair T ω' s x)
  have hΛ : ∀ (f : X → ℝ) s, Λ (fun x => f x) s =
      wsum (A.pair T ω s) f - wsum (A.pair T ω' s) f := by
    intro f s
    rw [wsum_eq_sum_of_subset _ f (hSω s), wsum_eq_sum_of_subset _ f (hSω' s),
      ← Finset.sum_sub_distrib]
    simp only [Λ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => by ring
  let bval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.1 x
  let eval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.2 x
  choose 𝒩b h𝒩b using fun bv : Fin k → 𝓑 =>
    lemma_6_5_gen (L72.gAff (bval bv) (eval bv)) (L72.tests (bval bv) (eval bv)) L72.sel Λ
      (some fun _ => a) 4 (α / 2) (by positivity) (by norm_num)
  refine ⟨univ.biUnion 𝒩b, ?_, ?_⟩
  · rintro v ⟨C, β, rfl⟩
    choose bsel hbsel usel husel using fun i => h𝓑 (C i)
    let bv : Fin k → 𝓑 := fun i => ⟨bsel i, hbsel i⟩
    let dhat : X → Fin k → ℝ := fun x i => max (usel i) ((bsel i).1 x) + (bsel i).2 x
    have h63 := lemma_6_3_metric A T ω ω' C β dhat (α / 8) (by positivity) (by linarith) hT
      (fun x hx i => (husel i).2 x (hmemS x hx))
    set Den : ℝ := A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 C) β) +
          wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T with hDen
    let vt : A.Pairs T → ℝ := fun s => clip a (wsum (A.pair T ω s) (dualF dhat β) -
      wsum (A.pair T ω' s) (dualF dhat β)) / Real.sqrt Den
    have h63a : ∑ s, (vt s - A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2 ≤ 12 * (α / 8) ^ 2 :=
      h63.1
    have h63b : ∑ s, vt s ^ 2 ≤ 12 := h63.2
    have hsel : ∀ θ : Fin k ⊕ Fin k → ℝ, θ = Sum.elim usel β →
        (fun x : {x // x ∈ S} => L72.gAff (bval bv) (eval bv) x
          (L72.sel (fun h => SignType.sign (L72.tests (bval bv) (eval bv) h θ)) x) θ) =
        fun x : {x // x ∈ S} => dualF dhat β x := by
      rintro θ rfl
      funext x
      rw [L72.sel_val]
      simp only [dualF, dhat, bval, eval, bv, Sum.elim_inl, Sum.elim_inr]
      congr 1; funext i; ring
    obtain ⟨u, hu, hvu⟩ := (h𝒩b bv).1 vt ⟨by linarith, Sum.elim usel β, (Real.sqrt Den)⁻¹, by
      funext s
      show vt s = (Real.sqrt Den)⁻¹ * clip a (Λ (fun x => L72.gAff (bval bv) (eval bv) x
          (L72.sel (fun h => SignType.sign (L72.tests (bval bv) (eval bv) h (Sum.elim usel β))) x)
            (Sum.elim usel β)) s)
      rw [hsel _ rfl, hΛ (dualF dhat β) s]
      exact div_eq_inv_mul _ _⟩
    refine ⟨u, Finset.mem_biUnion.mpr ⟨bv, mem_univ _, hu⟩, ?_⟩
    set w := A.errVec T 1 ω ω' (powCost 1 C) β
    calc ∑ s, (w s - u s) ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * (vt s - u s) ^ 2) :=
          Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg ((vt s - u s) + (vt s - w s))]
      _ = 2 * ∑ s, (vt s - w s) ^ 2 + 2 * ∑ s, (vt s - u s) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (12 * (α / 8) ^ 2) + 2 * (α / 2) ^ 2 := by gcongr
      _ ≤ α ^ 2 := by nlinarith
  · have hBN := fun bv => (h𝒩b bv).2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool] at hBN
    push_cast at hBN
    set nS : ℝ := (S.card : ℝ) with hnS
    set nP : ℝ := (Fintype.card (A.Pairs T) : ℝ) with hnP
    set Q2 : ℝ := (nS * (k * 2 * (k * 2)) + nS + nP + 2) * (k * 2 + 1) * (1 + 4 / (α / 2))
      with hQ2
    set BN : ℝ := 9 * ((k : ℝ) + k + 1) * Real.log Q2 with hBNdef
    have hcardb : ∀ bv, ((𝒩b bv).card : ℝ) ≤ Real.exp BN := fun bv => by
      rcases Nat.eq_zero_or_pos (𝒩b bv).card with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
      · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp (hBN bv)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnS0 : 0 ≤ nS := Nat.cast_nonneg _
    have hnP0 : 0 ≤ nP := Nat.cast_nonneg _
    have hF1 : nS * (k * 2 * (k * 2)) + nS + nP + 2 ≤ 22 * k ^ 2 * (T + k) := by
      have hk2 : (1 : ℝ) ≤ k ^ 2 := by nlinarith
      have hTk : 0 ≤ T + k := by linarith
      have a1 : nS * (k * 2 * (k * 2)) ≤ 4 * (T + k) * (4 * k ^ 2) := by
        rw [show (k : ℝ) * 2 * (k * 2) = 4 * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hScard (by positivity)
      have a2 : T + k ≤ k ^ 2 * (T + k) := le_mul_of_one_le_left hTk hk2
      have e1 : 4 * (T + k) * (4 * (k : ℝ) ^ 2) = 16 * (k ^ 2 * (T + k)) := by ring
      have e2 : 22 * (k : ℝ) ^ 2 * (T + k) = 22 * (k ^ 2 * (T + k)) := by ring
      linarith only [a1, a2, e1, e2, hScard, hPcard, hT, hk1]
    have hF3 : 1 + 4 / (α / 2) ≤ 9 / α := by
      have e : 4 / (α / 2) = 8 / α := by field_simp; ring
      rw [e]
      have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have e2 : 9 / α = 1 / α + 8 / α := by ring
      linarith
    have hQ2le : Q2 ≤ 594 * k ^ 3 * (T + k) / α := by
      have hF2 : (k : ℝ) * 2 + 1 ≤ 3 * k := by linarith
      calc Q2 ≤ 22 * k ^ 2 * (T + k) * (3 * k) * (9 / α) :=
            mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (by positivity)) hF3
              (by positivity) (by positivity)
        _ = 594 * k ^ 3 * (T + k) / α := by ring
    have hQ21 : 1 ≤ Q2 := by
      have h1 : 1 ≤ nS * (k * 2 * (k * 2)) + nS + nP + 2 := by
        have : 0 ≤ nS * (k * 2 * (k * 2)) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ k * 2 + 1 := by linarith
      have h3 : (1 : ℝ) ≤ 1 + 4 / (α / 2) := by
        have : 0 ≤ 4 / (α / 2) := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hlogQ : Real.log Q2 ≤ Real.log (594 * k ^ 3 * (T + k) / α) :=
      Real.log_le_log (by linarith) hQ2le
    have hlogQ0 : 0 ≤ Real.log Q2 := Real.log_nonneg hQ21
    have hBNle : BN ≤ 9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
      have : 9 * ((k : ℝ) + k + 1) = 9 * (2 * k + 1) := by ring
      rw [hBNdef, this]
      exact mul_le_mul_of_nonneg_left hlogQ (by positivity)
    have hRHS0 : 0 ≤ k * Real.log 𝓑.card +
        9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
      have := Real.log_natCast_nonneg 𝓑.card
      have : 0 ≤ Real.log (594 * k ^ 3 * (T + k) / α) := hlogQ0.trans hlogQ
      positivity
    rcases Nat.eq_zero_or_pos (univ.biUnion 𝒩b).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS0
    have hB1 : 1 ≤ 𝓑.card := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨bv0, -, -⟩ := Finset.mem_biUnion.mp hu
      exact Finset.card_pos.mpr ⟨_, (bv0 0).2⟩
    have h1 : ((univ.biUnion 𝒩b).card : ℝ) ≤ (𝓑.card : ℝ) ^ k * Real.exp BN := by
      calc ((univ.biUnion 𝒩b).card : ℝ) ≤ ∑ bv, ((𝒩b bv).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _bv : Fin k → 𝓑, Real.exp BN := Finset.sum_le_sum fun bv _ => hcardb bv
        _ = (𝓑.card : ℝ) ^ k * Real.exp BN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hBpos : (0 : ℝ) < 𝓑.card := by exact_mod_cast hB1
    calc Real.log (univ.biUnion 𝒩b).card ≤ Real.log ((𝓑.card : ℝ) ^ k * Real.exp BN) :=
          Real.log_le_log (by exact_mod_cast hpos) h1
      _ = k * Real.log 𝓑.card + BN := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in

theorem lemma_7_2 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q k : ℕ) [NeZero k],
    (HasDoublingDim X q ∨ HasDistPseudoDim X q) →
    ∀ (P : WSet X) (αref : ℝ) (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ),
      1 ≤ T → 0 < α → α ≤ 1 →
      ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ C * k * (q + 1) * Real.log (2 * (T + k) * k / α) := by
  obtain ⟨C1, hC1, h73⟩ := lemma_7_3
  obtain ⟨C2, hC2, h83⟩ := lemma_8_3
  set Cs := max C1 C2 with hCs
  have hCs0 : 0 < Cs := lt_max_of_lt_left hC1
  refine ⟨7 * Cs + 216, by positivity, ?_⟩
  intro X _ q k _ hdim P αref A T ω ω' α hT hα0 hα1
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  set S : Finset X := A.pairPts T ω ω' with hS
  have hScard : (S.card : ℝ) ≤ 4 * (T + k) := A.pairPts_card T ω ω' (by linarith)
  set ρ : ℝ := (α / 8) ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 / 2 := by
    have h1 : α / 8 ≤ 1 / 8 := by linarith
    have h2 : (α / 8) ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((1 : ℝ) / 8) ^ 2 = 1 / 64 := by norm_num
    rw [hρ]; linarith
  obtain ⟨𝓑, -, h𝓑card, h𝓑⟩ : ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤ Cs * (q + 1) * Real.log (2 * (S.card + 1) / ρ) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
    have hlog : 0 ≤ ((q : ℝ) + 1) * Real.log (2 * (S.card + 1) / ρ) := by
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hρ0]
      have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith
    rcases hdim with hd | hd
    · obtain ⟨𝓑, h1, h2, h3⟩ := h73 X q hd S ρ hρ0 hρ1
      refine ⟨𝓑, h1, h2.trans ?_, h3⟩
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
    · obtain ⟨𝓑, h1, h2, h3⟩ := h83 X q hd S ρ hρ0 hρ1
      refine ⟨𝓑, h1, h2.trans ?_, h3⟩
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
  obtain ⟨𝒩, hnet, hlog⟩ := cover_of_estimates A T ω ω' α hT hα0 hα1
    (𝓑.image fun b => (b, 0)) (fun c => by
      obtain ⟨b, hb, u, hu, hbu⟩ := h𝓑 c
      refine ⟨(b, 0), Finset.mem_image_of_mem _ hb, u, hu, fun x hx => ?_⟩
      obtain ⟨l1, l2⟩ := hbu x hx
      have hr : 0 ≤ α / 8 * dist x (A.refc x) := mul_nonneg (by positivity) dist_nonneg
      have hd0 : 0 ≤ dist x c := dist_nonneg
      simp only [Pi.zero_apply, add_zero]
      constructor
      · linarith
      · have : max u (b x) - dist x c ≤ ρ * dist x c := by linarith
        rw [hρ] at this; linarith)
  refine ⟨𝒩, hnet, hlog.trans ?_⟩
  have hlB : Real.log ((𝓑.image fun b => ((b, 0) : (X → ℝ) × (X → ℝ))).card : ℕ) ≤
      Real.log 𝓑.card := log_nat_mono Finset.card_image_le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQB : 2 * ((S.card : ℝ) + 1) / ρ ≤ 640 * (T + k) / α ^ 2 := by
    have e : 2 * ((S.card : ℝ) + 1) / ρ = 128 * (S.card + 1) / α ^ 2 := by
      rw [hρ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
  have hQ21 : (1 : ℝ) ≤ 594 * k ^ 3 * (T + k) / α := by
    rw [le_div_iff₀ hα0]
    have : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hk1
    nlinarith
  exact L72.bound_72 hk hT hα0 hα1 hCs0.le (by positivity) hQB hQ21 le_rfl (by linarith)
    (hlB.trans h𝓑card) le_rfl

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

open CapCoreset
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q k : ℕ) [NeZero k],
    (HasDoublingDim X q ∨ HasDistPseudoDim X q) →
    ∀ (P : WSet X) (αref : ℝ) (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ),
      1 ≤ T → 0 < α → α ≤ 1 →
      ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ C * k * (q + 1) * Real.log (2 * (T + k) * k / α) := by
  exact CapCoreset.lemma_7_2
