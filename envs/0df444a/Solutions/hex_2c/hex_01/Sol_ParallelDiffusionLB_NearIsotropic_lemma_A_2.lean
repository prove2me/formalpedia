-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:05:43.319968+00:00
-- url     : https://prove2.me/submissions/e72cb957-4962-44c6-9a34-5d30c6f5db7a

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_75.hex_c5.Thm_ParallelDiffusionLB_NearIsotropic_infra_layout_join

open Finset

namespace F10

/-- Sum over a piFinset of a function of one coordinate. -/
theorem sum_piFinset_coord {ι α M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [AddCommMonoid M] (S : ι → Finset α) (j : ι) (Φ : α → M) :
    ∑ y ∈ Fintype.piFinset S, Φ (y j) = (∏ i ∈ univ.erase j, #(S i)) • ∑ a ∈ S j, Φ a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y j) (t := S j)
    (fun y hy => Fintype.mem_piFinset.1 hy j)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.1 hy).2])]
  rw [Finset.sum_const, Fintype.card_filter_piFinset_eq_of_mem S j ha]

/-- Cross terms over a piFinset vanish if one factor sums to zero. -/
theorem sum_piFinset_two {ι α M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [AddCommGroup M] [Module ℝ M] (S : ι → Finset α) (j j' : ι) (hjj : j ≠ j')
    (f : α → ℝ) (Ψ : α → M) (hΨ : ∑ b ∈ S j', Ψ b = 0) :
    ∑ y ∈ Fintype.piFinset S, f (y j) • Ψ (y j') = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y j') (t := S j')
    (fun y hy => Fintype.mem_piFinset.1 hy j')]
  have key : ∀ b ∈ S j', ∑ y ∈ Fintype.piFinset S with y j' = b, f (y j) • Ψ (y j') =
      ((∏ i ∈ univ.erase j, (if i = j' then 1 else #(S i)) : ℕ) • ∑ a ∈ S j, f a) • Ψ b := by
    intro b hb
    rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq S j' hb]
    have h1 : ∀ y ∈ Fintype.piFinset (Function.update S j' {b}), f (y j) • Ψ (y j') =
        f (y j) • Ψ b := by
      intro y hy
      have := Fintype.mem_piFinset.1 hy j'
      simp only [Function.update_self, Finset.mem_singleton] at this
      rw [this]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, sum_piFinset_coord]
    congr 2
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      by_cases h : i = j'
      · subst h; simp
      · simp [h]
    · simp [Function.update_of_ne hjj]
  rw [Finset.sum_congr rfl key, ← Finset.smul_sum, hΨ, smul_zero]

end F10


open Finset

namespace F10

theorem card_superset {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (A : Finset α)
    (hA : #A ≤ n) :
    #{S ∈ powersetCard n (univ : Finset α) | A ⊆ S} = #(powersetCard (n - #A) (univ \ A)) := by
  refine Finset.card_nbij' (fun S => S \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨Finset.sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hS.2, hS.1]
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    have hd : Disjoint T A := by
      rw [Finset.disjoint_left]; intro a ha haA
      have := hT.1 ha; simp [haA] at this
    refine ⟨?_, subset_union_right⟩
    rw [card_union_of_disjoint hd, hT.2]; omega
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    simp [Finset.sdiff_union_of_subset hS.2]
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    have hd : Disjoint T A := by
      rw [Finset.disjoint_left]; intro a ha haA
      have := hT.1 ha; simp [haA] at this
    simp [Finset.union_sdiff_cancel_right hd]

theorem card_superset_gt {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (A : Finset α)
    (hA : n < #A) :
    #{S ∈ powersetCard n (univ : Finset α) | A ⊆ S} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hAS
  have := Finset.card_le_card hAS
  rw [(mem_powersetCard.1 hS).2] at this; omega

/-- The count of n-subsets containing A depends only on #A. -/
noncomputable def cnt (α : Type*) [Fintype α] [DecidableEq α] (n k : ℕ) : ℕ :=
  if k ≤ n then (Fintype.card α - k).choose (n - k) else 0

theorem card_superset_eq {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (A : Finset α) :
    #{S ∈ powersetCard n (univ : Finset α) | A ⊆ S} = cnt α n #A := by
  unfold cnt
  split_ifs with h
  · rw [card_superset n A h, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]
  · exact card_superset_gt n A (by omega)

theorem var_bound {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (hn : 1 ≤ n)
    (f : α → ℝ) (hf2 : ∀ y, f y ^ 2 = 1) (hf0 : ∑ y, f y = 0) :
    ∑ S ∈ powersetCard n (univ : Finset α), (∑ y ∈ S, f y) ^ 2 ≤
      n * #(powersetCard n (univ : Finset α)) := by
  classical
  set P := powersetCard n (univ : Finset α)
  have hexp : ∀ S : Finset α, (∑ y ∈ S, f y) ^ 2 =
      ∑ y, ∑ y', (if y ∈ S ∧ y' ∈ S then f y * f y' else 0) := by
    intro S
    rw [sq, Finset.sum_mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    simp only [Finset.filter_mem_eq_inter, univ_inter]
    rw [Finset.sum_eq_zero (s := filter (fun x => x ∉ S) univ) (fun y hy => by
      simp only [mem_filter] at hy; simp [hy.2]), add_zero]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    simp only [Finset.filter_mem_eq_inter, univ_inter]
    rw [Finset.sum_eq_zero (s := filter (fun x => x ∉ S) univ) (fun y' hy' => by
      simp only [mem_filter] at hy'; simp [hy'.2]), add_zero]
    refine Finset.sum_congr rfl (fun y' hy' => ?_)
    simp [hy, hy']
  have N : ∀ y y' : α, ((#{S ∈ P | y ∈ S ∧ y' ∈ S} : ℕ) : ℝ) =
      (cnt α n 2 : ℝ) + ((cnt α n 1 : ℝ) - cnt α n 2) * (if y = y' then 1 else 0) := by
    intro y y'
    have : ({S ∈ P | y ∈ S ∧ y' ∈ S} : Finset _) = {S ∈ P | ({y, y'} : Finset α) ⊆ S} := by
      ext S; simp [Finset.insert_subset_iff]
    rw [this, card_superset_eq]
    by_cases h : y = y'
    · subst h; simp
    · rw [Finset.card_pair h]; simp [h]
  calc ∑ S ∈ P, (∑ y ∈ S, f y) ^ 2
      = ∑ y, ∑ y', f y * f y' * (#{S ∈ P | y ∈ S ∧ y' ∈ S} : ℕ) := by
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ = (cnt α n 2 : ℝ) * (∑ y, f y) ^ 2 + ((cnt α n 1 : ℝ) - cnt α n 2) * ∑ y, f y ^ 2 := by
        have inner : ∀ y, ∑ y', f y * f y' * (((cnt α n 2 : ℕ) : ℝ) +
            (((cnt α n 1 : ℕ) : ℝ) - ((cnt α n 2 : ℕ) : ℝ)) * (if y = y' then 1 else 0)) =
            (cnt α n 2 : ℝ) * (f y * ∑ y', f y') + ((cnt α n 1 : ℝ) - cnt α n 2) * f y ^ 2 := by
          intro y
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun y' _ => by ring)
          · rw [Finset.sum_eq_single y]
            · simp; ring
            · intro b _ hb; simp [Ne.symm hb]
            · simp
        simp_rw [N, inner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ (cnt α n 1 : ℝ) * Fintype.card α := by
        rw [hf0]; simp only [hf2, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
        have : (0 : ℝ) ≤ cnt α n 2 := Nat.cast_nonneg _
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    _ = n * #P := by
        unfold cnt
        rw [if_pos hn, card_powersetCard, card_univ]
        rcases Nat.lt_or_ge (Fintype.card α) n with hlt | hge
        · rw [Nat.choose_eq_zero_of_lt hlt]
          rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
          · simp [h0]
          · rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card α - 1 < n - 1)]; simp
        · obtain ⟨M, hM⟩ : ∃ M, Fintype.card α = M + 1 := ⟨Fintype.card α - 1, by omega⟩
          obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [hM, hk]
          simp only [Nat.add_sub_cancel]
          have := Nat.add_one_mul_choose_eq M k
          push_cast
          rw [mul_comm]
          exact_mod_cast (by linarith [this] : (M + 1) * M.choose k = (k + 1) * (M + 1).choose (k + 1))
end F10


open Finset MeasureTheory
open scoped RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

namespace F10

theorem vertex_apply {m : ℕ} (y : Cube m) (i : Fin m) :
    (vertex y) i = if y i then 1 else -1 := by
  simp [vertex]

theorem inner_E {m : ℕ} (x w : E m) : ⟪x, w⟫ = ∑ i, x i * w i := by
  simp [PiLp.inner_apply, mul_comm]

def flipE {m : ℕ} (a : Fin m) : Cube m ≃ Cube m :=
  Function.Involutive.toPerm (fun y => Function.update y a (!y a))
    (fun y => by funext i; by_cases h : i = a <;> simp [Function.update, h])

theorem flip_apply_self {m : ℕ} (a : Fin m) (y : Cube m) : flipE a y a = !y a := by
  show Function.update y a (!y a) a = !y a
  simp

theorem flip_apply_ne {m : ℕ} (a b : Fin m) (h : b ≠ a) (y : Cube m) : flipE a y b = y b := by
  show Function.update y a (!y a) b = y b
  simp [Function.update_of_ne h]

theorem sign_flip (b : Bool) : (if (!b) = true then (1:ℝ) else -1) = -(if b then 1 else -1) := by
  cases b <;> simp

theorem sum_sign (m : ℕ) (a : Fin m) : ∑ y : Cube m, (if y a then (1:ℝ) else -1) = 0 := by
  have h := (flipE a).sum_comp (fun y : Cube m => if y a then (1:ℝ) else -1)
  simp only [flip_apply_self, sign_flip, Finset.sum_neg_distrib] at h
  linarith

theorem sum_sign2 (m : ℕ) (a b : Fin m) (hab : a ≠ b) :
    ∑ y : Cube m, (if y a then (1:ℝ) else -1) * (if y b then (1:ℝ) else -1) = 0 := by
  have h := (flipE a).sum_comp
    (fun y : Cube m => (if y a then (1:ℝ) else -1) * (if y b then (1:ℝ) else -1))
  simp only [flip_apply_self, sign_flip, flip_apply_ne a b (Ne.symm hab), neg_mul,
    Finset.sum_neg_distrib] at h
  linarith

theorem sum_vertex (m : ℕ) : ∑ y : Cube m, vertex y = 0 := by
  ext i
  simp only [PiLp.zero_apply]
  rw [show (∑ y : Cube m, vertex y) i = ∑ y : Cube m, (vertex y) i by
    simp [WithLp.ofLp_sum]]
  simp_rw [vertex_apply]
  exact sum_sign m i

theorem sum_inner_vertex (m : ℕ) (w : E m) :
    ∑ y : Cube m, ⟪vertex y, w⟫ • vertex y = ((2:ℝ) ^ m) • w := by
  ext i
  rw [show (∑ y : Cube m, ⟪vertex y, w⟫ • vertex y) i = ∑ y : Cube m, ⟪vertex y, w⟫ * (vertex y) i by
    simp [WithLp.ofLp_sum]]
  simp only [inner_E, vertex_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · have : ∀ y : Cube m, (if y i then (1:ℝ) else -1) * w i * (if y i then 1 else -1) = w i := by
      intro y; split_ifs <;> ring
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_pi, Fintype.card_bool]
  · intro b _ hb
    have : ∀ y : Cube m, (if y b then (1:ℝ) else -1) * w b * (if y i then 1 else -1) =
        w b * ((if y b then (1:ℝ) else -1) * (if y i then 1 else -1)) := by intro y; ring
    simp only [this, ← Finset.mul_sum, sum_sign2 m b i hb, mul_zero]
  · simp

end F10


open Finset MeasureTheory
open scoped RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

def sg (b : Bool) : ℝ := if b then 1 else -1

def avgV {m : ℕ} (S : Finset (Cube m)) : E m := ((#S : ℕ) : ℝ)⁻¹ • ∑ y ∈ S, vertex y

def Mab {m : ℕ} (S : Finset (Cube m)) (a b : Fin m) : ℝ :=
  ((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, sg (y a) * sg (y b)

def Fro {m : ℕ} (S : Finset (Cube m)) : ℝ :=
  ∑ a, ∑ b, (Mab S a b - if a = b then 1 else 0) ^ 2

def Zb {m : ℕ} (S : Finset (Cube m)) : ℝ := ‖avgV S‖ ^ 2 + Fro S

def SigB {m : ℕ} (S : Finset (Cube m)) (w : E m) : E m :=
  ((#S : ℕ) : ℝ)⁻¹ • ∑ y ∈ S, ⟪vertex y - avgV S, w⟫ • (vertex y - avgV S)

theorem Fro_nonneg {m : ℕ} (S : Finset (Cube m)) : 0 ≤ Fro S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem SigB_eq {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (w : E m) :
    SigB S w = ((#S : ℕ) : ℝ)⁻¹ • (∑ y ∈ S, ⟪vertex y, w⟫ • vertex y) -
      ⟪avgV S, w⟫ • avgV S := by
  have hn : ((#S : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hS).ne'
  set n : ℝ := ((#S : ℕ) : ℝ) with hn_def
  set v := avgV S with hv_def
  set T := ∑ y ∈ S, vertex y with hT_def
  have hT : T = n • v := by
    simp only [v, avgV, smul_smul, mul_inv_cancel₀ hn, one_smul, T, n]
  set c := ⟪v, w⟫
  have hsumc : ∑ y ∈ S, ⟪vertex y, w⟫ = n * c := by
    rw [← sum_inner, ← hT_def, hT, inner_smul_left]; simp [c]
  have hpt : ∀ y ∈ S, ⟪vertex y - v, w⟫ • (vertex y - v) =
      ⟪vertex y, w⟫ • vertex y - ⟪vertex y, w⟫ • v - c • vertex y + c • v := by
    intro y _; rw [inner_sub_left]; module
  have hsum : ∑ y ∈ S, ⟪vertex y - v, w⟫ • (vertex y - v) =
      ∑ y ∈ S, ⟪vertex y, w⟫ • vertex y - (n * c) • v := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hsumc, ← Finset.smul_sum, ← hT_def, hT,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← hn_def]
    module
  unfold SigB
  rw [← hv_def, hsum, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem coord_sum {m : ℕ} (S : Finset (Cube m)) (f : Cube m → E m) (i : Fin m) :
    (∑ y ∈ S, f y) i = ∑ y ∈ S, f y i := by
  simp [WithLp.ofLp_sum]

theorem block_bound {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (w : E m) :
    ‖SigB S w - w‖ ≤ (Real.sqrt (Fro S) + ‖avgV S‖ ^ 2) * ‖w‖ := by
  rw [SigB_eq S hS]
  set A : E m := ((#S : ℕ) : ℝ)⁻¹ • (∑ y ∈ S, ⟪vertex y, w⟫ • vertex y) - w
  have hA : ∀ a, A a = ∑ b, (Mab S a b - if a = b then 1 else 0) * w b := by
    intro a
    simp only [A, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coord_sum, inner_E,
      vertex_apply, Mab, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun y _ => ?_))
      simp only [sg]; ring
    · simp
  have hAn : ‖A‖ ≤ Real.sqrt (Fro S) * ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (Fro_nonneg S)]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fro, Finset.sum_mul]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [hA a]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hB : ‖⟪avgV S, w⟫ • avgV S‖ ≤ ‖avgV S‖ ^ 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪avgV S, w⟫| * ‖avgV S‖ ≤ (‖avgV S‖ * ‖w‖) * ‖avgV S‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring
  calc ‖((#S : ℕ) : ℝ)⁻¹ • (∑ y ∈ S, ⟪vertex y, w⟫ • vertex y) - ⟪avgV S, w⟫ • avgV S - w‖
      = ‖A - ⟪avgV S, w⟫ • avgV S‖ := by congr 1; simp only [A]; abel
    _ ≤ ‖A‖ + ‖⟪avgV S, w⟫ • avgV S‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Expected block quantity over uniform n-subsets. -/
theorem sum_Zb_le (m n : ℕ) (hn : 1 ≤ n) :
    ∑ S ∈ powersetCard n (univ : Finset (Cube m)), Zb S ≤
      (m : ℝ) ^ 2 / n * #(powersetCard n (univ : Finset (Cube m))) := by
  set P := powersetCard n (univ : Finset (Cube m))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hvar : ∀ f : Cube m → ℝ, (∀ y, f y ^ 2 = 1) → ∑ y, f y = 0 →
      ∑ S ∈ P, (((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, f y) ^ 2 ≤ ((#P : ℕ) : ℝ) / n := by
    intro f hf2 hf0
    have hc : ∀ S ∈ P, ((#S : ℕ) : ℝ) = n := fun S hS => by
      rw [(mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl (fun S hS => by rw [hc S hS])]
    have key : ∑ S ∈ P, ((n:ℝ)⁻¹ * ∑ y ∈ S, f y) ^ 2 = ((n:ℝ)⁻¹) ^ 2 * ∑ S ∈ P, (∑ y ∈ S, f y) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun S _ => by ring)
    have := var_bound n hn f hf2 hf0
    rw [key]
    calc ((n:ℝ)⁻¹) ^ 2 * ∑ S ∈ P, (∑ y ∈ S, f y) ^ 2 ≤ ((n:ℝ)⁻¹) ^ 2 * (n * #P) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  have hsg2 : ∀ b, sg b ^ 2 = 1 := by intro b; cases b <;> simp [sg]
  have hv : ∀ S : Finset (Cube m), ‖avgV S‖ ^ 2 = ∑ a, (((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, sg (y a)) ^ 2 := by
    intro S
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [avgV, coord_sum, vertex_apply, sg]
  have hdiag : ∀ S ∈ P, ∀ a, (Mab S a a - if a = a then 1 else 0) ^ 2 = 0 := by
    intro S hS a
    have hne : ((#S : ℕ) : ℝ) ≠ 0 := by rw [(mem_powersetCard.1 hS).2]; exact hn0
    simp only [Mab, if_true]
    have : ∀ y : Cube m, sg (y a) * sg (y a) = 1 := fun y => by rw [← sq, hsg2]
    simp [this, inv_mul_cancel₀ hne]
  have hoff : ∀ a b, a ≠ b → ∑ S ∈ P, (Mab S a b - if a = b then 1 else 0) ^ 2 ≤ ((#P : ℕ) : ℝ) / n := by
    intro a b hab
    simp only [if_neg hab, sub_zero, Mab]
    refine hvar (fun y => sg (y a) * sg (y b)) (fun y => by rw [mul_pow, hsg2, hsg2]; ring) ?_
    simpa [sg] using sum_sign2 m a b hab
  have hcoord : ∀ a, ∑ S ∈ P, (((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, sg (y a)) ^ 2 ≤ ((#P : ℕ) : ℝ) / n :=
    fun a => hvar (fun y => sg (y a)) (fun y => hsg2 _) (by simpa [sg] using sum_sign m a)
  -- per a
  have hper : ∀ a, ∑ S ∈ P, ((((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, sg (y a)) ^ 2 +
      ∑ b, (Mab S a b - if a = b then 1 else 0) ^ 2) ≤ m * (((#P : ℕ) : ℝ) / n) := by
    intro a
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h2 : ∑ b, ∑ S ∈ P, (Mab S a b - if a = b then 1 else 0) ^ 2 ≤
        ∑ b, (if b = a then 0 else ((#P : ℕ) : ℝ) / n) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      by_cases h : b = a
      · subst h
        have := Finset.sum_eq_zero (fun S hS => hdiag S hS b)
        simp only [if_true] at this ⊢
        rw [this]
      · rw [if_neg h]; exact hoff a b (Ne.symm h)
    have h3 : ∑ b : Fin m, (if b = a then (0:ℝ) else ((#P : ℕ) : ℝ) / n) = (m - 1) * (((#P : ℕ) : ℝ) / n) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.filter_ne' univ a, Finset.card_erase_of_mem (mem_univ a), card_univ,
        Fintype.card_fin]
      have : 1 ≤ m := by have := a.isLt; omega
      push_cast [this]; ring
    linarith [hcoord a]
  calc ∑ S ∈ P, Zb S = ∑ a, ∑ S ∈ P, ((((#S : ℕ) : ℝ)⁻¹ * ∑ y ∈ S, sg (y a)) ^ 2 +
      ∑ b, (Mab S a b - if a = b then 1 else 0) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Zb, hv, Fro, ← Finset.sum_add_distrib]
    _ ≤ ∑ a : Fin m, m * (((#P : ℕ) : ℝ) / n : ℝ) := Finset.sum_le_sum (fun a _ => hper a)
    _ = _ := by simp; ring

end F10
end


open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

theorem smoothLaw_uniform_eq {d : ℕ} (C : Finset (E d)) (γ : ℝ) :
    smoothLaw (uniformFinset C) γ =
      ((#C : ℕ) : ℝ≥0∞)⁻¹ • ∑ c ∈ C, (stdGaussian (E d)).map (fun z => c + γ • z) := by
  ext A hA
  have hg : Measurable (fun p : E d × E d => p.1 + γ • p.2) := by fun_prop
  rw [smoothLaw, Measure.map_apply hg hA, Measure.prod_apply (hg hA), uniformFinset,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Measure.map_apply (by fun_prop) hA]
  rfl

theorem integral_smoothLaw_uniform {d : ℕ} (C : Finset (E d)) (γ : ℝ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E d → G) (hf : Continuous f)
    (hint : ∀ c ∈ C, Integrable (fun z => f (c + γ • z)) (stdGaussian (E d))) :
    ∫ x, f x ∂(smoothLaw (uniformFinset C) γ) =
      ((#C : ℕ) : ℝ)⁻¹ • ∑ c ∈ C, ∫ z, f (c + γ • z) ∂(stdGaussian (E d)) := by
  rw [smoothLaw_uniform_eq, integral_smul_measure, integral_finsetSum_measure]
  · congr 1
    · simp
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  · intro c hc
    rw [integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
    exact hint c hc

theorem std_int_norm_sq {d : ℕ} : Integrable (fun z : E d => ‖z‖ ^ 2) (stdGaussian (E d)) :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 IsGaussian.memLp_two_id

theorem std_int_id {d : ℕ} : Integrable (fun z : E d => z) (stdGaussian (E d)) :=
  IsGaussian.integrable_id

theorem std_int_smul {d : ℕ} (a : ℝ) : Integrable (fun z : E d => a • z) (stdGaussian (E d)) :=
  std_int_id.smul a

theorem std_second {d : ℕ} (u : E d) :
    ∫ z, ⟪z, u⟫ • z ∂(stdGaussian (E d)) = u := by
  have hint : Integrable (fun z : E d => ⟪z, u⟫ • z) (stdGaussian (E d)) := by
    refine Integrable.mono' ((std_int_norm_sq).const_mul ‖u‖) (by fun_prop) ?_
    refine Filter.Eventually.of_forall (fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪z, u⟫| * ‖z‖ ≤ (‖z‖ * ‖u‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖u‖ * ‖z‖ ^ 2 := by ring
  refine ext_inner_right ℝ (fun w => ?_)
  rw [real_inner_comm, ← integral_inner hint]
  have h1 := covarianceBilin_apply (μ := stdGaussian (E d)) IsGaussian.memLp_two_id u w
  rw [covarianceBilin_stdGaussian] at h1
  have hid : ∫ x, id x ∂(stdGaussian (E d)) = 0 := integral_id_stdGaussian
  simp only [hid, sub_zero] at h1
  rw [innerSL_apply_apply] at h1
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  show ⟪w, ⟪z, u⟫ • z⟫ = ⟪u, z⟫ * ⟪w, z⟫
  rw [inner_smul_right, real_inner_comm u z]

theorem std_int_inner {d : ℕ} (u : E d) : ∫ z, ⟪z, u⟫ ∂(stdGaussian (E d)) = 0 := by
  have := integral_inner (𝕜 := ℝ) (μ := stdGaussian (E d)) std_int_id u
  simp only [integral_id_stdGaussian, inner_zero_right] at this
  simpa [real_inner_comm] using this

/-- Mean of a smoothed finite uniform law. -/
theorem mean_smoothLaw_uniform {d : ℕ} (C : Finset (E d)) (γ : ℝ) :
    mean (smoothLaw (uniformFinset C) γ) = ((#C : ℕ) : ℝ)⁻¹ • ∑ c ∈ C, c := by
  unfold mean
  rw [integral_smoothLaw_uniform C γ (fun x => x) continuous_id
    (fun c _ => (integrable_const c).add (std_int_smul γ))]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [integral_add (integrable_const c) (std_int_smul γ), integral_smul]
  have hid : ∫ x, x ∂(stdGaussian (E d)) = 0 := integral_id_stdGaussian
  simp [hid]

theorem covOp_apply_smoothLaw_uniform {d : ℕ} (C : Finset (E d)) (γ : ℝ) (u : E d) :
    covarianceOp (smoothLaw (uniformFinset C) γ) u =
      ((#C : ℕ) : ℝ)⁻¹ • (∑ c ∈ C, ⟪c - ((#C : ℕ) : ℝ)⁻¹ • ∑ c ∈ C, c, u⟫ •
        (c - ((#C : ℕ) : ℝ)⁻¹ • ∑ c ∈ C, c)) + (((#C : ℕ) : ℝ)⁻¹ * #C * γ ^ 2) • u := by
  set v := ((#C : ℕ) : ℝ)⁻¹ • ∑ c ∈ C, c
  set F : E d → E d →L[ℝ] E d := fun x => (innerSL ℝ (x - v)).smulRight (x - v)
  have hFc : Continuous F := by fun_prop
  have hFb : ∀ x, ‖F x‖ ≤ ‖x - v‖ ^ 2 := by
    intro x
    simp only [F]
    calc ‖(innerSL ℝ (x - v)).smulRight (x - v)‖ ≤ ‖innerSL ℝ (x - v)‖ * ‖x - v‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => by
            rw [ContinuousLinearMap.smulRight_apply, norm_smul]
            calc ‖(innerSL ℝ (x - v)) w‖ * ‖x - v‖ ≤ (‖innerSL ℝ (x - v)‖ * ‖w‖) * ‖x - v‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ = _ := by ring)
      _ ≤ ‖x - v‖ * ‖x - v‖ := mul_le_mul_of_nonneg_right
          (by rw [innerSL_apply_norm]) (norm_nonneg _)
      _ = _ := by ring
  have hint : ∀ c : E d, Integrable (fun z => F (c + γ • z)) (stdGaussian (E d)) := by
    intro c
    refine Integrable.mono' (((integrable_const (2 * ‖c - v‖ ^ 2)).add
      (std_int_norm_sq.const_mul (2 * γ ^ 2)))) (by fun_prop) ?_
    refine Filter.Eventually.of_forall (fun z => ?_)
    refine (hFb _).trans ?_
    have : c + γ • z - v = (c - v) + γ • z := by abel
    rw [this]
    have h2 := norm_add_le (c - v) (γ • z)
    rw [norm_smul, Real.norm_eq_abs] at h2
    have h3 : ‖c - v + γ • z‖ ^ 2 ≤ (‖c - v‖ + |γ| * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (‖c - v‖ + |γ| * ‖z‖) ^ 2 ≤ 2 * ‖c - v‖ ^ 2 + 2 * γ ^ 2 * ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖c - v‖ - |γ| * ‖z‖), sq_abs γ]
    simp only [Pi.add_apply]
    linarith
  unfold covarianceOp
  rw [show mean (smoothLaw (uniformFinset C) γ) = v from mean_smoothLaw_uniform C γ]
  rw [integral_smoothLaw_uniform C γ F hFc (fun c _ => hint c)]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  have hpt : ∀ c ∈ C, (∫ z, F (c + γ • z) ∂(stdGaussian (E d))) u =
      ⟪c - v, u⟫ • (c - v) + γ ^ 2 • u := by
    intro c _
    rw [ContinuousLinearMap.integral_apply (hint c)]
    have e : ∀ z, (F (c + γ • z)) u = ⟪c - v, u⟫ • (c - v) + γ • (⟪c - v, u⟫ • z) +
        γ • (⟪z, u⟫ • (c - v)) + γ ^ 2 • (⟪z, u⟫ • z) := by
      intro z
      simp only [F, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have : c + γ • z - v = (c - v) + γ • z := by abel
      rw [this, inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      module
    simp_rw [e]
    have i1 : Integrable (fun z : E d => ⟪c - v, u⟫ • z) (stdGaussian (E d)) :=
      std_int_smul _
    have i2 : Integrable (fun z : E d => ⟪z, u⟫ • (c - v)) (stdGaussian (E d)) :=
      ((std_int_id.inner_const u)).smul_const _
    have i3 : Integrable (fun z : E d => ⟪z, u⟫ • z) (stdGaussian (E d)) := by
      refine Integrable.mono' ((std_int_norm_sq).const_mul ‖u‖) (by fun_prop) ?_
      refine Filter.Eventually.of_forall (fun z => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪z, u⟫| * ‖z‖ ≤ (‖z‖ * ‖u‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖u‖ * ‖z‖ ^ 2 := by ring
    have j1 : Integrable (fun z : E d => γ • (⟪c - v, u⟫ • z)) (stdGaussian (E d)) := i1.smul γ
    have j2 : Integrable (fun z : E d => γ • (⟪z, u⟫ • (c - v))) (stdGaussian (E d)) := i2.smul γ
    have j3 : Integrable (fun z : E d => γ ^ 2 • (⟪z, u⟫ • z)) (stdGaussian (E d)) := i3.smul (γ ^ 2)
    have j0 : Integrable (fun _ : E d => ⟪c - v, u⟫ • (c - v)) (stdGaussian (E d)) :=
      integrable_const _
    have k01 : Integrable (fun z : E d => ⟪c - v, u⟫ • (c - v) + γ • (⟪c - v, u⟫ • z))
        (stdGaussian (E d)) := j0.add j1
    have k012 : Integrable (fun z : E d => ⟪c - v, u⟫ • (c - v) + γ • (⟪c - v, u⟫ • z) +
        γ • (⟪z, u⟫ • (c - v))) (stdGaussian (E d)) := k01.add j2
    rw [integral_add k012 j3, integral_add k01 j2, integral_add j0 j1,
      integral_const, integral_smul, integral_smul, integral_smul, integral_smul,
      integral_smul_const, std_second, std_int_inner]
    have hid : ∫ x, x ∂(stdGaussian (E d)) = 0 := integral_id_stdGaussian
    simp [hid]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, smul_add, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

theorem block_add (L : Layout) (x y : E L.d) (j : Fin L.B) :
    L.block (x + y) j = L.block x j + L.block y j := by
  ext i; simp [Layout.block]

theorem block_smul (L : Layout) (c : ℝ) (x : E L.d) (j : Fin L.B) :
    L.block (c • x) j = c • L.block x j := by
  ext i; simp [Layout.block]

theorem block_sub (L : Layout) (x y : E L.d) (j : Fin L.B) :
    L.block (x - y) j = L.block x j - L.block y j := by
  ext i; simp [Layout.block]

theorem block_sum (L : Layout) {ι : Type*} (s : Finset ι) (f : ι → E L.d) (j : Fin L.B) :
    L.block (∑ p ∈ s, f p) j = ∑ p ∈ s, L.block (f p) j := by
  ext i; simp [Layout.block, WithLp.ofLp_sum]

theorem padding_add (L : Layout) (x y : E L.d) :
    L.padding (x + y) = L.padding x + L.padding y := by
  ext i; simp [Layout.padding]

theorem padding_smul (L : Layout) (c : ℝ) (x : E L.d) :
    L.padding (c • x) = c • L.padding x := by
  ext i; simp [Layout.padding]

theorem padding_sub (L : Layout) (x y : E L.d) :
    L.padding (x - y) = L.padding x - L.padding y := by
  ext i; simp [Layout.padding]

theorem padding_sum (L : Layout) {ι : Type*} (s : Finset ι) (f : ι → E L.d) :
    L.padding (∑ p ∈ s, f p) = ∑ p ∈ s, L.padding (f p) := by
  ext i; simp [Layout.padding, WithLp.ofLp_sum]

theorem norm_sq_blocks (L : Layout) (x : E L.d) :
    ‖x‖ ^ 2 = ∑ j, ‖L.block x j‖ ^ 2 + ‖L.padding x‖ ^ 2 := by
  have h := (infra_layout_join L).2.2.2.1 (L.block x) (L.padding x)
  rwa [(infra_layout_join L).2.2.1 x] at h

theorem inner_blocks (L : Layout) (x y : E L.d) :
    ⟪x, y⟫ = ∑ j, ⟪L.block x j, L.block y j⟫ + ⟪L.padding x, L.padding y⟫ := by
  have h1 := norm_sq_blocks L (x + y)
  have h2 := norm_sq_blocks L x
  have h3 := norm_sq_blocks L y
  simp only [block_add, padding_add, norm_add_sq_real] at h1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

def cent (L : Layout) (yz : (Fin L.B → Cube L.m) × Cube L.pad) : E L.d :=
  L.join (fun j => vertex (yz.1 j)) (vertex yz.2)

theorem vertex_inj {m : ℕ} : Function.Injective (vertex : Cube m → E m) := by
  intro y y' h
  funext i
  have := congrArg (fun x : E m => x i) h
  simp only [vertex_apply] at this
  cases hy : y i <;> cases hy' : y' i <;> simp_all <;> norm_num at this

theorem cent_inj (L : Layout) : Function.Injective (cent L) := by
  intro p q h
  have hb : ∀ j, vertex (p.1 j) = vertex (q.1 j) := by
    intro j
    have := congrArg (fun x => L.block x j) h
    simpa [cent, (infra_layout_join L).1] using this
  have hp : vertex p.2 = vertex q.2 := by
    have := congrArg (fun x => L.padding x) h
    simpa [cent, (infra_layout_join L).2.1] using this
  exact Prod.ext (funext fun j => vertex_inj (hb j)) (vertex_inj hp)

theorem block_cent (L : Layout) (p : (Fin L.B → Cube L.m) × Cube L.pad) (j : Fin L.B) :
    L.block (cent L p) j = vertex (p.1 j) := (infra_layout_join L).1 _ _ j

theorem padding_cent (L : Layout) (p : (Fin L.B → Cube L.m) × Cube L.pad) :
    L.padding (cent L p) = vertex p.2 := (infra_layout_join L).2.1 _ _

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

def Dset (L : Layout) (S : L.Books) : Finset ((Fin L.B → Cube L.m) × Cube L.pad) :=
  Fintype.piFinset S ×ˢ (univ : Finset (Cube L.pad))

def Cset (L : Layout) (S : L.Books) : Finset (E L.d) := (Dset L S).image (cent L)

def vC (L : Layout) (S : L.Books) : E L.d := ((#(Cset L S) : ℕ) : ℝ)⁻¹ • ∑ c ∈ Cset L S, c

def CovC (L : Layout) (S : L.Books) (u : E L.d) : E L.d :=
  ((#(Cset L S) : ℕ) : ℝ)⁻¹ • ∑ c ∈ Cset L S, ⟪c - vC L S, u⟫ • (c - vC L S)

theorem Cset_sum (L : Layout) (S : L.Books) {M : Type*} [AddCommMonoid M] (h : E L.d → M) :
    ∑ c ∈ Cset L S, h c = ∑ p ∈ Dset L S, h (cent L p) :=
  Finset.sum_image (fun p _ q _ hpq => cent_inj L hpq)

theorem Cset_card (L : Layout) (S : L.Books) : #(Cset L S) = #(Dset L S) :=
  Finset.card_image_of_injective _ (cent_inj L)

theorem Dset_card (L : Layout) (S : L.Books) (j : Fin L.B) :
    (#(Dset L S) : ℝ) = #(S j) * (∏ i ∈ univ.erase j, #(S i) : ℕ) *
      Fintype.card (Cube L.pad) := by
  simp only [Dset, card_product, Fintype.card_piFinset, card_univ]
  rw [← Finset.mul_prod_erase univ (fun i => #(S i)) (mem_univ j)]
  push_cast; ring

theorem scal (L : Layout) (S : L.Books) (hS : L.booksValid S) (j : Fin L.B) :
    ((#(Dset L S) : ℝ))⁻¹ * ((Fintype.card (Cube L.pad) : ℝ) *
      ((∏ i ∈ univ.erase j, #(S i) : ℕ) : ℝ)) = ((#(S j) : ℕ) : ℝ)⁻¹ := by
  rw [Dset_card L S j]
  have h1 : ((∏ i ∈ univ.erase j, #(S i) : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    intro i _; exact (Finset.card_pos.2 (hS i)).ne'
  have h2 : (Fintype.card (Cube L.pad) : ℝ) ≠ 0 := by positivity
  have h3 : ((#(S j) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (hS j)).ne'
  field_simp

theorem sum_D (L : Layout) (S : L.Books) {M : Type*} [AddCommMonoid M]
    (f : (Fin L.B → Cube L.m) → Cube L.pad → M) :
    ∑ p ∈ Dset L S, f p.1 p.2 = ∑ y ∈ Fintype.piFinset S, ∑ z : Cube L.pad, f y z := by
  rw [Dset, Finset.sum_product]

theorem vC_eq (L : Layout) (S : L.Books) :
    vC L S = ((#(Dset L S) : ℕ) : ℝ)⁻¹ • ∑ p ∈ Dset L S, cent L p := by
  rw [vC, Cset_card, Cset_sum]

theorem block_vC (L : Layout) (S : L.Books) (hS : L.booksValid S) (j : Fin L.B) :
    L.block (vC L S) j = avgV (S j) := by
  rw [vC_eq, block_smul, block_sum]
  simp_rw [block_cent]
  rw [sum_D L S (fun y _ => vertex (y j))]
  simp only [Finset.sum_const, card_univ]
  rw [← Finset.smul_sum, sum_piFinset_coord, avgV]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [← scal L S hS j]

theorem padding_vC (L : Layout) (S : L.Books) : L.padding (vC L S) = 0 := by
  rw [vC_eq, padding_smul, padding_sum]
  simp_rw [padding_cent]
  rw [sum_D L S (fun _ z => vertex z)]
  simp [sum_vertex]

theorem sum_A (m : ℕ) (T : Finset (Cube m)) (hT : T.Nonempty) :
    ∑ a ∈ T, (vertex a - avgV T) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, avgV, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.2 hT).ne'), one_smul, sub_self]

theorem inner_cent (L : Layout) (S : L.Books) (hS : L.booksValid S) (p : (Fin L.B → Cube L.m) × Cube L.pad)
    (u : E L.d) :
    ⟪cent L p - vC L S, u⟫ = ∑ j, ⟪vertex (p.1 j) - avgV (S j), L.block u j⟫ +
      ⟪vertex p.2, L.padding u⟫ := by
  rw [inner_blocks]
  simp only [block_sub, block_cent, block_vC L S hS, padding_sub, padding_cent, padding_vC,
    sub_zero]

theorem CovC_eq (L : Layout) (S : L.Books) (u : E L.d) :
    CovC L S u = ((#(Dset L S) : ℕ) : ℝ)⁻¹ •
      ∑ p ∈ Dset L S, ⟪cent L p - vC L S, u⟫ • (cent L p - vC L S) := by
  rw [CovC, Cset_card, Cset_sum]

theorem block_CovC (L : Layout) (S : L.Books) (hS : L.booksValid S) (u : E L.d) (j' : Fin L.B) :
    L.block (CovC L S u) j' = SigB (S j') (L.block u j') := by
  rw [CovC_eq, block_smul, block_sum]
  simp only [block_smul, block_sub, block_cent, block_vC L S hS]
  simp_rw [inner_cent L S hS]
  rw [sum_D L S (fun y z => (∑ j, ⟪vertex (y j) - avgV (S j), L.block u j⟫ +
      ⟪vertex z, L.padding u⟫) • (vertex (y j') - avgV (S j')))]
  simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul]
  -- β part
  have hβ : ∑ y ∈ Fintype.piFinset S, ∑ z : Cube L.pad,
      ⟪vertex z, L.padding u⟫ • (vertex (y j') - avgV (S j')) = 0 := by
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [← Finset.sum_smul, ← sum_inner, sum_vertex, inner_zero_left, zero_smul]
  rw [hβ, add_zero]
  simp only [Finset.sum_const, card_univ]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single j']
  · rw [sum_piFinset_coord (Φ := fun a => ⟪vertex a - avgV (S j'), L.block u j'⟫ •
      (vertex a - avgV (S j')))]
    rw [SigB]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [← scal L S hS j']
  · intro j _ hj
    rw [sum_piFinset_two S j j' hj (fun a => ⟪vertex a - avgV (S j), L.block u j⟫) _
      (sum_A _ _ (hS j'))]
  · simp

theorem padding_CovC (L : Layout) (S : L.Books) (hS : L.booksValid S) (u : E L.d) :
    L.padding (CovC L S u) = L.padding u := by
  rw [CovC_eq, padding_smul, padding_sum]
  simp only [padding_smul, padding_sub, padding_cent, padding_vC, sub_zero]
  simp_rw [inner_cent L S hS]
  rw [sum_D L S (fun y z => (∑ j, ⟪vertex (y j) - avgV (S j), L.block u j⟫ +
      ⟪vertex z, L.padding u⟫) • vertex z)]
  simp only [add_smul, Finset.sum_add_distrib]
  have hα : ∑ y ∈ Fintype.piFinset S, ∑ z : Cube L.pad,
      (∑ j, ⟪vertex (y j) - avgV (S j), L.block u j⟫) • vertex z = 0 := by
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [← Finset.smul_sum, sum_vertex, smul_zero]
  rw [hα, zero_add]
  simp only [sum_inner_vertex, Finset.sum_const]
  have hD : (#(Dset L S) : ℝ) = #(Fintype.piFinset S) * (2:ℝ) ^ L.pad := by
    simp [Dset, card_product, Fintype.card_pi, Fintype.card_bool]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, hD]
  have h1 : (#(Fintype.piFinset S) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact Fintype.piFinset_nonempty.2 hS
  rw [mul_inv, show ((#(Fintype.piFinset S) : ℝ))⁻¹ * ((2:ℝ) ^ L.pad)⁻¹ * #(Fintype.piFinset S) *
      (2:ℝ) ^ L.pad = 1 by field_simp, one_smul]

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

def Ztot (L : Layout) (S : L.Books) : ℝ := ∑ j, Zb (S j)

theorem Zb_nonneg {m : ℕ} (S : Finset (Cube m)) : 0 ≤ Zb S :=
  add_nonneg (sq_nonneg _) (Fro_nonneg S)

theorem Ztot_nonneg (L : Layout) (S : L.Books) : 0 ≤ Ztot L S :=
  Finset.sum_nonneg (fun j _ => Zb_nonneg _)

theorem targetLaw_eq (L : Layout) (S : L.Books) (γ : ℝ) :
    L.targetLaw S γ = smoothLaw (uniformFinset (Cset L S)) γ := by
  rw [Layout.targetLaw, (infra_uniform_laws L S (fun _ => 0) 0 ∅).2.2.1]
  rfl

theorem Cset_nonempty (L : Layout) (S : L.Books) (hS : L.booksValid S) : (Cset L S).Nonempty := by
  apply Finset.Nonempty.image
  exact Finset.Nonempty.product (Fintype.piFinset_nonempty.2 hS) Finset.univ_nonempty

theorem det_iso (L : Layout) (S : L.Books) (hS : L.booksValid S) (γ t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (hZ : Ztot L S ≤ t ^ 2 / 4) :
    IsNearIsotropic (L.targetLaw S γ) γ t := by
  have hZ0 := Ztot_nonneg L S
  have hZj : ∀ j, Zb (S j) ≤ Ztot L S := fun j =>
    Finset.single_le_sum (f := fun j => Zb (S j)) (fun j _ => Zb_nonneg _) (mem_univ j)
  have hsq : Real.sqrt (Ztot L S) ≤ t / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hkey : Real.sqrt (Ztot L S) + Ztot L S ≤ t := by nlinarith
  rw [targetLaw_eq]
  constructor
  · rw [mean_smoothLaw_uniform]
    change ‖vC L S‖ ≤ t
    have h1 : ‖vC L S‖ ^ 2 ≤ Ztot L S := by
      rw [norm_sq_blocks L, padding_vC]
      simp only [block_vC L S hS, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Ztot, Zb]
      exact Finset.sum_le_sum (fun j _ => le_add_of_nonneg_right (Fro_nonneg _))
    nlinarith [norm_nonneg (vC L S)]
  · have hC : ((#(Cset L S) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 (Cset_nonempty L S hS)).ne'
    refine ContinuousLinearMap.opNorm_le_bound _ ht.le (fun u => ?_)
    rw [ContinuousLinearMap.sub_apply, covOp_apply_smoothLaw_uniform, inv_mul_cancel₀ hC,
      one_mul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    change ‖CovC L S u + γ ^ 2 • u - (1 + γ ^ 2) • u‖ ≤ t * ‖u‖
    rw [show CovC L S u + γ ^ 2 • u - (1 + γ ^ 2) • u = CovC L S u - u by module]
    have hb : ‖CovC L S u - u‖ ^ 2 ≤ ((Real.sqrt (Ztot L S) + Ztot L S) * ‖u‖) ^ 2 := by
      rw [norm_sq_blocks L, padding_sub, padding_CovC L S hS, sub_self, norm_zero]
      simp only [block_sub, block_CovC L S hS]
      rw [mul_pow, norm_sq_blocks L u]
      have : ∀ j, ‖SigB (S j) (L.block u j) - L.block u j‖ ^ 2 ≤
          (Real.sqrt (Ztot L S) + Ztot L S) ^ 2 * ‖L.block u j‖ ^ 2 := by
        intro j
        have h1 := block_bound (S j) (hS j) (L.block u j)
        have h2 : Real.sqrt (Fro (S j)) + ‖avgV (S j)‖ ^ 2 ≤ Real.sqrt (Ztot L S) + Ztot L S := by
          have a1 : Fro (S j) ≤ Ztot L S := le_trans (by unfold Zb; nlinarith [norm_nonneg (avgV (S j))]) (hZj j)
          have a2 : ‖avgV (S j)‖ ^ 2 ≤ Ztot L S := le_trans (by unfold Zb; linarith [Fro_nonneg (S j)]) (hZj j)
          linarith [Real.sqrt_le_sqrt a1]
        have h3 := le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [mul_pow] at h4; exact h4
      calc ∑ j, ‖SigB (S j) (L.block u j) - L.block u j‖ ^ 2 + 0 ^ 2
          ≤ ∑ j, (Real.sqrt (Ztot L S) + Ztot L S) ^ 2 * ‖L.block u j‖ ^ 2 := by
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            exact Finset.sum_le_sum (fun j _ => this j)
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            nlinarith [sq_nonneg (Real.sqrt (Ztot L S) + Ztot L S), norm_nonneg (L.padding u),
              sq_nonneg ‖L.padding u‖]
    have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)).1 hb
    calc ‖CovC L S u - u‖ ≤ (Real.sqrt (Ztot L S) + Ztot L S) * ‖u‖ := this
      _ ≤ t * ‖u‖ := mul_le_mul_of_nonneg_right hkey (norm_nonneg _)

theorem uniform_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (A : Set α) [DecidablePred (· ∈ A)] :
    (uniformFinset T).real A = ((#T : ℕ) : ℝ)⁻¹ * #(T.filter (· ∈ A)) := by
  rw [measureReal_def, uniformFinset, Measure.smul_apply, Measure.coe_finset_sum,
    Finset.sum_apply]
  simp only [Measure.dirac_apply, smul_eq_mul]
  rw [Finset.sum_indicator_eq_sum_filter]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

theorem aux_cancel (a q x y : ℝ) (ha : 0 < a) (hq : 0 < q) :
    (a * q)⁻¹ * (q * (x / y * a)) = x * y⁻¹ := by
  field_simp

theorem prob_clause (L : Layout) (n : Fin L.B → ℕ) (γ t : ℝ) (hn : L.sizesValid n)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (L.instanceLaw n).real {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ t} ≤
      4 * (L.m : ℝ) ^ 2 / t ^ 2 * ∑ j, (n j : ℝ)⁻¹ := by
  classical
  set P : Fin L.B → Finset (Finset (Cube L.m)) := fun j => (univ : Finset (Cube L.m)).powersetCard (n j)
  set T := Fintype.piFinset P
  rw [(infra_uniform_laws L (fun _ => ∅) n 0 ∅).2.2.2, uniform_real]
  change ((#T : ℕ) : ℝ)⁻¹ * _ ≤ _
  have hPpos : ∀ j, 0 < #(P j) := by
    intro j
    simp only [P, card_powersetCard, card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (hn j).2
  have hvalid : ∀ S ∈ T, L.booksValid S := by
    intro S hS j
    have := Fintype.mem_piFinset.1 hS j
    rw [mem_powersetCard] at this
    rw [← Finset.card_pos, this.2]; exact (hn j).1
  have hcount : ((#(T.filter (· ∈ {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ t})) : ℕ) : ℝ) ≤
      ∑ S ∈ T, 4 / t ^ 2 * Ztot L S := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hZ0 := Ztot_nonneg L S
    split_ifs with h
    · have : t ^ 2 / 4 < Ztot L S := by
        by_contra hc; push Not at hc
        exact h (det_iso L S (hvalid S hS) γ t ht ht1 hc)
      rw [Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    · simp only [Nat.cast_zero]; positivity
  have hsum : ∑ S ∈ T, Ztot L S ≤ ∑ j, ((∏ i ∈ univ.erase j, #(P i) : ℕ) : ℝ) *
      ((L.m : ℝ) ^ 2 / n j * #(P j)) := by
    unfold Ztot
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [sum_piFinset_coord P j (fun S => Zb S), nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sum_Zb_le L.m (n j) (hn j).1) (Nat.cast_nonneg _)
  have hT : ∀ j, ((#T : ℕ) : ℝ) = #(P j) * ((∏ i ∈ univ.erase j, #(P i) : ℕ) : ℝ) := by
    intro j
    simp only [T, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase univ (fun i => #(P i)) (mem_univ j)]; push_cast; ring
  have hTpos : (0 : ℝ) < ((#T : ℕ) : ℝ) := by
    have h0 : 0 < #T := by
      simp only [T, Fintype.card_piFinset]
      exact Finset.prod_pos (fun i _ => hPpos i)
    exact_mod_cast h0
  calc ((#T : ℕ) : ℝ)⁻¹ * ((#(T.filter (· ∈ {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ t})) : ℕ) : ℝ)
      ≤ ((#T : ℕ) : ℝ)⁻¹ * (4 / t ^ 2 * ∑ j, ((∏ i ∈ univ.erase j, #(P i) : ℕ) : ℝ) *
          ((L.m : ℝ) ^ 2 / n j * #(P j))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.mul_sum] at hcount
        exact hcount.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 4 * (L.m : ℝ) ^ 2 / t ^ 2 * ∑ j, (n j : ℝ)⁻¹ := by
        have key : ∀ j, ((#T : ℕ) : ℝ)⁻¹ * (((∏ i ∈ univ.erase j, #(P i) : ℕ) : ℝ) *
            ((L.m : ℝ) ^ 2 / n j * #(P j))) = (L.m : ℝ) ^ 2 * (n j : ℝ)⁻¹ := by
          intro j
          have h1 : (0:ℝ) < #(P j) := by exact_mod_cast hPpos j
          have h2 : (0:ℝ) < ((∏ i ∈ univ.erase j, #(P i) : ℕ) : ℝ) := by
            exact_mod_cast Finset.prod_pos (fun i _ => hPpos i)
          rw [hT j]
          exact aux_cancel _ _ _ _ h1 h2
        rw [mul_left_comm, Finset.mul_sum]
        simp only [key]
        rw [← Finset.mul_sum]
        ring

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

/-- Analytic core: with `u = d^{1/3} ≥ 71/A` and `u ≥ 1`, `4 d^23 ≤ exp (A u²)`. -/
theorem poly_le_exp (A : ℝ) (hA : 0 < A) (d : ℕ) (hd : (71 / A) ^ 3 ≤ (d : ℝ)) (hd1 : 1 ≤ (d : ℝ)) :
    4 * (d : ℝ) ^ 23 ≤ Real.exp (A * (d : ℝ) ^ (2 / 3 : ℝ)) := by
  set u : ℝ := (d : ℝ) ^ (1 / 3 : ℝ) with hu
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hu3 : u ^ 3 = d := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hd0]; norm_num
  have hu2 : (d : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hd0]; norm_num
  have hu0 : 0 ≤ u := by positivity
  have hu1 : 1 ≤ u := by
    by_contra h; push Not at h
    have : u ^ 3 < 1 := by
      calc u ^ 3 < 1 ^ 3 := by gcongr
        _ = 1 := by norm_num
    linarith
  have huA : 71 / A ≤ u := by
    have h71 : 0 ≤ 71 / A := by positivity
    by_contra h; push Not at h
    have : u ^ 3 < (71 / A) ^ 3 := by gcongr
    linarith
  have hlog : Real.log d ≤ 3 * u := by
    have := Real.log_le_rpow_div hd0 (show (0:ℝ) < 1 / 3 by norm_num)
    rw [← hu] at this; linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_lt_d9
    linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hkey : Real.log (4 * (d : ℝ) ^ 23) ≤ A * (d : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hu2]
    have h71 : 71 ≤ A * u := by
      have := mul_le_mul_of_nonneg_left huA hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at this
    have : 71 * u ≤ A * u ^ 2 := by nlinarith
    push_cast
    nlinarith
  calc 4 * (d : ℝ) ^ 23 = Real.exp (Real.log (4 * (d : ℝ) ^ 23)) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.2 hkey

end F10
end

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

noncomputable section
namespace F10

theorem exp_clause (κmin K : ℝ) (hκ : 0 < κmin) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ (L : Layout) (n : Fin L.B → ℕ) (γ : ℝ), d₀ ≤ L.d → 0 < γ →
      L.sizesValid n →
      ((L.d : ℝ) ^ (2/3 : ℝ) * Real.log L.d ^ (1/3 : ℝ)) / K ≤ L.m →
      (∀ j, κmin ≤ rate L.m (n j)) →
      (L.instanceLaw n).real {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ ((L.d : ℝ) ^ (-10 : ℤ))} ≤
        Real.exp (-c * L.m) := by
  set A : ℝ := κmin / (2 * K) with hAdef
  have hA : 0 < A := by positivity
  refine ⟨κmin / 2, by positivity, max 3 ⌈(71 / A) ^ 3⌉₊, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro L n γ hd0 hγ hn hm hrate
  have hd3 : (3 : ℝ) ≤ L.d := by
    have : 3 ≤ L.d := le_trans (le_max_left _ _) hd0
    exact_mod_cast this
  have hdA : (71 / A) ^ 3 ≤ (L.d : ℝ) := by
    have : ⌈(71 / A) ^ 3⌉₊ ≤ L.d := le_trans (le_max_right _ _) hd0
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hdpos : (0 : ℝ) < L.d := by linarith
  have hm0 : (0 : ℝ) < L.m := by exact_mod_cast L.m_pos
  have hB1 : (1 : ℝ) ≤ L.B := by exact_mod_cast L.B_pos
  have hm1 : (1 : ℝ) ≤ L.m := by exact_mod_cast L.m_pos
  have hdeq : (L.d : ℝ) = L.B * L.m + L.pad := by
    simp [Layout.d]
  have hpad : (0 : ℝ) ≤ L.pad := Nat.cast_nonneg _
  have hBd : (L.B : ℝ) ≤ L.d := by rw [hdeq]; nlinarith
  have hmd : (L.m : ℝ) ≤ L.d := by rw [hdeq]; nlinarith
  -- t = d^{-10}
  set t : ℝ := (L.d : ℝ) ^ (-10 : ℤ) with ht
  have htpos : 0 < t := zpow_pos hdpos _
  have ht1 : t ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hP := prob_clause L n γ t hn htpos ht1
  have htinv : 1 / t ^ 2 = (L.d : ℝ) ^ 20 := by
    rw [ht, zpow_neg, zpow_ofNat, inv_pow, one_div, inv_inv, ← pow_mul]
  -- (n j)⁻¹ ≤ exp(-κ m)
  have hnj : ∀ j, (n j : ℝ)⁻¹ ≤ Real.exp (-(κmin * L.m)) := by
    intro j
    have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast (hn j).1
    have h1 := hrate j
    unfold rate at h1
    rw [le_div_iff₀ hm0] at h1
    have h2 : Real.exp (κmin * L.m) ≤ n j := by
      rw [← Real.exp_log (show (0:ℝ) < n j by linarith)]
      exact Real.exp_le_exp.2 h1
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h2
  have hsum : ∑ j, (n j : ℝ)⁻¹ ≤ L.B * Real.exp (-(κmin * L.m)) := by
    calc ∑ j, (n j : ℝ)⁻¹ ≤ ∑ _j : Fin L.B, Real.exp (-(κmin * L.m)) :=
          Finset.sum_le_sum (fun j _ => hnj j)
      _ = L.B * Real.exp (-(κmin * L.m)) := by simp
  -- m ≥ A-type lower bound
  have hlogd : 1 ≤ Real.log L.d := by
    rw [Real.le_log_iff_exp_le hdpos]
    have := Real.exp_one_lt_d9
    linarith
  have hm2 : (L.d : ℝ) ^ (2 / 3 : ℝ) / K ≤ L.m := by
    refine le_trans ?_ hm
    apply div_le_div_of_nonneg_right _ hK.le
    have : 1 ≤ Real.log L.d ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogd (by norm_num)
    have h0 : 0 ≤ (L.d : ℝ) ^ (2 / 3 : ℝ) := by positivity
    nlinarith
  have hexp : 4 * (L.d : ℝ) ^ 23 ≤ Real.exp (κmin / 2 * L.m) := by
    refine (poly_le_exp A hA L.d hdA (by linarith)).trans (Real.exp_le_exp.2 ?_)
    rw [hAdef]
    have : κmin / (2 * K) * (L.d : ℝ) ^ (2 / 3 : ℝ) = κmin / 2 * ((L.d : ℝ) ^ (2 / 3 : ℝ) / K) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hm2 (by positivity)
  calc (L.instanceLaw n).real {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ t}
      ≤ 4 * (L.m : ℝ) ^ 2 / t ^ 2 * ∑ j, (n j : ℝ)⁻¹ := hP
    _ = 4 * (L.m : ℝ) ^ 2 * (1 / t ^ 2) * ∑ j, (n j : ℝ)⁻¹ := by ring
    _ ≤ 4 * (L.d : ℝ) ^ 2 * (L.d : ℝ) ^ 20 * (L.d * Real.exp (-(κmin * L.m))) := by
        rw [htinv]
        have he : 0 ≤ Real.exp (-(κmin * L.m)) := (Real.exp_pos _).le
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hBd he)
    _ = 4 * (L.d : ℝ) ^ 23 * Real.exp (-(κmin * L.m)) := by ring
    _ ≤ Real.exp (κmin / 2 * L.m) * Real.exp (-(κmin * L.m)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp (-(κmin / 2) * L.m) := by rw [← Real.exp_add]; ring_nf

end F10
end

open ParallelDiffusionLB.NearIsotropic in
theorem solution (κmin K : ℝ) (hκ : 0 < κmin) (hK : 0 < K) :
    (∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ (L : Layout) (n : Fin L.B → ℕ) (γ : ℝ), d₀ ≤ L.d → 0 < γ →
      L.sizesValid n →
      ((L.d : ℝ) ^ (2/3 : ℝ) * Real.log L.d ^ (1/3 : ℝ)) / K ≤ L.m →
      (∀ j, κmin ≤ rate L.m (n j)) →
      (L.instanceLaw n).real {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ ((L.d : ℝ) ^ (-10 : ℤ))} ≤
        Real.exp (-c * L.m)) ∧
    (∀ (L : Layout) (n : Fin L.B → ℕ) (γ t : ℝ), L.sizesValid n → 0 < γ →
      0 < t → t ≤ 1 →
      (L.instanceLaw n).real {S | ¬ IsNearIsotropic (L.targetLaw S γ) γ t} ≤
        4 * (L.m : ℝ) ^ 2 / t ^ 2 * ∑ j, (n j : ℝ)⁻¹) :=
  ⟨F10.exp_clause κmin K hκ hK, fun L n γ t hn _ ht ht1 => F10.prob_clause L n γ t hn ht ht1⟩

