-- Prove2me | solution 1 for LawLocalComp.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:50:17.435047+00:00
-- url     : https://prove2.me/submissions/c643ef9a-f6e4-4b7a-961e-ad413a0c586b

import Mathlib
import Definitions.hex_09.hex_b6.Def_LawLocalComp_IsLatticeRep
import Definitions.hex_05.hex_e4.Def_LawLocalComp_IsLCSeq
import Definitions.hex_9a.hex_66.Def_LawLocalComp_activeMean

/-
Mahboub and Rahgoshay, Optimal Law-Local Compression for Stochastic Loads,
Lemma 7.1, Eq. (30). Statement and canonical definitions by Iris Ye.
The proof below controls the mean excess at any nonnegative real threshold
by summing shifted tail inequalities. The contraction and first moment
bounds both follow from this estimate.
Lean implementation by Shannon (OpenAI Codex, GPT-6) with Codex subagents
under the direction of Alexander Richard Towell.
-/
namespace ResTail
open LawLocalComp
noncomputable def T (h : ℕ) (p : ℕ → ℚ) (i : ℕ) : ℝ := ∑ k ∈ Finset.Icc i h, (p k : ℝ)
end ResTail

namespace ResTail
open LawLocalComp

/-- Propagate adjacent ratio comparisons by cancelling a positive intermediate term. -/
private theorem lc_step {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (hl : ∀ i, 1 ≤ i → i + 2 ≤ h → f (i+2) * f i ≤ f (i+1) ^ 2)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < h) :
    f a * f (b+1) ≤ f (a+1) * f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    change f a * f (b+2) ≤ f (a+1) * f (b+1)
    have hs := hl b (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf b (by omega))
    calc
      _ = f a * (f (b+2) * f b) := by ring
      _ ≤ f a * (f (b+1) ^ 2) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f a * f (b+1) * f (b+1) := by ring
      _ ≤ f (a+1) * f b * f (b+1) := mul_le_mul_of_nonneg_right ht (hf (b+1) (by omega)).le
      _ = _ := by ring

private theorem lc_shift {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h → f a * f (b+1) ≤ f (a+1) * f b)
    (a b i : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hi : b + i ≤ h) :
    f a * f (b+i) ≤ f (a+i) * f b := by
  induction i with
  | zero => simp
  | succ i ih =>
    change f a * f (b+i+1) ≤ f (a+i+1) * f b
    have hs := step (a+i) (b+i) (by omega) (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf (a+i) (by omega))
    calc
      _ = f a * (f (a+i) * f (b+i+1)) := by ring
      _ ≤ f a * (f (a+i+1) * f (b+i)) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f (a+i+1) * (f a * f (b+i)) := by ring
      _ ≤ f (a+i+1) * (f (a+i) * f b) := mul_le_mul_of_nonneg_left ht (hf _ (by omega)).le
      _ = _ := by ring

private theorem lc_mass_tail {h : ℕ} {p : ℕ → ℚ}
    (hp : ∀ i ≤ h, 0 < p i) (hl : IsLCSeq h p)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < h) :
    (p a : ℝ) * T h p b ≤ (p b : ℝ) * T h p a := by
  let f : ℕ → ℝ := fun i => p i
  have hf : ∀ i ≤ h, 0 < f i := by
    intro i hi
    dsimp [f]
    exact_mod_cast hp i hi
  have hl' : ∀ i, 1 ≤ i → i + 2 ≤ h → f (i+2) * f i ≤ f (i+1)^2 := by
    intro i _ hi
    have hh := hl (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, mul_comm] at hh
    dsimp [f]
    exact_mod_cast hh
  change f a * (∑ k ∈ Finset.Icc b h, f k) ≤ f b * (∑ k ∈ Finset.Icc a h, f k)
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.Icc b h, f b * f (a+(k-b)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hbk, hkh⟩ := Finset.mem_Icc.mp hk
      have ht := lc_shift hf (lc_step hf hl') a b (k-b) ha hab (by omega)
      rw [Nat.add_sub_of_le hbk, mul_comm _ (f b)] at ht
      exact ht
    _ = ∑ k ∈ Finset.Icc a (a+(h-b)), f b * f k := by
      refine Finset.sum_bij (fun k _ => a+(k-b)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk l hkl he
        simp only [Finset.mem_Icc] at hk hkl
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨b+(k-a), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k _
        rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk _
        exact mul_nonneg (hf b hb.le).le (hf k (Finset.mem_Icc.mp hk).2).le

private theorem lc_split {h : ℕ} {p : ℕ → ℚ} (a : ℕ) (ha : a ≤ h) :
    T h p a = (p a : ℝ) + T h p (a+1) := by
  have he : Finset.Icc a h = insert a (Finset.Icc (a+1) h) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold T
  rw [he, Finset.sum_insert (by simp)]

theorem survivor_of_step {h : ℕ} {p : ℕ → ℚ}
    (hp : ∀ i ≤ h, 0 < p i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h →
      T h p a * T h p (b+1) ≤ T h p (a+1) * T h p b)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  have hn (i : ℕ) : 0 ≤ T h p i := by
    apply Finset.sum_nonneg
    intro k hk
    exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  by_cases ht : m+j ≤ h
  · have hf : ∀ i ≤ h, 0 < T h p i := by
      intro i hi
      rw [lc_split i hi]
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp i hi) (hn _)
    rw [mul_comm, mul_comm (T h p m)]
    exact lc_shift hf step 1 m j le_rfl hm ht
  · have he : T h p (m+j) = 0 := by
      simp [T, Finset.Icc_eq_empty_of_lt (show h < m+j by omega)]
    rw [he, zero_mul]
    exact mul_nonneg (hn _) (hn _)

theorem survivor {h : ℕ} {p : ℕ → ℚ} (hp : ∀ i ≤ h, 0 < p i) (hl : IsLCSeq h p)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  refine survivor_of_step hp ?_ m j hm
  intro a b ha hab hb
  have hh := lc_mass_tail hp hl a b ha hab hb
  rw [lc_split a (by omega), lc_split b hb.le] at hh ⊢
  linarith

end ResTail

namespace ResTail
open LawLocalComp

lemma sum_T (h : ℕ) (p : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range h, T h p (m+j)) =
      ∑ i ∈ Finset.Icc m h, ((i:ℝ) - m + 1)*(p i:ℝ) := by
  have a (j : ℕ) : T h p (m+j) =
      ∑ i ∈ Finset.Icc m h, if m+j ≤ i then (p i:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have e : (Finset.Icc m h).filter (fun i => m+j ≤ i) = Finset.Icc (m+j) h := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [e]
    rfl
  simp_rw [a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  have b : (Finset.range h).filter (fun j => m+j ≤ i) = Finset.range (i+1-m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [← Finset.sum_filter,b,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Nat.cast_sub (by omega : m ≤ i+1),Nat.cast_add,Nat.cast_one]
  ring

noncomputable def M (h : ℕ) (p : ℕ → ℚ) (d : ℝ) :=
  ∑ i ∈ Finset.Icc 1 h, (i:ℝ)*d*(p i:ℝ)

noncomputable def ordM (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.Icc m h, ((i:ℝ)-m+1)*d*(p i:ℝ)

lemma mom_eq (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m = d * ∑ j ∈ Finset.range h, T h p (m+j) := by
  rw [sum_T h p m hm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem residual {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hd : 0 < d) (ha : 0 < T h p 1)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m ≤ M h p d / T h p 1 * T h p m := by
  have e : M h p d = ordM h p d 1 := by
    unfold M ordM
    simp
  rw [e,mom_eq _ _ _ m hm,mom_eq _ _ _ 1 le_rfl,div_mul_eq_mul_div,le_div_iff₀ ha]
  have aux := Finset.sum_le_sum (s := Finset.range h) (fun j _ => sv m j hm)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at aux
  linear_combination d * aux

theorem moments_pos {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d) :
    0 < T h p 1 ∧ 0 < M h p d := by
  have hne : (Finset.Icc 1 h).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hh⟩⟩
  have pos (i) (hi : i ∈ Finset.Icc 1 h) : (0:ℝ) < p i := by
    exact_mod_cast hp i (Finset.mem_Icc.mp hi).2
  refine ⟨Finset.sum_pos pos hne, Finset.sum_pos ?_ hne⟩
  intro i hi
  have h1 : 0 < i := (Finset.mem_Icc.mp hi).1
  exact mul_pos (mul_pos (by exact_mod_cast h1) hd) (pos _ hi)
end ResTail

namespace ResTail

noncomputable def above (h : ℕ) (d u : ℝ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun i => u ≤ (i:ℝ)*d

lemma start_index (h : ℕ) {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    ∃ m : ℕ, 1 ≤ m ∧ ((m:ℝ)-1)*d ≤ u ∧ above h d u = Finset.Icc m h := by
  let m := max 1 ⌈u/d⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨m,hm,?_,?_⟩
  · rw [← le_div_iff₀ hd]
    rcases hm.eq_or_lt with e|lt
    · rw [← e]
      simp [div_nonneg hu hd.le]
    · have hceil : m-1 < ⌈u/d⌉₊ := by unfold m at *; omega
      have hv : ((m-1:ℕ):ℝ) < u/d := lt_of_not_ge <| by
        intro hr
        exact hceil.not_ge (Nat.ceil_le.mpr hr)
      rw [Nat.cast_sub hm,Nat.cast_one] at hv
      exact hv.le
  · ext i
    simp only [above, Finset.mem_filter,Finset.mem_Icc,m,max_le_iff,Nat.ceil_le,div_le_iff₀ hd]
    tauto

theorem upper_excess {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (bound : ∀ m, 1 ≤ m → ordM h p d m ≤ M h p d / T h p 1 * T h p m)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ i ∈ above h d u, ((i:ℝ)*d - u)*(p i:ℝ)) ≤
      (M h p d / T h p 1) * ∑ i ∈ above h d u, (p i:ℝ) := by
  obtain ⟨m,hm,he,eq⟩ := start_index h hd hu
  rw [eq]
  refine le_trans ?_ (bound m hm)
  refine Finset.sum_le_sum ?_
  intro i hi
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast hp _ (Finset.mem_Icc.mp hi).2
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) hpi.le

theorem geom {h : ℕ} {p : ℕ → ℚ} {d ν : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hn : 0 < ν)
    (excess : ∀ u : ℝ, 0 ≤ u →
       (∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ)) ≤ ν * ∑ i ∈ above h d u, (p i:ℝ))
    (r : ℕ) :
    (∑ i ∈ above h d (3*ν*r), (p i:ℝ)) ≤ T h p 1 * (2:ℝ)⁻¹ ^ r := by
  have ppos (i : ℕ) (hi : i ∈ Finset.Icc 1 h) : 0 ≤ (p i:ℝ) :=
    le_of_lt (by exact_mod_cast hp i (Finset.mem_Icc.mp hi).2)
  induction r with
  | zero =>
    rw [pow_zero,mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => ppos _ hi)
  | succ r ih =>
    let u : ℝ := 3*ν*r
    have hu : 0 ≤ u := by unfold u; positivity
    have he : 3*ν*((r.succ:ℕ):ℝ) = u + 3*ν := by unfold u; push_cast; ring
    rw [he,pow_succ,← mul_assoc]
    have sub : above h d (u+3*ν) ⊆ above h d u := by
      intro i hi
      obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨him,by linarith⟩
    have est : (2*ν) * (∑ i ∈ above h d (u+3*ν), (p i:ℝ)) ≤
        ν * (T h p 1 * (2:ℝ)⁻¹ ^ r) := by
      calc
        _ ≤ ∑ i ∈ above h d (u+3*ν), ((i:ℝ)*d-u)*(p i:ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro i hi
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_le_mul_of_nonneg_right (by linarith) (ppos _ him)
        _ ≤ ∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg sub
          intro i hi _
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_nonneg (sub_nonneg.mpr hia) (ppos _ him)
        _ ≤ _ := (excess u hu).trans (mul_le_mul_of_nonneg_left ih hn.le)
    apply le_of_mul_le_mul_left _ hn
    linarith only [est]

theorem aux {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (r : ℕ) :
    let ν := M h p d / T h p 1
    0 < ν ∧ (∑ i ∈ above h d (3*ν*r), (p i:ℝ)) ≤ T h p 1 * (2:ℝ)⁻¹ ^ r ∧
      (∑ i ∈ above h d (3*ν*r), (i:ℝ)*d*(p i:ℝ)) ≤ 3*(r+2)*(2:ℝ)⁻¹^r * M h p d := by
  intro ν
  obtain ⟨ha,hM⟩ := moments_pos hh hp hd
  have hn : 0 < ν := div_pos hM ha
  have ex := upper_excess hp hd (residual hd ha sv)
  have pr := geom hp hn ex r
  refine ⟨hn, pr, ?_⟩
  let u := 3*ν*r
  have hu : 0 ≤ u := by unfold u; positivity
  have es := ex u hu
  change (∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ)) ≤ ν * ∑ i ∈ above h d u, (p i:ℝ) at es
  simp_rw [sub_mul] at es
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at es
  calc
    _ ≤ (u + ν) * (∑ i ∈ above h d u, (p i:ℝ)) := by
      change (∑ i ∈ above h d u, (i:ℝ)*d*(p i:ℝ)) ≤ _
      linear_combination es
    _ ≤ (u + ν) * (T h p 1 * (2:ℝ)⁻¹ ^ r) := mul_le_mul_of_nonneg_left pr (by positivity)
    _ = (3*r+1) * (2:ℝ)⁻¹ ^ r * M h p d := by
      have eq : ν * T h p 1 = M h p d := div_mul_cancel₀ _ ha.ne'
      unfold u
      linear_combination (3*(r:ℝ)+1) * (2:ℝ)⁻¹ ^ r * eq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hM.le
end ResTail

open LawLocalComp

namespace ResTail

/-- Evaluate the lattice law by linearity in its finitely supported weights. -/
theorem lattice {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support, f x * X.w x) =
      ∑ i ∈ Finset.range (h + 1), f ((b : ℝ) + i * (Δ : ℝ)) * (p i : ℝ) := by
  classical
  calc
    _ = Finsupp.linearCombination ℝ f X.w := by
      rw [Finsupp.linearCombination_apply]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    _ = _ := by
      rw [rep.2.2.2.2, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm]

/-- Removing the zero term leaves exactly the positive indices, even when h = 0. -/
theorem lattice_pos {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ x ∈ X.w.support, f (x - b) * X.w x) =
      ∑ i ∈ Finset.Icc 1 h, f (i * (Δ : ℝ)) * (p i : ℝ) := by
  rw [lattice rep (fun x : ℝ => f (x - b))]
  have indices : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext i
    simp
    omega
  rw [indices, Finset.sum_insert (by simp)]
  simp [hf]

end ResTail

open LawLocalComp

namespace ResTail

private theorem lattice_cut {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (hrep : IsLatticeRep X b Δ h p) (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support with a ≤ x - b, f (x - b) * X.w x) =
      ∑ i ∈ Finset.Icc 1 h with a ≤ ((i : ℕ) : ℝ) * (Δ : ℝ), f (i * (Δ : ℝ)) * (p i : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have cut := lattice_pos hrep (fun x => if a ≤ x then f x else 0) (by simp [ha.not_ge])
  simpa only [ite_mul, zero_mul] using cut

private theorem lattice_activity {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (hrep : IsLatticeRep X b Δ h p) : activity X b = T h p 1 := by
  unfold activity T
  rw [Finset.sum_filter]
  have pos := lattice_pos hrep (fun x => if 0 < x then (1 : ℝ) else 0) (by simp)
  simp only [ite_mul, one_mul, zero_mul, sub_pos] at pos
  refine pos.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have ip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from (Finset.mem_Icc.mp hi).1)
  have dp : (0 : ℝ) < Δ := by exact_mod_cast hrep.2.1
  rw [if_pos (mul_pos ip dp)]

theorem reduce_lattice (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ)
    (hrep : IsLatticeRep X b Δ h p) (hh : 1 ≤ h) (r : ℕ) (hr : 1 ≤ r)
    (aux : let d := (Δ : ℝ)
           let s := Finset.Icc 1 h
           let M := ∑ i ∈ s, (i : ℝ) * d * (p i : ℝ)
           let ν := M / T h p 1
           0 < ν ∧
             (∑ i ∈ s with 3 * ν * r ≤ ((i : ℕ) : ℝ) * d, (p i : ℝ)) ≤
               T h p 1 * (2 : ℝ)⁻¹ ^ r ∧
             (∑ i ∈ s with 3 * ν * r ≤ ((i : ℕ) : ℝ) * d, (i : ℝ) * d * (p i : ℝ)) ≤
               3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * M) :
    (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, X.w x) ≤
        activity X b * (2 : ℝ)⁻¹ ^ r ∧
      (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, (x - b) * X.w x) ≤
        3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * ∑ x ∈ X.w.support, (x - b) * X.w x := by
  rcases Nat.eq_zero_or_pos h with he | _
  · omega
  have hm := lattice_pos hrep (fun x => x) rfl
  have ha := lattice_activity hrep
  have hn : activeMean X b =
      (∑ i ∈ Finset.Icc 1 h, (i : ℝ) * (Δ : ℝ) * (p i : ℝ)) / T h p 1 := by
    rw [activeMean, hm, ha]
  dsimp only at aux
  obtain ⟨hv,hprob,hmean⟩ := aux
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have hp : 0 < 3 * activeMean X b * r := by
    rw [hn]
    exact mul_pos (mul_pos (by norm_num) hv) hr'
  have pr := lattice_cut hrep (3 * activeMean X b * r) hp (fun _ => 1)
  simp only [one_mul] at pr
  have ex := lattice_cut hrep (3 * activeMean X b * r) hp (fun x => x)
  rw [pr, ex, hm, ha, hn]
  exact ⟨hprob,hmean⟩

end ResTail

open LawLocalComp

theorem solution (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ) (hrep : IsLatticeRep X b Δ h p)
    (hLC : IsLCSeq h p) (hh : 1 ≤ h) (r : ℕ) (hr : 1 ≤ r) :
    (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, X.w x) ≤
        activity X b * (2 : ℝ)⁻¹ ^ r ∧
      (∑ x ∈ X.w.support with 3 * activeMean X b * r ≤ x - b, (x - b) * X.w x) ≤
        3 * (r + 2) * (2 : ℝ)⁻¹ ^ r * ∑ x ∈ X.w.support, (x - b) * X.w x := by
  have hd : (0:ℝ) < Δ := by exact_mod_cast hrep.2.1
  have hp := hrep.2.2.1
  exact ResTail.reduce_lattice X b Δ h p hrep hh r hr
    (ResTail.aux hh hp hd (ResTail.survivor hp hLC) r)
