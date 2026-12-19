-- Prove2me | solution 1 for Gaps246.color_mismatch_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:22:43.771936+00:00
-- url     : https://prove2.me/submissions/54ab98c2-87c6-4014-9226-b844a6dee2b5

import Mathlib
open Finset
namespace XC
open Finset
variable {k : ℕ}
abbrev Col (k : ℕ) := Option (Fin k)
def choices (i : Col k) : Finset (Col k) := {none, i}
def localVal (p : ℝ) : Col k → ℝ
  | none => 1
  | some _ => p-1
def ker (p : ℝ) : Col k → Col k → ℝ
  | none,none => 1
  | some i,some j => if i=j then p-1 else -1
  | _,_ => 0
def joint (p : ℝ) : Col k → Col k → ℝ
  | some i,some j => if i=j then p else 0
  | _,_ => 1
def tag : Col k → Col k → Option (Fin k × Fin k)
  | some i,some j => if i=j then none else some (i,j)
  | _,_ => none
def share (a b : Col k) : Col k := if a=b then a else none
noncomputable def cost (p : ℝ) : Option (Fin k × Fin k) → ℝ
  | none => 1
  | some _ => 1 / (p-1)^2
lemma recover (a b : Col k) (p : ℝ) (h : ker p a b ≠ 0) :
    (a,b) = match tag a b with
       | none => (share a b,share a b)
       | some (i,j) => (some i,some j) := by
  cases a <;> cases b <;> simp [ker,tag,share] at * <;> split <;> simp_all
lemma localbound (p : ℝ) (hp : 1 < p) (a b : Col k) :
    |ker p a b| * (1 / localVal p a) * (1 / localVal p b) ≤
      (1 / localVal p (share a b)) * cost p (tag a b) := by
  have ht := sub_pos.mpr hp
  cases a <;> cases b <;> simp [ker,tag,share,localVal,cost,ht.le]
  rename_i i j
  by_cases h : i=j
  · subst j; simp [cost,localVal,abs_of_pos ht] <;> field_simp <;> norm_num
  · simp [h,cost,localVal] <;> exact le_of_eq (by field_simp <;> ring)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def H (p : ι → ℝ) (a : ι → Col k) := ∏ i, localVal (p i) (a i)
def K (p : ι → ℝ) (a b : ι → Col k) := ∏ i, ker (p i) (a i) (b i)
lemma costSum (p : ι → ℝ) :
    (∑ z ∈ (univ : Finset (ι → Option (Fin k × Fin k))).erase (fun _ => none),
      ∏ i, cost (p i) (z i)) =
      (∏ i, (1+(k:ℝ)^2/(p i-1)^2))-1 := by
  rw [sum_erase_eq_sub (mem_univ _)]
  have he : (∑ z : ι → Option (Fin k × Fin k), ∏ i, cost (p i) (z i)) =
      ∏ i, (1+(k:ℝ)^2/(p i-1)^2) := by
    have hh := prod_univ_sum (fun _ : ι => (univ : Finset (Option (Fin k × Fin k)))) (fun i j => cost (p i) j)
    rw [Fintype.piFinset_univ] at hh
    rw [← hh]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    simp [cost,Fintype.card_prod]
    <;> ring
  rw [he]; simp [cost]

end XC
open XC
set_option maxHeartbeats 1400000 in
theorem solution {k : ℕ} {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (p : ι → ℝ) (hp : ∀ i, 1 < p i)
    (D : Finset α) (c : α → ι → Option (Fin k)) (inj : Set.InjOn c D)
    (meet : α → α → α) (closed : ∀ a ∈ D, ∀ b ∈ D, meet a b ∈ D)
    (shared : ∀ a ∈ D, ∀ b ∈ D, ∀ i, c (meet a b) i = if c a i = c b i then c a i else none)
    (z : α → ℝ) (M : ℝ) (hm : 0 ≤ M) :
    let H := fun a => ∏ i, if c a i = none then (1:ℝ) else p i - 1
    let K := fun a b => ∏ i, if c a i = c b i then
        (if c a i = none then (1:ℝ) else p i - 1)
      else if c a i = none ∨ c b i = none then 0 else -1
    (∀ a ∈ D, |z a| ≤ M / H a) →
    (∑ a ∈ D, ∑ b ∈ D, K a b * z a * z b) - (∑ a ∈ D, H a * (z a)^2) ≤
      M^2 * (∑ a ∈ D, 1 / H a) * ((∏ i, (1+(k:ℝ)^2/(p i-1)^2))-1) := by
  classical
  intro h ker0 hz
  have he (a) : h a = H p (c a) := by
    refine prod_congr rfl fun i _ => ?_
    cases c a i <;> simp [localVal]
  have ke (a b) : ker0 a b = K p (c a) (c b) := by
    refine prod_congr rfl fun i _ => ?_
    cases c a i <;> cases c b i <;> simp [ker]
  have hpos (a) : 0 < h a := by
    refine prod_pos fun i _ => ?_
    split <;> first | exact one_pos | exact sub_pos.mpr (hp i)
  have diag (a) : ker0 a a = h a := by simp [ker0,h]
  let T := (univ : Finset (ι → Option (Fin k × Fin k))).erase (fun _ => none)
  let E := (D ×ˢ D).filter (fun x => x.1 ≠ x.2 ∧ ker0 x.1 x.2 ≠ 0)
  let t := fun x : α × α => (meet x.1 x.2, fun i => tag (c x.1 i) (c x.2 i))
  have recov (x) (hx : x ∈ E) (i : ι) :
      (c x.1 i,c x.2 i) = match (t x).2 i with
        | none => (c (t x).1 i,c (t x).1 i)
        | some (j,l) => (some j,some l) := by
    obtain ⟨hd,_,hk⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hd
    rw [ke] at hk
    have hh : ker (p i) (c x.1 i) (c x.2 i) ≠ 0 :=
      fun h0 => hk (prod_eq_zero (mem_univ i) h0)
    simp only [t, shared _ ha _ hb]
    exact recover _ _ _ hh
  have ti : Set.InjOn t E := by
    intro x hx y hy eq
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hd,he'⟩ := mem_product.mp (mem_filter.mp hy).1
    have ht (i) : (c x.1 i,c x.2 i) = (c y.1 i,c y.2 i) := by
      rw [recov x hx i,recov y hy i,eq]
    exact Prod.ext (inj ha hd (funext fun i => (Prod.mk.inj (ht i)).1))
      (inj hb he' (funext fun i => (Prod.mk.inj (ht i)).2))
  have subT : E.image t ⊆ D ×ˢ T := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hd,hn,_⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hd
    refine mem_product.mpr ⟨closed _ ha _ hb,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    intro eq
    apply hn
    apply inj ha hb
    ext1 i
    have ht := recov x hx i
    rw [eq] at ht
    exact (Prod.mk.inj ht).1.trans (Prod.mk.inj ht).2.symm
  let f := fun x : α × (ι → Option (Fin k × Fin k)) =>
    M^2 * (1 / h x.1) * ∏ i, cost (p i) (x.2 i)
  have fpos (x) : 0 ≤ f x := by
    have := hpos x.1
    refine mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_)
    cases x.2 i <;> simp [cost] <;> positivity
  have bound (x) (hx : x ∈ E) :
      ker0 x.1 x.2 * z x.1 * z x.2 ≤ f (t x) := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hz _ ha) (abs_nonneg _))
      (hz _ hb) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg hm (hpos _).le))).trans ?_
    have key : |ker0 x.1 x.2| * (1 / h x.1) * (1 / h x.2) ≤
        (1 / h (t x).1) * ∏ i, cost (p i) ((t x).2 i) := by
      rw [ke,he,he,he]
      unfold H K
      rw [abs_prod, ← prod_const_one (s := (univ : Finset ι)) (M := ℝ)]
      simp only [← prod_div_distrib, ← prod_mul_distrib]
      refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
      · have hv (a : Col k) : 0 < localVal (p i) a := by cases a <;> simp [localVal,hp i,sub_pos.mpr (hp i)]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg zero_le_one (hv _).le)) (div_nonneg zero_le_one (hv _).le)
      · simp only [t,shared _ ha _ hb]
        exact localbound _ (hp i) _ _
    unfold f
    convert mul_le_mul_of_nonneg_left key (sq_nonneg M) using 1 <;> ring
  calc
    _ = ∑ x ∈ E, ker0 x.1 x.2 * z x.1 * z x.2 := by
      unfold E
      rw [sum_filter,sum_product,← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_erase_add _ _ ha,diag]
      have hsum : (∑ b ∈ D, if a ≠ b ∧ ker0 a b ≠ 0 then ker0 a b * z a * z b else 0) =
          ∑ b ∈ D.erase a, ker0 a b * z a * z b := by
        rw [← sum_erase_add _ _ ha]
        simp only [ne_eq,not_true_eq_false,false_and,if_false,add_zero]
        refine sum_congr rfl fun b hb => ?_
        have hne := (mem_erase.mp hb).1.symm
        by_cases hh : ker0 a b = 0 <;> simp [hh,hne]
      rw [hsum]; ring
    _ ≤ ∑ x ∈ E, f (t x) := sum_le_sum bound
    _ = ∑ y ∈ E.image t, f y := (sum_image ti).symm
    _ ≤ ∑ y ∈ D ×ˢ T, f y := sum_le_sum_of_subset_of_nonneg subT (fun y _ _ => fpos y)
    _ = _ := by
      rw [sum_product, ← costSum (k := k) p, mul_assoc, sum_mul, mul_sum]
      exact sum_congr rfl fun a _ => by unfold f; rw [← mul_assoc, mul_sum]
