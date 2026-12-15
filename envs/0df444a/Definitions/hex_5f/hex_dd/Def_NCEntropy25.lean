-- Prove2me | Definitions.hex_5f.hex_dd.Def_NCEntropy25
-- name    : NCEntropy25
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:58:13.055726+00:00
-- url     : https://prove2.me/theorems/5fdde2f4-9771-5c43-b71d-0ec72bd0b78c
-- title:
--   Failed returns of short walks in the type graph
-- statement:
--   A walk of length two or three in the type graph lifts to the sites using the permutations at its successive targets. Counting the starting sites where a lifted cycle fails to return measures its defect. The two degree bounds control the number of extra paths created by extending a failed two-step return at either end.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.RootDefect, Noncomputability.TypeSums, Noncomputability.ReturnSums, Noncomputability.BrokenCost.

import Definitions.hex_5e.hex_da.Def_NCEntropy24

/- Noncomputability.RootDefect -/
section
/-! # Counting the failures of all rooted short cycles -/

namespace Noncomputability.Sampling.Pivot
open PermutationTest Finset

variable {n k : ℕ} (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)

include cycles in
private theorem pair_unique {a b : Fin k} (hab : (a,b) ∈ R.pairs) :
    (b,a) ∉ R.pairs := by
  intro hba
  have bad : Relations.Dart.forward (R := R) ⟨(a,b),hab⟩ = .backward ⟨(b,a),hba⟩ :=
    cycles.simple rfl
  contradiction

include cycles in
private theorem triple_unique {a b c : Fin k} (habc : (a,b,c) ∈ R.triples) :
    (b,c,a) ∉ R.triples := by
  intro hbca
  have bad : Relations.Dart.second (R := R) ⟨(a,b,c),habc⟩ = .first ⟨(b,c,a),hbca⟩ :=
    cycles.simple rfl
  contradiction

private def rotate : Equiv.Perm (Fin k × Fin k × Fin k) where
  toFun t := (t.2.1,t.2.2,t.1)
  invFun t := (t.2.2,t.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (H : Edges k) (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (σ : Fin k → PermutationTest.Perm n)
include cycles types

/-- Each designated two-cycle has two possible starting types. -/
theorem root_d₂ :
    (∑ a, ∑ b, if (a,b) ∈ H ∧ (b,a) ∈ H then
      PermutationTest.dist ((σ b).trans (σ a)) (Equiv.refl _) else 0) = 2 * R.D₂ σ := by
  let f := fun t : Fin k × Fin k => if t ∈ R.pairs then
    PermutationTest.dist ((σ t.1).trans (σ t.2)) (Equiv.refl _) else 0
  have sum : (∑ t, f t) = R.D₂ σ := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  have swap := (Equiv.prodComm (Fin k) (Fin k)).sum_comp f
  rw [sum] at swap
  rw [Fintype.sum_prod_type] at sum swap
  rw [two_mul,← congrArg₂ (· + ·) sum swap]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have iff' : ((a,b) ∈ H ∧ (b,a) ∈ H) ↔ (a,b) ∈ R.pairs ∨ (b,a) ∈ R.pairs := by
    rw [types,types,cycles.two]
  rw [if_congr iff' rfl rfl]
  by_cases h : (a,b) ∈ R.pairs
  · simpa [f,h,pair_unique R cycles h] using dist_rotate (σ b) (σ a)
  · simp [f,h]

/-- The product of the target permutations starts one step after the
chosen root. Cyclic invariance puts all three rotations in the same sum. -/
theorem root_d₃ :
    (∑ a, ∑ b, ∑ c, if (a,b) ∈ H ∧ (b,c) ∈ H ∧ (c,a) ∈ H then
      PermutationTest.dist (((σ b).trans (σ c)).trans (σ a)) (Equiv.refl _) else 0) =
      3 * R.D₃ σ := by
  let f := fun t : Fin k × Fin k × Fin k => if t ∈ R.triples then
    PermutationTest.dist (((σ t.1).trans (σ t.2.1)).trans (σ t.2.2)) (Equiv.refl _) else 0
  have sum : (∑ t, f t) = R.D₃ σ := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  have left := (Equiv.sum_comp rotate f).trans sum
  have right := (Equiv.sum_comp rotate.symm f).trans sum
  simp only [Fintype.sum_prod_type] at sum left right
  rw [show 3 * R.D₃ σ = R.D₃ σ + R.D₃ σ + R.D₃ σ by ring,
      ← congrArg₂ (· + ·) (congrArg₂ (· + ·) sum left) right]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  change _ = f (a,b,c) + f (b,c,a) + f (c,a,b)
  have iff' : ((a,b) ∈ H ∧ (b,c) ∈ H ∧ (c,a) ∈ H) ↔
      (a,b,c) ∈ R.triples ∨ (b,c,a) ∈ R.triples ∨ (c,a,b) ∈ R.triples := by
    rw [types,types,types,cycles.three]
  rw [if_congr iff' rfl rfl]
  by_cases h : (a,b,c) ∈ R.triples
  · have neg : (c,a,b) ∉ R.triples := fun h' => triple_unique R cycles h' h
    simp only [f,h,neg,triple_unique R cycles h, true_or, if_true, if_false, add_zero]
    exact dist_rotate ((σ b).trans (σ c)) (σ a)
  by_cases h' : (b,c,a) ∈ R.triples
  · simp [f,h,h',triple_unique R cycles h']
  by_cases h'' : (c,a,b) ∈ R.triples
  · simp [f,h,h',h'']
    exact dist_rotate (σ b) ((σ c).trans (σ a))
  · simp [f,h,h',h'']

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TypeSums -/
section
/-! # Summing inequalities over admissible three-step walks -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {k : ℕ} (H : Edges k) (f g : Fin k → Fin k → Fin k → Fin k → ℝ)

theorem type_mono (h : ∀ a b c d, (a,b) ∈ H → (b,c) ∈ H → (c,d) ∈ H →
    f a b c d ≤ g a b c d) : typeSum H f ≤ typeSum H g := by
  unfold typeSum
  refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
    sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
  split
  next path => exact h a b c d path.1 path.2.1 path.2.2
  · exact le_rfl

theorem type_scale (r : ℝ) :
    typeSum H (fun a b c d => r * f a b c d) = r * typeSum H f := by
  simp only [typeSum,mul_sum,mul_ite,mul_zero]

theorem type_add :
    typeSum H (fun a b c d => f a b c d + g a b c d) = typeSum H f + typeSum H g := by
  simp only [typeSum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  split <;> simp

theorem type_sub :
    typeSum H (fun a b c d => f a b c d - g a b c d) = typeSum H f - typeSum H g := by
  simp only [typeSum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  split <;> simp

theorem baseThree_sum (x y : Fin k → ℝ) : typeSum H (baseThree x y) = rootThree 1 H x y := by
  unfold rootThree typeSum
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [baseThree, link, Equiv.Perm.one_apply, show y ∘ (1 : Equiv.Perm (Fin k)) = y from rfl]
  split_ifs <;> first | rfl | tauto

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReturnSums -/
section
/-! # Extensions of failed returns and the two degree bounds -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest
variable {k n : ℕ} (H : Edges k) (σ : Fin k → Perm n)

/-- One rooted defect for each broken two-step return. -/
theorem two_sum (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j) :
    (∑ a, ∑ b, ∑ c, if (a,b) ∈ H ∧ (b,c) ∈ H then returnTwo σ a b c else 0) = 2 * R.D₂ σ := by
  rw [← root_d₂ R cycles H types σ]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp only [returnTwo,if_true]
  · intro c _ ne
    simp only [returnTwo,if_neg ne.symm,ite_self]

/-- A failed three-cycle is counted once per possible starting type. -/
theorem three_sum (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j) :
    typeSum H (returnThree σ) = 3 * R.D₃ σ := by
  rw [← root_d₃ R cycles H types σ,typeSum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp only [returnThree,if_true]
  · intro d _ ne
    simp only [returnThree,if_neg ne.symm,ite_self]

private theorem extensions_le {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    {Δ : ℕ} (degree : (univ.filter p).card ≤ Δ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i, if p i then w else 0) ≤ (Δ:ℝ) * w := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr degree) hw

private theorem return_nonneg (a b c : Fin k) : 0 ≤ returnTwo σ a b c := by
  unfold returnTwo
  split
  · unfold PermutationTest.dist
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (by positivity)
  · exact le_rfl

variable {Δ : ℕ} (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
include cycles types

/-- Append any one of the outgoing arrows after a failed return. -/
theorem prefix_sum (outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ) :
    typeSum H (fun a b c _ => returnTwo σ a b c) ≤ Δ * (2 * R.D₂ σ) := by
  rw [← two_sum H σ R cycles types]
  unfold typeSum
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  by_cases path : (a,b) ∈ H ∧ (b,c) ∈ H
  · simp only [path.1,path.2,true_and,if_true]
    exact extensions_le _ (outdeg c) (return_nonneg σ a b c)
  · rw [if_neg path,mul_zero]
    refine (sum_nonpos fun d _ => ?_)
    exact le_of_eq (if_neg fun h => path ⟨h.1,h.2.1⟩)

/-- Prepend any one of the incoming arrows before a failed return. -/
theorem suffix_sum (indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ) :
    typeSum H (fun _ b c d => returnTwo σ b c d) ≤ Δ * (2 * R.D₂ σ) := by
  rw [← two_sum H σ R cycles types]
  unfold typeSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  by_cases path : (b,c) ∈ H ∧ (c,d) ∈ H
  · simp only [path.1,path.2,and_true,if_true]
    exact extensions_le _ (indeg b) (return_nonneg σ b c d)
  · rw [if_neg path,mul_zero]
    refine (sum_nonpos fun a _ => ?_)
    exact le_of_eq (if_neg fun h => path h.2)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BrokenCost -/
section
/-! # Loss of weight on broken two-cycles and three-cycles -/

/-! ## The value of an open path and the number of failed returns -/

namespace Noncomputability.Sampling.Pivot
open PermutationTest Finset

theorem pathWeight_mem {k : ℕ} (x y : Fin k → ℝ)
    (first : ∀ i, x i ∈ Set.Icc (4/5:ℝ) 1) (second : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (a b : Fin k) : pathWeight x y a b ∈ Set.Icc (0:ℝ) (1/5) := by
  have nn := sub_nonneg.mpr (first b).2
  refine ⟨mul_nonneg (sub_nonneg.mpr (second a).2) nn, ?_⟩
  refine (mul_le_of_le_one_left nn (sub_le_self 1 (second a).1)).trans ?_
  linarith only [(first b).1]

theorem sum_failed {n : ℕ} (p : PermutationTest.Perm n) :
    (∑ v, if v = p v then (0:ℝ) else 1) =
      (n+1:ℝ) * PermutationTest.dist p (Equiv.refl _) := by
  unfold PermutationTest.dist
  rw [mul_div_cancel₀ _ (show (n+1:ℝ) ≠ 0 by positivity)]
  exact sum_congr rfl fun v _ => if_congr eq_comm rfl rfl

end Noncomputability.Sampling.Pivot

/-! ## Variation of a three-arrow contribution when the matching changes -/

namespace Noncomputability.Sampling.Pivot
open PermutationTest Finset

variable {n k : ℕ}

/-- A type return that fails to return to the same physical site. -/
private noncomputable def miss (i j : Fin k) (p : Perm n) (v : Site n) : ℝ :=
  if i = j then if v = p v then 0 else 1 else 0

private theorem miss_sum (i j : Fin k) (p : Perm n) :
    (∑ v, miss i j p v) =
      (n+1:ℝ) * (if i = j then PermutationTest.dist p (Equiv.refl _) else 0) := by
  by_cases h : i = j <;> simp [miss,h,sum_failed]

private theorem miss_nn (i j : Fin k) (p : Perm n) (v : Site n) : 0 ≤ miss i j p v :=
  ite_nonneg (ite_nonneg le_rfl zero_le_one) le_rfl

/-- A failed three-step return loses between 2/15 and 1/3. A gain can
arise only when a repeated type at distance two gives distinct sites. -/
private theorem site_change (σ : Fin k → Perm n) (x y : Fin k → ℝ)
    (a b c d : Fin k) (adj : a ≠ b ∧ b ≠ c ∧ c ≠ d)
    (path : pathWeight x y a d ∈ Set.Icc (0:ℝ) (1/5)) (v : Site n) :
    let diff := tripleWeight σ x y a b c d v - baseThree x y a b c d
    let long := miss a d (((σ b).trans (σ c)).trans (σ d)) v;
    -(1/3)*long ≤ diff ∧ diff ≤ -(2/15)*long +
      (miss a c ((σ b).trans (σ c)) v + miss b d ((σ c).trans (σ d)) (σ b v)) := by
  dsimp only
  by_cases ad : a = d
  · have ac : a ≠ c := by rw [ad]; exact adj.2.2.symm
    have bd : b ≠ d := by rw [← ad]; exact adj.1.symm
    have distinct : (a ≠ c ∨ v ≠ σ c (σ b v)) ∧ (b ≠ d ∨ σ b v ≠ σ d (σ c (σ b v))) :=
      ⟨Or.inl ac,Or.inl bd⟩
    rw [tripleWeight, baseThree, if_pos distinct, if_pos (And.intro ac bd), if_pos ad]
    simp only [miss, Equiv.trans_apply, if_pos ad, if_neg ac, if_neg bd]
    by_cases back : v = σ d (σ c (σ b v))
    · erw [if_pos (And.intro ad back), if_pos back]
      norm_num
    · erw [if_neg (show ¬ (a = d ∧ v = σ d (σ c (σ b v))) from fun h => back h.2),
        if_neg back]
      constructor <;> linarith only [path.1,path.2]
  · have nn := miss_nn a c ((σ b).trans (σ c)) v
    have nn' := miss_nn b d ((σ c).trans (σ d)) (σ b v)
    have long : miss a d (((σ b).trans (σ c)).trans (σ d)) v = 0 := if_neg ad
    simp only [tripleWeight,baseThree,long,ad,false_and,if_false,mul_zero,zero_add]
    by_cases simple : a ≠ c ∧ b ≠ d
    · have live : (a ≠ c ∨ v ≠ σ c (σ b v)) ∧ (b ≠ d ∨ σ b v ≠ σ d (σ c (σ b v))) :=
        ⟨Or.inl simple.1,Or.inl simple.2⟩
      rw [if_pos simple, if_pos live, sub_self]
      exact ⟨le_rfl,add_nonneg nn nn'⟩
    rw [if_neg simple,sub_zero]
    split
    · next distinct =>
      refine ⟨path.1, ?_⟩
      by_cases ac : a = c
      · have failed : miss a c ((σ b).trans (σ c)) v = 1 := by
          rw [miss,if_pos ac,Equiv.trans_apply,if_neg (distinct.1.resolve_left (not_not.mpr ac))]
        linarith only [failed,nn',path.2]
      · have bd : b = d := Classical.byContradiction fun ne => simple ⟨ac,ne⟩
        have failed : miss b d ((σ c).trans (σ d)) (σ b v) = 1 := by
          rw [miss,if_pos bd,Equiv.trans_apply,if_neg (distinct.2.resolve_left (not_not.mpr bd))]
        linarith only [failed,nn,path.2]
    · exact ⟨le_rfl,add_nonneg nn nn'⟩

theorem triple_change (σ : Fin k → Perm n) (x y : Fin k → ℝ)
    (first : ∀ i, x i ∈ Set.Icc (4/5:ℝ) 1) (second : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (a b c d : Fin k) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) :
    let diff := (∑ v, tripleWeight σ x y a b c d v) - (n+1:ℝ) * baseThree x y a b c d;
    -(1/3)*(n+1:ℝ)*returnThree σ a b c d ≤ diff ∧
      diff ≤ -(2/15)*(n+1:ℝ)*returnThree σ a b c d +
        (n+1:ℝ) * (returnTwo σ a b c + returnTwo σ b c d) := by
  have each := site_change σ x y a b c d ⟨ab,bc,cd⟩ (pathWeight_mem x y first second a d)
  have lo := sum_le_sum (s := univ) fun v _ => (each v).1
  have hi := sum_le_sum (s := univ) fun v _ => (each v).2
  have suffix := Equiv.sum_comp (σ b) (miss b d ((σ c).trans (σ d)))
  dsimp only
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, suffix, miss_sum,
    sum_const, card_univ, Site, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at lo hi
  rw [mul_assoc (-(1/3):ℝ), mul_assoc (-(2/15):ℝ), mul_add (n+1:ℝ),
    returnThree, returnTwo, returnTwo]
  exact ⟨lo,hi⟩

end Noncomputability.Sampling.Pivot

/-! ## From failed two-cycles to missing comparison weight -/

namespace Noncomputability.Sampling.Pivot
open PermutationTest Finset
open scoped Classical

variable {n k : ℕ} (R : PermutationTest.Relations (Fin k))
    (cycles : R.ShortCycles) (H : Edges k)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (σ : Fin k → Perm n) (x y : Fin k → ℝ)
    (first : ∀ i, x i ∈ Set.Icc (4/5 : ℝ) 1) (second : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)

/-- A change in weight is possible only on a two-step return to the
original type. Every failure then replaces one half by the path value. -/
private theorem pair_change (a b c : Fin k) :
    (if (a,b) ∈ H ∧ (b,c) ∈ H then ∑ v, pairWeight σ x y a b c v else 0) -
      (n+1:ℝ) * (if (a,b) ∈ H ∧ (b,c) ∈ H then
        (if a = c then (1:ℝ)/2 else pathWeight x y a c) else 0) =
    if c = a then (pathWeight x y a a - 1/2) * ((n+1:ℝ) *
      (if (a,b) ∈ H ∧ (b,a) ∈ H then
        PermutationTest.dist ((σ b).trans (σ a)) (Equiv.refl _) else 0))
    else 0 := by
  by_cases back : c = a
  · subst c
    by_cases arrows : (a,b) ∈ H ∧ (b,a) ∈ H
    · have step (v : Site n) : pairWeight σ x y a b a v =
          1/2 + (pathWeight x y a a - 1/2) *
            (if v = ((σ b).trans (σ a)) v then (0:ℝ) else 1) := by
        simp only [pairWeight, true_and, Equiv.trans_apply]
        by_cases hv : v = σ a (σ b v)
        · erw [if_pos hv, if_pos hv]; ring
        · erw [if_neg hv, if_neg hv]; ring
      simp only [if_pos arrows, if_true, step, sum_add_distrib, ← mul_sum, sum_failed]
      simp [Site]
    · simp [arrows]
  · by_cases arrows : (a,b) ∈ H ∧ (b,c) ∈ H
    · simp [arrows,pairWeight,back,Ne.symm back,Site]
    · simp [arrows,back]

private theorem identity_pair (a b c : Fin k) :
    (if link 1 H a b ∧ link 1 H b c then
      (if a = c then (1:ℝ)/2 else pathWeight x (y ∘ (1 : Equiv.Perm (Fin k))) a c) else 0) =
    (if (a,b) ∈ H ∧ (b,c) ∈ H then
      (if a = c then (1:ℝ)/2 else pathWeight x y a c) else 0) :=
  if_congr Iff.rfl rfl rfl

include cycles types first second

/-- Two rotations of a broken pair can recover at most two fifths
of the lost cycle. -/
theorem pair_defect :
    let diff := liftedTwo H σ x y - (n+1:ℝ) * rootTwo 1 H x y;
    -(n+1:ℝ) * R.D₂ σ ≤ diff ∧ diff ≤ -(3/5) * (n+1:ℝ) * R.D₂ σ := by
  let m (a b : Fin k) : ℝ := (n+1:ℝ) * (if (a,b) ∈ H ∧ (b,a) ∈ H then
    PermutationTest.dist ((σ b).trans (σ a)) (Equiv.refl _) else 0)
  let f (a b : Fin k) := (pathWeight x y a a - 1/2) * m a b
  have eq : liftedTwo H σ x y - (n+1:ℝ) * rootTwo 1 H x y = ∑ a, ∑ b, f a b := by
    unfold liftedTwo rootTwo
    simp only [identity_pair H x y, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [pair_change H σ x y, sum_ite_eq', mem_univ, if_true, f, m]
  have mass : (∑ a, ∑ b, m a b) = (n+1:ℝ) * (2 * R.D₂ σ) := by
    unfold m
    simp only [← mul_sum, root_d₂ R cycles H types σ]
  have pos (a b) : 0 ≤ m a b := by
    unfold m
    exact mul_nonneg (by positivity) (ite_nonneg (PermutationTest.dist_nonneg _ _) le_rfl)
  have low : (∑ a, ∑ b, -(1/2:ℝ) * m a b) ≤ ∑ a, ∑ b, f a b := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (pos a b)
    linarith only [(pathWeight_mem x y first second a a).1]
  have high : (∑ a, ∑ b, f a b) ≤ ∑ a, ∑ b, -(3/10:ℝ) * m a b := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (pos a b)
    linarith only [(pathWeight_mem x y first second a a).2]
  simp only [← mul_sum, mass] at low high
  dsimp only
  rw [eq]
  constructor <;> linarith only [low,high]

end Noncomputability.Sampling.Pivot

/-! ## Net change in three-step contributions -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest
variable {n k Δ : ℕ} (R : PermutationTest.Relations (Fin k))
    (cycles : R.ShortCycles) (H : Edges k)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ)
    (indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ)
    (σ : Fin k → Perm n) (x y : Fin k → ℝ)
    (first : ∀ i, x i ∈ Set.Icc (4/5 : ℝ) 1) (second : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
include cycles types first second

include outdeg indeg

/-- Besides the three rotations of broken triples, the only new
three-step paths extend a nonclosing two-step return. -/
theorem triple_defect :
    let diff := liftedThree H σ x y - (n+1:ℝ) * rootThree 1 H x y;
    -(n+1:ℝ) * R.D₃ σ ≤ diff ∧
      diff ≤ -(2/5) * (n+1:ℝ) * R.D₃ σ + 4 * Δ * (n+1:ℝ) * R.D₂ σ := by
  let v := fun a b c d => ∑ i, tripleWeight σ x y a b c d i
  let w := fun a b c d => v a b c d - (n+1:ℝ)*baseThree x y a b c d
  let p := fun a b c (_ : Fin k) => returnTwo σ a b c
  let s := fun (_ : Fin k) b c d => returnTwo σ b c d
  have diff : typeSum H w = liftedThree H σ x y - (n+1:ℝ) * rootThree 1 H x y := by
    unfold w
    rw [type_sub, type_scale, baseThree_sum]
    rfl
  have neq (a b : Fin k) (l : (a,b) ∈ H) : a ≠ b := by
    rintro rfl
    exact cycles.loopless a ((types a a).mp l)
  have lo := type_mono H (fun a b c d => -(1/3)*(n+1:ℝ)*returnThree σ a b c d) w
    (fun a b c d ab bc cd => (triple_change σ x y first second a b c d
      (neq _ _ ab) (neq _ _ bc) (neq _ _ cd)).1)
  have hi := type_mono H w (fun a b c d =>
    -(2/15)*(n+1:ℝ)*returnThree σ a b c d + (n+1:ℝ)*(p a b c d + s a b c d))
    (fun a b c d ab bc cd => (triple_change σ x y first second a b c d
      (neq _ _ ab) (neq _ _ bc) (neq _ _ cd)).2)
  rw [type_scale,three_sum H σ R cycles types,diff] at lo
  rw [diff,type_add,type_scale,three_sum H σ R cycles types,type_scale,type_add] at hi
  have ext : (n+1:ℝ) * (typeSum H p + typeSum H s) ≤
      (n+1:ℝ) * (Δ * (2 * R.D₂ σ) + Δ * (2 * R.D₂ σ)) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (prefix_sum H σ R cycles types outdeg) (suffix_sum H σ R cycles types indeg)) (by positivity)
  dsimp only
  constructor
  · linarith only [lo]
  · linarith only [hi,ext]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.DefectBudget -/
section
/-! # Absorbing the additional extensions into the two-step penalty -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Combining the two defect estimates leaves a quarter of the loss
on each length, including at the boundary 80 Δ z = 7. -/
theorem defect_budget (u v d e m r z : ℝ)
    (hu : -m*d ≤ u ∧ u ≤ -(3/5)*m*d)
    (hv : -m*e ≤ v ∧ v ≤ -(2/5)*m*e + 4*r*m*d)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (small : 80*r*z ≤ 7) :
    z^2*u + z^3*v ≤ -m/4 * (z^2*d + z^3*e) ∧
      (d = 0 → e = 0 → z^2*u + z^3*v = 0) := by
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg z)
    have h₂ := mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ z^3 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right small (show 0 ≤ z^2*m*d by positivity)
    have h₄ : 0 ≤ z^3*m*e := by positivity
    linarith only [h₁,h₂,h₃,h₄]
  · rintro rfl rfl
    simp only [mul_zero,add_zero] at hu hv
    rw [le_antisymm hu.2 hu.1,le_antisymm hv.2 hv.1,mul_zero,mul_zero,add_zero]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RootSingle -/
section
/-! # An isolated arrow with its two unused exterior ports -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {k : ℕ}

private theorem single_conn (π : Equiv.Perm (Fin k)) (e : Fin k × Fin k) :
    Connected π {e} := by
  intro A sub ne proper
  obtain ⟨f,hf⟩ := ne
  obtain rfl := mem_singleton.mp (sub hf)
  exact (proper (Subset.antisymm sub (singleton_subset_iff.mpr hf))).elim

private theorem single_cost (π : Equiv.Perm (Fin k)) (x y : Fin k → ℝ) (z : ℝ)
    (a b : Fin k) (ne : a ≠ b) :
    walkValue π x y z {(a,π b)} = z^1 * pathWeight x (y ∘ π) a b := by
  have vert : vertices π {(a,π b)} = {a,b} := by simp [vertices,ends]
  have left : ({a,b} : Masks k) \ {a} = {b} := by ext i; simp; grind
  have right : ({π a,π b} : Masks k) \ {π b} = {π a} := by
    have := π.injective.ne ne
    ext i
    simp
    grind
  simp only [walkValue,vert,card_singleton,image_singleton,image_insert,left,right,
    prod_singleton,pathWeight,Function.comp_apply]

variable (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ)
    (noLoop : ∀ i, ¬ link π G i i)
include noLoop

/-- For one arrow both exterior widths occur once. -/
theorem layer_one : layer π G x y z 1 = z^1 * rootOne π G x y := by
  let S := univ.filter fun w : Fin k × Fin k => link π G w.1 w.2
  have eq : rootOne π G x y = ∑ w ∈ S, pathWeight x (y ∘ π) w.1 w.2 := by
    unfold S
    rw [sum_filter,Fintype.sum_prod_type]
    rfl
  rw [eq,mul_sum,layer]
  symm
  refine sum_bij (fun w _ => {(w.1,π w.2)}) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    have he : (a,π b) ∈ G := (mem_filter.mp h).2
    have simple : Simple {(a,π b)} := by
      constructor <;> intro u hu w hw _ <;> exact (mem_singleton.mp hu).trans (mem_singleton.mp hw).symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),
      singleton_nonempty _,single_conn _ _,by simp,simple⟩,card_singleton _⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    simpa using h
  · intro C h
    obtain ⟨hs,len⟩ := mem_filter.mp h
    obtain ⟨⟨a,b⟩,rfl⟩ := card_eq_one.mp len
    have hit := singleton_subset_iff.mp (mem_powerset.mp (mem_filter.mp hs).1)
    exact ⟨(a,π.symm b),mem_filter.mpr ⟨mem_univ _,by simpa [link] using hit⟩,by simp⟩
  · rintro ⟨a,b⟩ h
    exact (single_cost π x y z a b (fun e => noLoop a (by
      subst b; exact (mem_filter.mp h).2))).symm

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RootPairGraph -/
section
/-! # Two successive edges and their possible orders -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace RootPair
abbrev Triple (k : ℕ) := Fin k × Fin k × Fin k

variable {k : ℕ} {π : Equiv.Perm (Fin k)} {G C : Edges k}

def viable (π : Equiv.Perm (Fin k)) (G : Edges k) (t : Triple k) : Prop :=
  link π G t.1 t.2.1 ∧ link π G t.2.1 t.2.2

def arrows (π : Equiv.Perm (Fin k)) (t : Triple k) : Edges k :=
  {(t.1,π t.2.1),(t.2.1,π t.2.2)}

theorem distinct (noLoop : ∀ i, ¬ link π G i i) {a b c : Fin k}
    (h : viable π G (a,b,c)) : a ≠ b ∧ b ≠ c := by
  constructor
  · rintro rfl
    exact noLoop _ h.1
  · rintro rfl
    exact noLoop _ h.2

private theorem connected (π : Equiv.Perm (Fin k)) (a b c : Fin k) :
    Connected π (arrows π (a,b,c)) := by
  have meet (e) (he : e ∈ arrows π (a,b,c)) : b ∈ ends π e := by
    simp only [arrows,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> simp [ends]
  intro A sub ne proper
  obtain ⟨e,he⟩ := ne
  obtain ⟨f,hf⟩ := sdiff_nonempty.mpr (show ¬ arrows π (a,b,c) ⊆ A from fun h =>
    proper (Subset.antisymm sub h))
  exact ⟨f,hf,b,meet _ (mem_sdiff.mp hf).1,mem_biUnion.mpr ⟨e,he,meet _ (sub he)⟩⟩

theorem into (noLoop : ∀ i, ¬ link π G i i) {t : Triple k} (h : viable π G t) :
    arrows π t ∈ (shortSets π G).filter (fun C => C.card = 2) := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ab,bc⟩ := distinct noLoop h
  have size : (arrows π (a,b,c)).card = 2 := by simp [arrows,ab]
  have sub : arrows π (a,b,c) ⊆ G := by
    intro e he
    simp only [arrows,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact h.1
    · exact h.2
  have sc : Simple (arrows π (a,b,c)) := by
    constructor <;> intro e he f hf eq <;>
      simp only [arrows, mem_insert, mem_singleton] at he hf <;>
      rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
      first | rfl | simp [ab,bc,ab.symm,bc.symm] at eq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,card_pos.mp (by omega),
    connected π a b c,by omega,sc⟩,size⟩

theorem represents (noLoop : ∀ i, ¬ link π G i i)
    (h : C ∈ (shortSets π G).filter (fun C => C.card = 2)) :
    ∃ t, viable π G t ∧ arrows π t = C := by
  obtain ⟨hs,len⟩ := mem_filter.mp h
  obtain ⟨sub,ne,conn,_,sc⟩ := mem_filter.mp hs
  have subG := mem_powerset.mp sub
  obtain ⟨L⟩ := trace_exists sc conn ne
  let i : Fin C.card := ⟨0,by omega⟩
  let j : Fin C.card := ⟨1,by omega⟩
  let c := π.symm (L.dst j)
  let t : Triple k := (L.src i,L.src j,c)
  have first : (L.src i,π (L.src j)) ∈ C := by
    rw [← show L.dst i = π (L.src j) from L.step i j rfl]
    exact (L.order i).property
  have second : (L.src j,π c) ∈ C := by
    rw [show π c = L.dst j from π.apply_symm_apply _]
    exact (L.order j).property
  have ok : viable π G t := ⟨subG first, subG second⟩
  refine ⟨t,ok,eq_of_subset_of_card_le ?_ (len.trans (mem_filter.mp (into noLoop ok)).2.symm).le⟩
  intro e he
  simp only [t,arrows,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> assumption

end RootPair

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RootPairFiber -/
section
/-! # Multiplicity and weight of a two-arrow interval -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace RootPair
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {G : Edges k}

/-- A directed two-step walk has a second possible order precisely when
its endpoint is its start. -/
private theorem orders (noLoop : ∀ i, ¬ link π G i i) {a b c : Fin k}
    (h : viable π G (a,b,c)) (q : Triple k) :
    viable π G q ∧ arrows π q = arrows π (a,b,c) ↔
      q = (a,b,c) ∨ (a = c ∧ q = (b,a,b)) := by
  obtain ⟨ab,bc⟩ := distinct noLoop h
  constructor
  · obtain ⟨i,j,l⟩ := q
    rintro ⟨_,eq⟩
    have fst : (i,π j) ∈ arrows π (a,b,c) := eq ▸ (show (i,π j) ∈ arrows π (i,j,l) by simp [arrows])
    have snd : (j,π l) ∈ arrows π (a,b,c) := eq ▸ (show (j,π l) ∈ arrows π (i,j,l) by simp [arrows])
    simp only [arrows,mem_insert,mem_singleton,Prod.mk.injEq,π.injective.eq_iff] at fst snd
    grind
  · rintro (rfl|⟨rfl,rfl⟩)
    · exact ⟨h,rfl⟩
    · exact ⟨⟨h.2,h.1⟩,by simp [arrows,pair_comm]⟩

private theorem cost (noLoop : ∀ i, ¬ link π G i i) (x y : Fin k → ℝ) (z : ℝ)
    {a b c : Fin k} (h : viable π G (a,b,c)) :
    walkValue π x y z (arrows π (a,b,c)) =
      z^2 * (if a = c then 1 else pathWeight x (y ∘ π) a c) := by
  obtain ⟨ab,bc⟩ := distinct noLoop h
  have vert : vertices π (arrows π (a,b,c)) = {a,b,c} := by
    ext i
    simp [vertices,arrows,ends]
  have size := (mem_filter.mp (into noLoop h)).2
  rw [walkValue,size,vert]
  simp only [arrows,image_insert,image_singleton]
  by_cases eq : a = c
  · subst c
    have left : ({a,b,a} : Masks k) \ {a,b} = ∅ := by ext; simp; grind
    have right : ({π a,π b,π a} : Masks k) \ {π b,π a} = ∅ := by ext; simp
    rw [left,right]
    simp
  · have left : ({a,b,c} : Masks k) \ {a,b} = {c} := by ext; simp; grind
    have right : ({π a,π b,π c} : Masks k) \ {π b,π c} = {π a} := by
      have := π.injective.ne eq
      have := π.injective.ne ab
      ext; simp; grind
    rw [left,right,if_neg eq,prod_singleton,prod_singleton]
    rfl

def share (x y : Fin k → ℝ) (t : Triple k) :=
  if t.1 = t.2.2 then (1:ℝ)/2 else pathWeight x y t.1 t.2.2

theorem fiber (noLoop : ∀ i, ¬ link π G i i) (x y : Fin k → ℝ) (z : ℝ)
    {C : Edges k} (hC : C ∈ (shortSets π G).filter (fun C => C.card = 2)) :
    (∑ t ∈ (univ.filter (viable π G)).filter (fun t => arrows π t = C),
      z^2 * share x (y ∘ π) t) = walkValue π x y z C := by
  obtain ⟨⟨a,b,c⟩,h,rfl⟩ := represents noLoop hC
  obtain ⟨ab,bc⟩ := distinct noLoop h
  have eq : (univ.filter (viable π G)).filter (fun t => arrows π t = arrows π (a,b,c)) =
      if a = c then {(a,b,c),(b,a,b)} else {(a,b,c)} := by
    ext q
    simp only [mem_filter,mem_univ,true_and,orders noLoop h q]
    split <;> simp_all only [mem_insert,mem_singleton,true_and,false_and,or_false]
  rw [eq,cost noLoop x y z h]
  by_cases close : a = c
  · subst c
    simp [share,ab]
    ring
  · simp [share,close]

end RootPair

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.RootPair -/
section
/-! # The contribution of all two-arrow walks -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open RootPair

variable {k : ℕ} (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ)
    (noLoop : ∀ i, ¬ link π G i i)
include noLoop

/-- On a cycle each of the two starts contributes half of the weight. -/
theorem layer_two : layer π G x y z 2 = z^2 * rootTwo π G x y := by
  let S := univ.filter (viable π G)
  have eq : rootTwo π G x y = ∑ t ∈ S, share x (y ∘ π) t := by
    unfold S
    rw [sum_filter]
    simp only [Triple,Fintype.sum_prod_type,rootTwo,share,viable]
  have maps (t) (ht : t ∈ S) :
      arrows π t ∈ (shortSets π G).filter (fun C => C.card = 2) :=
    into noLoop (mem_filter.mp ht).2
  rw [layer,eq,mul_sum,← sum_fiberwise_of_maps_to maps (fun t => z^2 * share x (y ∘ π) t)]
  exact sum_congr rfl fun _ h => (fiber noLoop x y z h).symm

end Noncomputability.Sampling.Pivot
end


