-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.pattern_pass_lock_advance_for_widths
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:48:14.738314+00:00
-- url     : https://prove2.me/submissions/c1311184-473b-43b2-b796-4fe2830fc801

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_bf.hex_ac.Thm_ExactPatternStream_ImplementationProof_packed_promotion_for_widths

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

theorem Reach.one {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : step Q ω a = b) : Reach Q ω a b := ⟨1,h⟩

end ExactPatternStream.MachineProof
end

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

end ExactPatternStream.MachineProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

private theorem lemma92HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private theorem lemma92HierarchySize_groupProduct_single (l : Level) : lemma92HierarchySize_groupProduct [l] = 1 := by
  simp [lemma92HierarchySize_groupProduct, topIndex]

private theorem lemma92HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    lemma92HierarchySize_groupProduct (l :: B) = (l.c + 2) * lemma92HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [lemma92HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem lemma92HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    lemma92HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [lemma92HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply lemma92HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := lemma92HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [lemma92HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem lemma92WeightBudget_ceil_power (g : ℕ) (hg : 2≤ g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1< g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1< g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => lemma92WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

end ExactPatternStream.WeightProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem one_word_cost : ∃ H : ℕ, ∀ n : ℕ, 3≤ n →
    (ell n : ℝ) ≤ H * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]
    apply Real.logb_lt_logb h2 <;> norm_num
  let r := Real.logb 2 (Real.logb 2 3)
  have hr : 0 < r := Real.logb_pos h2 h3
  obtain ⟨H,hH⟩ := exists_nat_ge (2/r)
  refine ⟨H,?_⟩
  intro n hn
  have hlarge : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hlarge' : r ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hHigh : 2 ≤ (H:ℝ)*r := (div_le_iff₀ hr).mp hH
  have hclog : ell n ≤ Nat.log 2 n + 1 :=
    max_le (by omega) (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n))
  have hcast : (ell n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by exact_mod_cast hclog
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  have hl0 : 0 ≤ Real.logb 2 n := by linarith
  calc
    (ell n:ℝ) ≤ 2*Real.logb 2 n := by linarith
    _ ≤ ((H:ℝ)*r)*Real.logb 2 n := mul_le_mul_of_nonneg_right hHigh hl0
    _ = ((H:ℝ)*Real.logb 2 n)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge' (mul_nonneg (by positivity) hl0)

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

private theorem lemma92PackedBudget_log_level {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
  let g := (lvl B i).c+2
  let d := Nat.clog 2 g
  let b := hashB σ m
  let w := levelBits σ m i
  let L := bigL σ m
  have hg : 2 ≤ g := by dsimp [g]; omega
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hpow : g ≤ 2^d := Nat.le_pow_clog (by decide) _
  obtain ⟨hb,hw0,hwi⟩ := packed_widths hσ hm
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
  let z := if i=0 then L else 0
  have hw : (w:ℝ) ≤ 2*(b:ℝ)*(2:ℝ)^z := by
    by_cases hi : i=0
    · subst i
      have hL : L ≤ 2^L := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have hl : (levelBits σ m 0:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hw0.trans hL
      simpa [z,w] using hl.trans (le_mul_of_one_le_left (by positivity) (by linarith : 1≤2*(b:ℝ)))
    · simpa [w,z,hi] using (show (levelBits σ m i:ℝ)≤2*(b:ℝ) by exact_mod_cast hwi i (by omega))
  have hdiv : (g:ℝ)*w/b ≤ 2*g*(2:ℝ)^z := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)< b)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ)≤ g by positivity)]
  have hgr : (g:ℝ)≤(2:ℝ)^d := by exact_mod_cast hpow
  have hz : (1:ℝ)≤(2:ℝ)^z := one_le_pow₀ (by norm_num)
  have hgr2 : (2:ℝ)≤ g := by exact_mod_cast hg
  have harg : 2+(g:ℝ)*w/b ≤ (2:ℝ)^(2+d+z) := by
    rw [pow_add,pow_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hgr (by positivity : (0:ℝ)≤(2:ℝ)^z),
      le_mul_of_one_le_right (show 0≤(g:ℝ) by positivity) hz]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<2+(g:ℝ)*w/b) harg
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  change Real.logb 2 (2 + ((g*w:ℕ):ℝ)/b) ≤ 3*(d:ℝ)+_
  rw [Nat.cast_mul]
  have hz' : (z:ℝ) = if i=0 then (bigL σ m:ℝ) else 0 := by split_ifs with h <;> simp [z,L,h]
  rw [← hz']
  push_cast at hlog
  have : (1:ℝ)≤ d := by exact_mod_cast hd
  linarith

theorem hash_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,
      Real.logb 2 (2 + (hashInputWidth σ P.length (seededBuild P T ω) i : ℝ) /
        hashB σ P.length)) ≤ 4*(bigL σ P.length : ℝ) := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : (∑ i ∈ Finset.range j, (Nat.clog 2 ((lvl B i).c+2):ℝ)) ≤ (L:ℝ) := by
    exact_mod_cast (WeightProof.cost_bound P T ω hm hj)
  have hz : (∑ i ∈ Finset.range j, if i=0 then (L:ℝ) else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> first | exact le_rfl | positivity
  calc
    _ ≤ ∑ i ∈ Finset.range j, (3*(Nat.clog 2 ((lvl B i).c+2):ℝ)+(if i=0 then (L:ℝ) else 0)) :=
      Finset.sum_le_sum fun i _ => lemma92PackedBudget_log_level hσ hm B i
    _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; change _ ≤ 4*(L:ℝ); linarith

theorem packed_level_log {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) :=
  lemma92PackedBudget_log_level hσ hm B i

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterEstimates -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterEstimates_rounds (k t : ℕ) (zs : List (ℕ×ℕ)) (hlen : zs.length=2^t)
    (hv : ∀ z∈zs, IsCounter k z) :
    ∃ z, (mergePairs k)^[t] zs = [z] ∧ IsCounter k z ∧ val z≤(zs.map val).sum ∧
      ((zs.map val).sum:ℝ) ≤ Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ) := by
  induction t generalizing zs with
  | zero =>
    have hh : zs.length=1 := by simpa using hlen
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨z, rfl, hv _ (by simp),by simp,by simp⟩
  | succ t ih =>
    have hs := merge_spec k zs hv
    have hl : (mergePairs k zs).length=2^t := by rw [merge_len,hlen,pow_succ]; omega
    obtain ⟨z,hz,hv',hlo,hup⟩ := ih _ hl hs.1
    refine ⟨z,?_,hv',hlo.trans hs.2.1,?_⟩
    · simpa only [Function.iterate_succ_apply] using hz
    calc
      _ ≤ _ := hs.2.2
      _ ≤ Real.exp ((2:ℝ)⁻¹^k)*(Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf

theorem sum_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    IsCounter k (sumK k zs) ∧ val (sumK k zs)≤(zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k) * (val (sumK k zs):ℝ) := by
  let t := Nat.clog 2 zs.length
  let padded := zs ++ List.replicate (2^t-zs.length) (0,0)
  have hl : padded.length=2^t := by
    have := Nat.le_pow_clog (by decide : 1<2) zs.length
    simp [padded]; dsimp [t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  obtain ⟨z,he,h1,h2,h3⟩ := lemma92CounterEstimates_rounds k t padded hl hv'
  have hout : sumK k zs=z := by unfold sumK; change ((mergePairs k)^[t] padded).headD _ = _; simp [he]
  have hs : (padded.map val).sum=(zs.map val).sum := by simp [padded,val]
  rw [hout]
  exact ⟨h1,hs ▸ h2,hs ▸ h3⟩

theorem sum_propagation (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z)
    (xs : List ℝ) (θ : ℝ)
    (hh : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) zs xs) :
    (val (sumK k zs):ℝ)≤ xs.sum ∧
    xs.sum ≤ Real.exp (θ+(Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k)*(val (sumK k zs):ℝ) := by
  obtain ⟨_,hlo,hup⟩ := sum_spec k zs hv
  have aux {ys : List (ℕ×ℕ)} {ws : List ℝ}
      (h : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) ys ws) :
      ((ys.map val).sum:ℝ)≤ ws.sum ∧ ws.sum≤ Real.exp θ*((ys.map val).sum:ℝ) := by
    induction h with
    | nil => simp
    | cons hab _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add hab.1 ih.1,add_le_add hab.2 ih.2⟩
  obtain ⟨hl,hh'⟩ := aux hh
  refine ⟨le_trans (by exact_mod_cast hlo) hl,?_⟩
  rw [Real.exp_add, mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)

end ExactPatternStream.CounterProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem trigger_state_count (c : ℕ) : Fintype.card (TriggerState c)=2*(c+2) := by
  simp [TriggerState,Nat.mul_comm]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetRate -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_parameter_bounds (k : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3≤ n → 1 ≤ m → m≤ n → 1≤ σ → σ≤ n^k →
      (bigL σ m:ℝ) ≤ C*Real.logb 2 n ∧
      (hashB σ m:ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) ∧
      (CounterProof.slotBits (kCnt σ m) n : ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) := by
  let A : ℕ := 64*(k+1)+33
  let r : ℝ := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge ((16*Real.logb 2 A+20)/r)
  let C := A+D+17
  refine ⟨C,?_⟩
  intro n m σ hn hm hmn hσ hσn
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  let L := bigL σ m
  have hlarge : Real.logb 2 3 ≤ x :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hx : 0< x := by linarith
  have hy0 : 0< y := by linarith
  have hA : 0<(A:ℝ) := by dsimp [A]; positivity
  have hLpos : 0< L := by
    have : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    dsimp [L,bigL]; omega
  have hLr : (0:ℝ)< L := by exact_mod_cast hLpos
  obtain ⟨hprime,hlog⟩ := residualPrime_bounds k n m σ hmn hn hσn
  have hl : Real.logb 2 ((2:ℝ)^(4*L)) ≤ Real.logb 2 (residualPrime n m σ:ℕ) :=
    Real.logb_le_logb_of_le h2 (by positivity) (by exact_mod_cast hprime.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hl
  change _ ≤ (A:ℝ)*x at hlog
  push_cast at hl
  have hLB : (L:ℝ)≤(A:ℝ)*x := by linarith
  have hcl : Nat.clog 2 L ≤ Nat.log 2 L+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) L).le
  have hcl' : (Nat.clog 2 L:ℝ)≤(Nat.log 2 L:ℝ)+1 := by exact_mod_cast hcl
  have hlogL : (Nat.log 2 L:ℝ)≤ Real.logb 2 L := by simpa using Real.natLog_le_logb L 2
  have hlogL' := Real.logb_le_logb_of_le h2 hLr hLB
  rw [Real.logb_mul hA.ne' hx.ne'] at hlogL'
  change _ ≤ Real.logb 2 A+y at hlogL'
  have hconst : 16*Real.logb 2 A+20 ≤ (D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hb : (hashB σ m:ℝ) ≤ ((D:ℝ)+16)*y-4 := by
    change ((16*Nat.clog 2 L:ℕ):ℝ) ≤ _
    push_cast; nlinarith
  have hwidth := (packed_widths hσ hm).2.2 1 (by decide)
  have hkc : kCnt σ m ≤ hashB σ m := by
    simp only [levelBits,if_neg (by decide : (1:ℕ)≠0),bCnt] at hwidth
    omega
  have hkc' : (kCnt σ m:ℝ)≤ hashB σ m := by exact_mod_cast hkc
  have hnlog : 1≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2≤ n by omega))
  have hs : Nat.clog 2 (Nat.log 2 n+1)≤ Nat.log 2 (Nat.log 2 n)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 n))
  have hsc : (Nat.clog 2 (Nat.log 2 n+1):ℝ)≤(Nat.log 2 (Nat.log 2 n):ℝ)+1 := by exact_mod_cast hs
  have hinner : (Nat.log 2 n:ℝ)≤ x := by simpa [x] using Real.natLog_le_logb n 2
  have houter : (Nat.log 2 (Nat.log 2 n):ℝ)≤ y :=
    (show _≤ Real.logb 2 (Nat.log 2 n:ℝ) by simpa using Real.natLog_le_logb (Nat.log 2 n) 2).trans
      (Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0 < Nat.log 2 n by omega)) hinner)
  have hC1 : (A:ℝ)≤ C := by dsimp [C]; push_cast; linarith [show 0≤(D:ℝ) by positivity]
  have hC2 : (D:ℝ)+17 ≤ C := by dsimp [C]; push_cast; linarith
  refine ⟨hLB.trans (mul_le_mul_of_nonneg_right hC1 hx.le),?_,?_⟩
  · change _ ≤ (C:ℝ)*y
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]
  · change ((kCnt σ m+2+Nat.clog 2 (Nat.log 2 n+1):ℕ):ℝ) ≤ (C:ℝ)*y
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetState -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem aux_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (n : ℕ) (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j, levelAuxBits σ P.length n (seededBuild P T ω) i) ≤
      (4*hashB σ P.length + 8 + 2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let b := hashB σ P.length
  let S := CounterProof.slotBits (kCnt σ P.length) n
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨_,hz,hp⟩ := packed_widths hσ hm
  have hlocal (i : ℕ) : levelAuxBits σ P.length n B i ≤
      (4*b+6+2*S)*d i+(if i=0 then 2*L else 0) := by
    let c := (lvl B i).c
    have hd : 1≤ d i := Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
    have htr : Nat.clog 2 (Fintype.card (TriggerState c)) ≤ d i+1 := by
      rw [trigger_state_count]
      apply Nat.clog_le_of_le_pow
      have h : c+2 ≤ 2^d i := Nat.le_pow_clog (by decide) _
      rw [pow_succ]; omega
    have hw : levelBits σ P.length i ≤ 2*b*d i + (if i=0 then L else 0) := by
      by_cases hi : i=0
      · subst i; simpa using hz.trans (Nat.le_add_left L (2*b*d 0))
      · simp only [if_neg hi,add_zero]
        exact (hp i (by omega)).trans (Nat.le_mul_of_pos_right _ hd)
    change 2*levelBits σ P.length i + Nat.clog 2 (Fintype.card (TriggerState c)) + d i +
      3 + (d i+1)*S ≤ _
    split_ifs at * <;> nlinarith [Nat.le_mul_of_pos_left S hd]
  have hcost : (∑ i ∈ Finset.range j, d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have hone : (∑ i ∈ Finset.range j, if i=0 then 2*L else 0) ≤ 2*L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range j, ((4*b+6+2*S)*d i+(if i=0 then 2*L else 0)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      change _ ≤ (4*b+8+2*S)*L
      nlinarith [Nat.mul_le_mul_left (4*b+6+2*S) hcost]

end ExactPatternStream.ImplementationProof
end

/- Stage.HashCodes -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem natBits_injective {q x y : ℕ} (hx : x<2^q) (hy : y<2^q)
    (he : natBits q x=natBits q y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j< q
  · exact List.map_inj_left.mp he j (by simpa using hj)
  · have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show q ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

end ExactPatternStream.HashProof
end

/- Stage.CountHeader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem countHeader_len (c : ℕ) : (countHeader c).length=2*Nat.clog 2 (c+2)+1 := by
  simp [countHeader,natBits]; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CountRecordBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

private theorem lemma92CountRecordBudget_count_hash_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,countHashBits σ P.length i (lvl (seededBuild P T ω) i).c) ≤
      680*hashB σ P.length*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have head : (∑ i ∈ Finset.range j, if i=0 then L else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  change (∑ i ∈ Finset.range j,(170*hashB σ P.length*(3*d i+(if i=0 then L else 0)))) ≤ _
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  change _ ≤ 680*hashB σ P.length*L
  nlinarith [Nat.mul_le_mul_left (170*hashB σ P.length) (show 3*(∑ i ∈ Finset.range j,d i)+
    (∑ i ∈ Finset.range j,if i=0 then L else 0)≤4*L by omega)]

theorem count_records_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (n : ℕ)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) ≤
      (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  let q := fun i => countHashBits σ P.length i (lvl B i).c
  let aux := levelAuxBits σ P.length n B
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have depth : j≤ L := by
    calc
      j = ∑ _i ∈ Finset.range j,1 := by simp
      _ ≤ ∑ i ∈ Finset.range j,d i := Finset.sum_le_sum fun i _ =>
        Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
      _ ≤ L := cost
  have hs := lemma92CountRecordBudget_count_hash_sum P T ω hm hj
  change (∑ i ∈ Finset.range j,q i) ≤ 680*hashB σ P.length*L at hs
  have ha := aux_budget_sum P T ω n hm hj
  change (∑ i ∈ Finset.range j,aux i) ≤ (4*hashB σ P.length+8+2*CounterProof.slotBits (kCnt σ P.length) n)*L at ha
  have per (i:ℕ) (_ : i∈Finset.range j) :
      (countHeader (lvl B i).c).length + countPayloadBits σ P.length n i (lvl B i).c =
        2*q i+aux i+3*d i+3 := by
    simp [countHeader_len,countPayloadBits,aux,levelAuxBits,trigger_state_count,d,q,Nat.mul_comm]
    <;> omega
  rw [Finset.sum_congr rfl per]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  change _ ≤ (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*L
  nlinarith

theorem count_records_rate (k : ℕ) : ∃ E : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length), 3≤ n → 1≤ P.length → P.length≤ n → σ≤ n^k →
    ∀ j ≤ topIndex (seededBuild P T ω),
      ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
        countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
        E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨C,hC⟩ := packed_parameter_bounds k
  let r := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge (14/r)
  refine ⟨(1366*C+D)*C,?_⟩
  intro σ n P T ω hn hm hmn hσn j hj
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have hx3 : Real.logb 2 3 ≤ x := Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hx3
  have h0 : 0≤ y := by linarith
  have hconst : 14≤(D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨hL,hb,hS⟩ := hC n P.length σ hn hm hmn hσ hσn
  change _ ≤ (C:ℝ)*x at hL
  change _ ≤ (C:ℝ)*y at hb hS
  have hs := count_records_sum P T ω n hm hj
  have hcast : ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
      (1364*(hashB σ P.length:ℝ)+14+2*(CounterProof.slotBits (kCnt σ P.length) n:ℝ))*(bigL σ P.length:ℝ) := by exact_mod_cast hs
  apply hcast.trans
  calc
    _ ≤ (((1366:ℝ)*C+D)*y)*(C*x) := mul_le_mul (by nlinarith) hL (by positivity) (by positivity)
    _ = _ := by change _ = (((1366*C+D)*C:ℕ):ℝ)*x*y; push_cast; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_block {P Q : Program} {base w : ℕ} (ω : ℕ → BitVec w)
    (body : ∀ i< Q.length, P[base+i]?=Q[i]?) (fall : ∀ I∈Q,FallThrough I)
    (c : Config w) (pc : c.pc=0) (t : ℕ) (ht : t≤ Q.length) :
    run P ω (atBase base c) t = atBase base (run Q ω c t) ∧
      (run Q ω c t).pc=t := by
  induction t with
  | zero => exact ⟨rfl,pc⟩
  | succ t ih =>
    obtain ⟨rec,ctr⟩ := ih (by omega)
    rw [run_succ,run_succ,rec]
    generalize hc : run Q ω c t=d at ctr ⊢
    have hi : t< Q.length := by omega
    have hinst : Q[t]?=some Q[t] := List.getElem?_eq_getElem hi
    have hP := (body t hi).trans hinst
    have hQ := fall Q[t] (List.getElem_mem hi)
    cases he : Q[t] with
    | halt | jmp _ | bltz _ _ | read _ => simp [he,FallThrough] at hQ
    | _ => simp [step,atBase,ctr,hP,hinst,he,Config.assign,Nat.add_assoc]

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_append (pre Q post : Program) (s : ℕ) (hs : s≤ Q.length) :
    AtBoundary (pre ++ (Q.take s).map (offsetInstr pre.length) ++ post) Q pre.length s := by
  intro i hi
  rw [inline_append pre _ post i (by simpa [List.length_take,Nat.min_eq_left hs] using hi)]
  simp [hi]

theorem atBoundary_step {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (ω : ℕ → BitVec w) (c : Config w) (below : c.pc< s) :
    step P ω (atBase b c)=atBase b (step Q ω c) := by
  have inst:=contains c.pc below
  cases eqn : Q[c.pc]? with
  | none => simp [step,atBase,inst,eqn]
  | some I =>
    simp only [eqn,Option.map_some] at inst
    cases I <;> simp only [step,atBase,inst,eqn,offsetInstr,Config.assign]
    all_goals first | rfl | simp [Nat.add_assoc]
    all_goals split <;> rfl

private theorem lemma92InlineBoundary_frozen {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (h : step Q ω c=c) (t : ℕ) : run Q ω c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,ih,h]

theorem inline_to_boundary {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length ≤ s+1) (atExit : Q[s]?=none ∨ Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=s) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  classical
  have ex : ∃ t,(run Q ω c t).pc=s := ⟨t,atT ▸ exitPC⟩
  let k:=Nat.find ex
  have hit : (run Q ω c k).pc=s := Nat.find_spec ex
  have kt : k≤ t := Nat.find_min' ex (atT ▸ exitPC)
  have track {j l : ℕ} (hj : j≤ l) (h : step Q ω (run Q ω c j)=run Q ω c j) :
      run Q ω c l=run Q ω c j := by
    rw [show l=j+(l-j) by omega,run_add,lemma92InlineBoundary_frozen ω _ h]
  have same : run Q ω c k=d :=
    (track kt (by rcases atExit with h|h <;> simp [step,hit,h])).symm.trans atT
  have below (j : ℕ) (hj : j< k) : (run Q ω c j).pc< s := by
    have ne : (run Q ω c j).pc≠s := Nat.find_min ex hj
    by_contra! ge
    have bound : Q.length≤(run Q ω c j).pc := by omega
    have stuck := track hj.le (by simp [step,List.getElem?_eq_none bound])
    exact ne (stuck ▸ hit)
  have states (j : ℕ) (hj : j≤ k) : run P ω (atBase b c) j=atBase b (run Q ω c j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ,run_succ,ih (by omega),atBoundary_step contains ω _ (below j (by omega))]
  exact ⟨k,kt,(states k le_rfl).trans (congrArg (atBase b) same),states⟩

theorem inline_to_halt {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length=s+1) (atExit : Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (reach : Reach Q ω c d) (exitPC : d.pc=s) :
    ∃ k, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  obtain ⟨t,atT⟩:=reach
  obtain ⟨k,_,done,trace⟩:=inline_to_boundary contains length.le (.inr atExit) ω c d t atT exitPC
  exact ⟨k,done,trace⟩

end ExactPatternStream.MachineProof
end

/- Stage.PackedRecordNavigation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

theorem header_image_of_append {w : ℕ} (q : Config w) (base start : ℕ)
    (pre post : List Bool) (count : ℕ)
    (image : HeaderImage q base start (pre++(countHeader count++post))) :
    HeaderImage q base (start+pre.length) (countHeader count) := by
  intro i hi
  have length : pre.length+i<(pre++(countHeader count++post)).length := by
    simp only [List.length_append]
    omega
  rw [Nat.add_assoc,image _ length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordScan -/
section
namespace ExactPatternStream.ImplementationProof

theorem record_heap_length (records : List (ℕ × List Bool)) :
    (recordHeap records).length=(records.map (fun r => (countHeader r.1).length+r.2.length)).sum := by
  induction records with
  | nil => rfl
  | cons hd records ih =>
    rcases hd with ⟨c,xs⟩
    simp [recordHeap,ih,Nat.add_assoc]

end ExactPatternStream.ImplementationProof
end

/- Stage.HashDimensions -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem hash_width (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    (hashEval L b s x).length=b := by
  classical
  unfold hashEval
  split_ifs with hab small
  · simp [hx]; omega
  · simp
  · have hd:=at_least_three_blocks (Nat.lt_of_not_ge hab) (show 4≤ b by omega)
    have hw : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
      rw [rounds_len,List.length_ofFn]
      simpa [hashRounds,hab,small,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
    obtain ⟨a,c,he⟩:=List.length_eq_two.mp hw
    rw [he]; simp [hashPsi,natBits,hashQ]; omega

end ExactPatternStream.HashProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.CountPayloadRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem count_payload_arithmetic (σ m n i c : ℕ) :
    let d := Nat.clog 2 (c+2)
    countPayloadBits σ m n i c =
      (340*hashB σ m)*(3*d+(if i=0 then bigL σ m else 0)) +
        2*levelBits σ m i + 3*d + (d+1)*CounterProof.slotBits (kCnt σ m) n + 6 := by
  have log : Nat.clog 2 (2*(c+2)) = Nat.clog 2 (c+2)+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*(c+2))]
    rw [show (2*(c+2)+2-1)/2=c+2 by omega]
  dsimp only [countPayloadBits,countHashBits]
  rw [log]
  ring

theorem packed_rate_word_fit (n bits E : ℕ) (hn : 3 ≤ n)
    (rate : (bits:ℝ) ≤ E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)) :
    bits < 2^((ell E+2)*ell n) := by
  let L := ell n
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have two : (1:ℝ) < 2 := by norm_num
  have large : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have nx : 0 < x := Real.logb_pos two large
  have powLog : Real.logb 2 ((2:ℝ)^L) = (L:ℝ) := by
    rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one]
  have nPow : (n:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (MainProof.lt_pow_ell n).le
  have lPow : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hx : x ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two (lt_trans (by norm_num) large) nPow).trans_eq powLog
  have hy : y ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two nx (hx.trans lPow)).trans_eq powLog
  have size : bits ≤ E*(L*L) := by
    have hp : x*y ≤ (L:ℝ)*L := (mul_le_mul_of_nonneg_left hy nx.le).trans
      (mul_le_mul_of_nonneg_right hx (by positivity))
    have bound : (bits:ℝ) ≤ (E:ℝ)*((L:ℝ)*L) :=
      rate.trans ((mul_assoc (E:ℝ) x y).le.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    exact_mod_cast bound
  have exp : ell E+L+L ≤ (ell E+2)*L := by
    have h := Nat.mul_le_mul_left (ell E) (MainProof.ell_pos n)
    change ell E*1 ≤ ell E*L at h
    rw [mul_one] at h
    rw [Nat.add_mul,two_mul]
    omega
  calc
    bits ≤ E*(L*L) := size
    _ ≤ E*(2^L*2^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ < 2^(ell E)*(2^L*2^L) := Nat.mul_lt_mul_of_pos_right (MainProof.lt_pow_ell E) (by positivity)
    _ = 2^(ell E+L+L) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ 2^((ell E+2)*L) := Nat.pow_le_pow_right (by decide) exp

theorem count_records_offsets_fit (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length),
      3 ≤ n → 1 ≤ P.length → P.length ≤ n → σ ≤ n^k →
      ∀ j ≤ topIndex (seededBuild P T ω),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T ω) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) <
          2^(cw*ell n) := by
  obtain ⟨E,rate⟩ := count_records_rate k
  refine ⟨ell E+2,?_⟩
  intro σ n P T ω hn hm hmn alphabet j hj
  exact packed_rate_word_fit n _ E hn (rate P T ω hn hm hmn alphabet j hj)

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordHeapSeek -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem record_heap_append (xs ys : List (ℕ×List Bool)) :
    recordHeap (xs++ys)=recordHeap xs++recordHeap ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,bits⟩ := x
    simp only [List.cons_append,recordHeap,ih,List.append_assoc]

private theorem lemma92PackedRecordHeapSeek_range_sum (f : ℕ→ℕ) (i : ℕ) :
    ((List.range i).map f).sum=startBit f i := by
  induction i with
  | zero => simp [startBit]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,startBit_succ]
    simp

theorem count_record_heap_length (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i)) :
    (countRecordHeap height counts payload).length=startBit (countRecordBits σ m n counts) height := by
  unfold countRecordHeap
  rw [record_heap_length,List.map_map]
  have widths : (List.range height).map
      ((fun row : ℕ×List Bool=>(countHeader row.1).length+row.2.length)
        ∘ (fun i=>(counts i,payload i))) =
      (List.range height).map (countRecordBits σ m n counts) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg ((countHeader (counts i)).length+·) (sizes i (List.mem_range.mp hi))
  rw [widths,lemma92PackedRecordHeapSeek_range_sum]

theorem count_record_heap_decompose (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (target : ℕ) (valid : target< height) :
    let rows := (List.range height).map (fun i => (counts i,payload i))
    let pre := recordHeap (rows.take target)
    let post := recordHeap (rows.drop (target+1))
    pre.length=startBit (countRecordBits σ m n counts) target ∧
      countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post)) := by
  let frame := fun i => (counts i,payload i)
  let rows := (List.range height).map frame
  have inside : target< rows.length := by simpa [rows] using valid
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  have atIdx : rows[target]=frame target := by simp [rows]
  have prefixRows : rows.take target=(List.range target).map frame := by
    simp [rows,← List.map_take,Nat.min_eq_left valid.le]
  refine ⟨?_,?_⟩
  · change (recordHeap (rows.take target)).length=_
    rw [prefixRows]
    exact count_record_heap_length σ m n target counts payload
      (fun i hi=> sizes i (hi.trans valid))
  · change countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post))
    calc
      countRecordHeap height counts payload=recordHeap (rows.take target++rows.drop target) :=
        congrArg recordHeap (List.take_append_drop target rows).symm
      _=_ := by
        rw [record_heap_append,List.drop_eq_getElem_cons inside,atIdx]
        rfl

theorem count_record_heap_slices {w : ℕ} (c : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage c base 0 (countRecordHeap height counts payload)) :
    ∀ j< height,
      HeaderImage c base (startBit (countRecordBits σ m n counts) j) (countHeader (counts j)) ∧
      HeaderImage c base (startBit (countRecordBits σ m n counts) j+(countHeader (counts j)).length)
        (payload j) := by
  intro j hj
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take j)
  let post := payload j ++ recordHeap (rows.drop (j+1))
  obtain ⟨length,split⟩ := count_record_heap_decompose σ m n height counts payload sizes j hj
  change pre.length=startBit (countRecordBits σ m n counts) j at length
  change countRecordHeap height counts payload=pre++(countHeader (counts j)++post) at split
  have packed := split ▸ image
  have decoded := header_image_of_append c base 0 pre post (counts j) packed
  refine ⟨by simpa only [length,Nat.zero_add] using decoded,?_⟩
  intro i hi
  have shift : pre.length+((countHeader (counts j)).length+i) <
      (pre++(countHeader (counts j)++post)).length := by
    simp only [List.length_append,post]
    omega
  have first : pre.length≤ pre.length+((countHeader (counts j)).length+i) :=
    Nat.le_add_right _ _
  have second : (countHeader (counts j)).length≤(countHeader (counts j)).length+i :=
    Nat.le_add_right _ _
  rw [←length,Nat.add_assoc,show pre.length+((countHeader (counts j)).length+i)=
    0+(pre.length+((countHeader (counts j)).length+i)) by rw [Nat.zero_add],
    packed _ shift,List.getElem?_append_right first,Nat.add_sub_cancel_left,
    List.getElem?_append_right second,Nat.add_sub_cancel_left,List.getElem?_append_left hi]

end ExactPatternStream.PackedRAM
end

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

theorem counter_fields {σ m : ℕ} {z : ℕ×ℕ} (h : IsCounter (kCnt σ m) z)
    (hv : val z≤2^bigL σ m) : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by
  refine ⟨h.1,?_⟩
  have hb : bigL σ m+1≤2^expBits σ m := Nat.le_pow_clog (by decide) _
  by_cases hz : z.1=0
  · have he:=h.2 (by rw [hz]; positivity); omega
  · have le : 2^z.2≤ val z := by unfold val; exact Nat.le_mul_of_pos_left _ (by omega)
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans hv)
    omega

private theorem lemma92LabelCode_cnt_inj {σ m : ℕ} {u v : ℕ×ℕ}
    (hu : u.1<2^(kCnt σ m+1)) (hv : v.1<2^(kCnt σ m+1))
    (hu' : u.2<2^expBits σ m) (hv' : v.2<2^expBits σ m) (h : codeCnt σ m u=codeCnt σ m v) : u=v := by
  let k:=kCnt σ m+1
  have len (a : ℕ) : (natBits k a).length=k := by simp [natBits]
  have left:=congrArg (List.take k) h
  change (natBits k u.1++_).take k=(natBits k v.1++_).take k at left
  rw [List.take_left' (len _),List.take_left' (len _)] at left
  have fst:=HashProof.natBits_injective hu hv left
  apply Prod.ext fst
  unfold codeCnt at h; rw [fst] at h
  exact HashProof.natBits_injective hu' hv' (List.append_cancel_left h)

theorem code_injective {σ m i : ℕ} {a b : Label} (ha : Coded σ m i a) (hb : Coded σ m i b)
    (h : codeLabel σ m i a=codeLabel σ m i b) : a=b := by
  have cap : σ+2≤2^levelBits σ m 0 := Nat.le_pow_clog (by decide) _
  cases i with
  | zero =>
    cases ha <;> cases hb <;> simp only [codeLabel,if_pos rfl] at h <;>
      first | rfl | (have e:=HashProof.natBits_injective (by omega) (by omega) h; first | omega | exact congrArg Label.raw e)
  | succ i =>
    cases ha with
    | marker => cases hb <;> simp_all [codeLabel]
    | @node _ y z α hy hm he =>
      cases hb with
      | marker => simp [codeLabel] at h
      | @node _ y' z' α' hy' hm' he' =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,List.cons.injEq,true_and] at h
        have ha : α=α' := by
          have hh:=congrArg List.getLast? h; simpa using hh
        subst α'
        have hmid:=List.append_cancel_right h
        have hyz:=congrArg (List.take (hashB σ m)) hmid
        rw [List.take_left' hy,List.take_left' hy'] at hyz
        subst y'
        have hz:=lemma92LabelCode_cnt_inj hm hm' he he' (List.append_cancel_left hmid)
        subst z'; rfl

end ExactPatternStream.SoundProof
end

/- Stage.FieldArithmetic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_square_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let p : ℕ := residualPrime n m σ
    p*p ≤ 2^((2*(64*(k+1)+33))*ell n) := by
  let C := 64*(k+1)+33
  let p : ℕ := residualPrime n m σ
  have h2 : (1:ℝ)<2 := by norm_num
  have hp : (0:ℝ)< p := by exact_mod_cast (residualPrime n m σ).property.pos
  have hnpos : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have hlog := (residualPrime_bounds k n m σ hmn hn hσ).2
  have hell := MainProof.lt_pow_ell n
  have hlogn := Real.logb_le_logb_of_le h2 hnpos
    (show (n:ℝ)≤(2:ℝ)^(ell n) by exact_mod_cast hell.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogn
  have hcap : p≤2^(C*ell n) := by
    have hh : Real.logb 2 p ≤ Real.logb 2 ((2:ℝ)^(C*ell n)) := by
      rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one,Nat.cast_mul]
      exact hlog.trans (mul_le_mul_of_nonneg_left hlogn (by positivity))
    exact_mod_cast (Real.logb_le_logb h2 hp (by positivity)).mp hh
  calc
    p*p ≤ 2^(C*ell n)*2^(C*ell n) := Nat.mul_le_mul hcap hcap
    _ = _ := by rw [←pow_add]; congr 1; dsimp [C]; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem packed_label_bit {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (packedLabelWord w σ m i x).getLsbD (levelBits σ m i-1-j) =
      (codeLabel σ m i x).getD j false := by
  have pos : levelBits σ m i-1-j < levelBits σ m i := by omega
  have twice : levelBits σ m i-1-(levelBits σ m i-1-j) = j := by omega
  simp only [packedLabelWord,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
    code_width legal,decide_eq_true (pos.trans_le fit),decide_eq_true pos,twice,Bool.true_and]

theorem packed_label_eq_iff {w σ m i : ℕ} {x y : Label}
    (left : Coded σ m i x) (right : Coded σ m i y) (fit : levelBits σ m i ≤ w) :
    packedLabelWord w σ m i x = packedLabelWord w σ m i y ↔ x = y := by
  constructor
  · intro equality
    apply code_injective left right
    apply List.ext_getElem ((code_width left).trans (code_width right).symm)
    intro j hx hy
    have hj : j < levelBits σ m i := hx.trans_eq (code_width left)
    have bit := congrArg (fun word : BitVec w => word.getLsbD (levelBits σ m i-1-j)) equality
    rw [packed_label_bit left fit j hj,packed_label_bit right fit j hj] at bit
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using bit
  · rintro rfl
    rfl

end ExactPatternStream.MachineProof
end

/- Stage.SeedHeapBudget -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open HashProof

private theorem lemma92SeedHeapBudget_rounds_le_log (b L : ℕ) :
    (hashRounds L b:ℝ)≤17*Real.logb 2 (2+(L:ℝ)/b) := by
  have ratio : 0≤(L:ℝ)/b := by positivity
  have logpos : 0≤ Real.logb 2 (2+(L:ℝ)/b) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  by_cases small : L≤ b ∨ b≤3
  · simp [hashRounds,small] <;> positivity
  · have hb : 4≤ b := by omega
    have hL : b< L := by omega
    have hh:=projection_bits_le hL hb
    push_cast at hh
    have bp : 0<(b:ℝ) := by exact_mod_cast (by omega : 0< b)
    have h : (b:ℝ)*hashRounds L b≤ b*(17*Real.logb 2 (2+(L:ℝ)/b)) := by nlinarith
    exact (mul_le_mul_iff_right₀ bp).mp h

theorem retained_rounds_le {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T s)) :
    let b:=hashB σ P.length
    let W:=hashInputWidth σ P.length (seededBuild P T s)
    (∑ i ∈ Finset.range j, hashRounds (W i) b) ≤ 68*bigL σ P.length := by
  intro b W
  have bound : (∑ i ∈ Finset.range j,(hashRounds (W i) b:ℝ))≤68*(bigL σ P.length:ℝ) := calc
    _ ≤ ∑ i ∈ Finset.range j,17*Real.logb 2 (2+(W i:ℝ)/b) :=
      Finset.sum_le_sum fun i _ => lemma92SeedHeapBudget_rounds_le_log b (W i)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have logs:=hash_budget_sum P T s hm hj
      change (∑ i ∈ Finset.range j,Real.logb 2 (2+(W i:ℝ)/b))≤4*(bigL σ P.length:ℝ) at logs
      linarith
  exact_mod_cast bound

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SamplerRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SamplerRAM_quotient_test {w : ℕ} (x p : BitVec w) (hp : 2≤ p.toNat) :
    ((x/p)-1).msb=decide (x.toNat < p.toNat) := by
  let q:=x.toNat/p.toNat
  have qdef : x/p=BitVec.ofNat w q := by apply BitVec.eq_of_toNat_eq; simp [q,BitVec.toNat_udiv,Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt x.isLt)]
  have hw : 0< w := by
    cases w with
    | zero => have h':=p.isLt; norm_num at h'; omega
    | succ w => omega
  have one : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [qdef]
  by_cases small : x.toNat < p.toNat
  · have z : q=0:=Nat.div_eq_of_lt small
    simp [z,small,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · have hq : 1≤ q :=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_not_gt small)
    have lim : 2*q≤ x.toNat := (Nat.mul_le_mul_right q hp).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    rw [decide_eq_false small]
    change (BitVec.ofNat w q-BitVec.ofNat w 1).msb=false
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ one hq]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have cap := x.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega

theorem word_attempt {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    let x:=ω c.coinPos
    let ok:=decide (x.toNat<(c.mem 1).toNat)
    run sampleWord ω c 4=afterAttempt c x (if ok then 5 else 4) := by
  have test:=lemma92SamplerRAM_quotient_test (ω c.coinPos) (c.mem 1) hp
  by_cases h : (ω c.coinPos).toNat < (c.mem 1).toNat
  · rw [decide_eq_true h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test
  · rw [decide_eq_false h] at test
    simp [run,Function.iterate_succ_apply',step,sampleWord,pc,Config.assign,Function.update,afterAttempt,unit,BitVec.udiv_eq,test,h]
    exact test

theorem sampler_registers {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run sampleWord ω c t).written⊆c.written∪{3,4,5} := by
  apply run_within <;> first | exact Finset.subset_union_left | skip
  intro I hi
  simp only [sampleWord,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.ImplementationProof
end

/- Stage.FieldSampler -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory DynBrooks MachineProof
open scoped ENNReal

theorem field_range (p w : ℕ) [NeZero p] (fit : p≤2^w) :
    Set.range (fieldWord p w fit)={x : BitVec w | x.toNat < p} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change (BitVec.ofNat w z.val).toNat < p
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt z).trans_le fit)]; exact ZMod.val_lt _
  · intro hx; refine ⟨(x.toNat:ZMod p),?_⟩
    change BitVec.ofNat w _=x; rw [ZMod.val_natCast_of_lt hx,BitVec.ofNat_toNat]; simp

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal
namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

theorem ae_success (a : TapeDraw w S) : ∀ᵐ ω ∂DynBrooks.coinMeasure w, ω∈a.successes Set.univ := by
  let : IsProbabilityMeasure (DynBrooks.coinMeasure w) := by unfold DynBrooks.coinMeasure; infer_instance
  apply (mem_ae_iff_prob_eq_one (a.successes_law Set.univ).1).mpr
  rw [(a.successes_law Set.univ).2]
  simp [unifProb,Fintype.card_ne_zero]

theorem value_law (a : TapeDraw w S) (E : Set S) :
    MeasurableSet (a.value ⁻¹' E) ∧ DynBrooks.coinMeasure w (a.value ⁻¹' E)=
      ENNReal.ofReal (unifProb (fun x => x∈E)) := by
  classical
  have heq (ω : Tape w) (h : ω ∈ a.successes Set.univ) : a.value ω ∈ E ↔ ω ∈ a.successes E := by
    obtain ⟨x,_,k,done⟩ := (mem_successes a _ _).mp h
    simp [mem_successes,value,done]
  have none (ω : Tape w) (h : ω ∉ a.successes Set.univ) : a.read ω=none := by
    obtain g | ⟨⟨x,k⟩,g⟩:=Option.eq_none_or_eq_some (a.read ω)
    · exact g
    · exact False.elim (h ((mem_successes a _ _).mpr ⟨x,Set.mem_univ _,k,g⟩))
  have fail (ω : Tape w) (h : ω∉a.successes Set.univ) : ω ∉ a.successes E := by
    simp [mem_successes,none ω h]
  have ms : MeasurableSet (a.value ⁻¹' E) := by
    by_cases hd : default∈E
    · have eqn : a.value ⁻¹' E=a.successes E∪(a.successes Set.univ)ᶜ := by
        ext ω; by_cases h : ω∈a.successes Set.univ
        · simpa [h] using heq ω h
        · simp [h,value,none ω h,hd]
      rw [eqn]; exact (a.successes_law E).1.union (a.successes_law _).1.compl
    · have eqn : a.value ⁻¹' E=a.successes E := by
        ext ω; by_cases h : ω∈a.successes Set.univ
        · exact heq _ h
        · simp [value,none ω h,hd,fail ω h]
      rw [eqn]; exact (a.successes_law E).1
  refine ⟨ms,Eq.trans (measure_congr ?_) (a.successes_law E).2⟩
  filter_upwards [a.ae_success] with ω h
  exact propext (heq ω h)

end TapeDraw
end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.TapeDraw

variable {w : ℕ} {S : Type*} [Fintype S]

theorem vector_read_succ (a : TapeDraw w S) (n : ℕ) (ω : Tape w) :
    (a.vector (n+1)).read ω = match a.read ω with
    | none => none
    | some (s,k) => ((a.vector n).read (afterWords k ω)).map
        (fun (v,l) => (Fin.cons s v,k+l)) := by
  obtain h | ⟨⟨s,k⟩,h⟩ := Option.eq_none_or_eq_some (a.read ω)
  · simp [vector,prod,prodRead,recode,h]
  · obtain g | ⟨⟨v,l⟩,g⟩ := Option.eq_none_or_eq_some ((a.vector n).read (afterWords k ω))
    · simp [vector,prod,prodRead,recode,h,g]
    · simp [vector,prod,prodRead,recode,h,g]
      rfl

end ExactPatternStream.ImplementationProof.TapeDraw

namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedVectorInline -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92SeedVectorInline_test_prefix {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (j : ℕ) (hj : j≤4) :
    run P ω (atBase b c) j = atBase b (run sampleWord ω c j) := by
  have h0 : P[b]?=some (.coin 3) := code 0 (by decide)
  have h1 : P[b+1]?=some (.udiv 4 3 1) := code 1 (by decide)
  have h2 : P[b+2]?=some (.sub 4 4 2) := code 2 (by decide)
  have h3 : P[b+3]?=some (.bltz 4 (b+5)) := code 3 (by decide)
  interval_cases j <;>
    simp [run,Function.iterate_succ_apply',step,atBase,Config.assign,sampleWord,pc,h0,h1,h2,h3,
      Nat.add_assoc]
  split <;> rfl

private theorem lemma92SeedVectorInline_field_attempt_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1) :
    run P ω c 4=afterAttempt c (ω c.coinPos) (if (ω c.coinPos).toNat<(c.mem 1).toNat then b+5 else b+4) := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have eqn := lemma92SeedVectorInline_test_prefix code ω c₀ rfl 4 le_rfl
  rw [lift,word_attempt ω c₀ rfl hp unit] at eqn
  rw [eqn]
  by_cases h : (ω c.coinPos).toNat<(c.mem 1).toNat <;>
    simp [c₀,atBase,afterAttempt,Config.assign,h]

private theorem lemma92SeedVectorInline_field_reject_inline {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (reject : (c.mem 1).toNat≤(ω c.coinPos).toNat) :
    run P ω c 5=afterAttempt c (ω c.coinPos) b := by
  have jump : P[b+4]?=some (.jmp b) := code 4 (by decide)
  rw [show 5=4+1 by rfl,run_succ,lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_neg (Nat.not_lt_of_ge reject)]
  simp [step,afterAttempt,Config.assign,jump]

private theorem lemma92SeedVectorInline_attempt_foot {w b : ℕ} (c : Config w) (x : BitVec w) :
    (afterAttempt c x b).written ∪ {3,4,5} ⊆ c.written∪{3,4,5} := by
  intro a ha
  simpa [afterAttempt,Config.assign,Finset.mem_union,or_assoc,or_left_comm,or_comm] using ha

private theorem lemma92SeedVectorInline_within_attempt {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (j : ℕ) (hj : j≤4) :
    (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have h := lemma92SeedVectorInline_test_prefix code ω c₀ rfl j hj
  rw [lift] at h
  rw [h]
  exact sampler_registers ω c₀ j

private theorem lemma92SeedVectorInline_run_field_until {P : Program} {b w : ℕ} (code : HasFieldCode P b)
    (ω : Tape w) (t : ℕ) (c : Config w) (pc : c.pc=b)
    (hp : 2≤(c.mem 1).toNat) (unit : c.mem 2=1)
    (no : ∀ j< t, (c.mem 1).toNat≤(ω (c.coinPos+j)).toNat)
    (yes : (ω (c.coinPos+t)).toNat<(c.mem 1).toNat) :
    let d:=run P ω c (5*t+4)
    d.pc=b+5 ∧ d.mem 3=ω (c.coinPos+t) ∧ d.coinPos=c.coinPos+t+1 ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j≤5*t+4, (run P ω c j).written ⊆ c.written ∪ {3,4,5} := by
  induction t generalizing c with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at yes ⊢
    rw [lemma92SeedVectorInline_field_attempt_inline code ω c pc hp unit,if_pos yes]
    refine ⟨rfl,?_,rfl,rfl,rfl,?_,lemma92SeedVectorInline_within_attempt code ω c pc⟩
    · simp [afterAttempt,Config.assign]
    · intro a h3 h4; simp [afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
  | succ t ih =>
    let c' := afterAttempt c (ω c.coinPos) b
    have step5 : run P ω c 5=c' :=
      lemma92SeedVectorInline_field_reject_inline code ω c pc hp unit (by simpa using no 0 (Nat.zero_lt_succ _))
    have one : c'.mem 1=c.mem 1 := by simp [c',afterAttempt,Config.assign]
    have two : c'.mem 2=1 := by simp [c',afterAttempt,Config.assign,unit]
    have idx (j : ℕ) : c'.coinPos+j=c.coinPos+(j+1) := by change c.coinPos+1+j=_; omega
    obtain ⟨q,val,pos,inn,out,mem,foot⟩:=ih c' rfl (one ▸ hp) two
      (fun j hj => by rw [idx,one]; exact no (j+1) (by omega)) (by rw [idx,one]; exact yes)
    have len : 5*(t+1)+4=5+(5*t+4) := by omega
    have main : run P ω c (5*(t+1)+4)=run P ω c' (5*t+4) := by rw [len,run_add,step5]
    simp only [main]
    refine ⟨q,?_,?_,inn,out,?_,?_⟩
    · simpa only [idx] using val
    · rw [pos,idx]
    · intro a h3 h4; rw [mem a h3 h4]
      simp [c',afterAttempt,Config.assign,Function.update_of_ne,h3,h4]
    · intro j hj
      by_cases small : j≤4
      · exact lemma92SeedVectorInline_within_attempt code ω c pc j small
      · have bound : c'.written∪{3,4,5} ⊆ c.written∪{3,4,5} := lemma92SeedVectorInline_attempt_foot c _
        rw [show j=5+(j-5) by omega,run_add,step5]
        exact (foot (j-5) (by omega)).trans bound

theorem inline_field_read {P : Program} {b p w : ℕ} [NeZero p] (code : HasFieldCode P b)
    (fit : p≤2^w) (hp : 2≤ p) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (modulus : (c.mem 1).toNat=p) (unit : c.mem 2=1)
    (x : ZMod p) (k : ℕ) (done : TapeDraw.readWord (fieldWord p w fit) (afterWords c.coinPos ω)=some (x,k)) :
    let steps:=5*(k-1)+4
    let d:=run P ω c steps
    d.pc=b+5 ∧ (d.mem 3).toNat=x.val ∧ d.coinPos=c.coinPos+k ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → d.mem a=c.mem a) ∧
      ∀ j ≤ steps, (run P ω c j).written ⊆ c.written∪{3,4,5} := by
  obtain ⟨t,rfl,early,got⟩:=(TapeDraw.readWord_iff _ _ _ _).mp done
  rw [field_range] at early
  change ω (c.coinPos+t)=fieldWord p w fit x at got
  have value : (ω (c.coinPos+t)).toNat=x.val := by
    rw [got]; exact Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le fit)
  obtain ⟨q,hv,hpos,inn,out,mem,foot⟩:=lemma92SeedVectorInline_run_field_until code ω t c pc (modulus ▸ hp) unit
    (fun j hj => by rw [modulus]; exact Nat.le_of_not_gt (early j hj))
    (by rw [modulus,value]; exact ZMod.val_lt _)
  simp only [Nat.add_sub_cancel] 
  exact ⟨q,hv ▸ value,by omega,inn,out,mem,foot⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PartialCompletion -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks MeasureTheory
open scoped ENNReal

private theorem lemma92PartialCompletion_step_coin_stable {w : ℕ} (Q : Program) (ω η : ℕ → BitVec w) (c : Config w)
    (h : η c.coinPos=ω c.coinPos) : step Q η c=step Q ω c := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I => cases I <;> simp [step,hi,h]

private theorem lemma92PartialCompletion_cursor_step {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    (step Q ω c).coinPos ≤ c.coinPos+1 := by
  cases hi : Q[c.pc]? with
  | none => simp [step,hi]
  | some I =>
    cases I <;> simp only [step,hi,Config.assign] <;> first | omega | split <;> simp [Config.assign]

private theorem lemma92PartialCompletion_cursor_run {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run Q ω c t).coinPos ≤ c.coinPos+t := by
  induction t with
  | zero => exact Nat.le_refl c.coinPos
  | succ t ih => rw [run_succ]; exact (lemma92PartialCompletion_cursor_step Q ω _).trans (by omega)

theorem run_coin_prefix {w : ℕ} (Q : Program) (ω η : ℕ → BitVec w) (c : Config w)
    (t : ℕ) (same : ∀ i< c.coinPos+t, η i=ω i) : run Q η c t=run Q ω c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,run_succ,ih (fun i hi => same i (by omega))]
    exact lemma92PartialCompletion_step_coin_stable Q ω η _ (same _ (by have := lemma92PartialCompletion_cursor_run Q ω c t; omega))

theorem extend_full_measure {w : ℕ} (ω : ℕ → BitVec w) (N : ℕ) (E : Set (ℕ → BitVec w))
    (one : ProbAtLeast (coinMeasure w) E 1) :
    ∃ η∈E, ∀ i< N,η i=ω i := by
  classical
  let μ := coinMeasure w
  letI : IsProbabilityMeasure μ := by unfold μ coinMeasure; infer_instance
  let C := Set.pi (Finset.range N : Set ℕ) (fun i => {ω i})
  have pos : 0 < μ C := by
    unfold μ C coinMeasure
    rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp
  obtain ⟨A,meas,sub,full⟩ := one
  have compl : μ Aᶜ=0 := (prob_compl_eq_zero_iff meas).mpr (le_antisymm (prob_le_one) full)
  by_contra! hnone
  have dis : C ⊆ Aᶜ := by
    intro η hη hA
    obtain ⟨i,hi,diff⟩ := hnone η (sub hA)
    exact diff (hη i (Finset.mem_range.mpr hi))
  have := measure_mono (μ:=μ) dis
  rw [compl] at this
  exact pos.not_ge this

end ExactPatternStream.MachineProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem fieldPair_iff {p w : ℕ} [NeZero p] (fit : p≤2^w) (ω : Tape w)
    (x y : ZMod p) (k : ℕ) :
    (fieldPair p w fit).read ω=some ((x,y),k) ↔ ∃ l m,
      TapeDraw.readWord (fieldWord p w fit) ω=some (x,l) ∧
      TapeDraw.readWord (fieldWord p w fit) (afterWords l ω)=some (y,m) ∧ k=l+m := by
  let read:=TapeDraw.readWord (fieldWord p w fit)
  obtain h | ⟨⟨a,l⟩,h⟩ := Option.eq_none_or_eq_some (read ω)
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h]
  obtain g | ⟨⟨b,m⟩,g⟩ := Option.eq_none_or_eq_some (read (afterWords l ω))
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h,g]
  · simp [fieldPair,TapeDraw.prod,TapeDraw.prodRead,TapeDraw.word,←show read=TapeDraw.readWord _ from rfl,h,g,and_assoc,eq_comm]

theorem pair_run {P : Program} {p w b : ℕ} [NeZero p] (code : HasPairCode P b)
    (fit : p≤2^w) (hp : 2≤ p) (ω : Tape w) (c : Config w) (pc : c.pc=b)
    (modulus : (c.mem 1).toNat=p) (unit : c.mem 2=1) (zero : c.mem 11=0)
    (x y : ZMod p) (k : ℕ)
    (done : (fieldPair p w fit).read (afterWords c.coinPos ω)=some ((x,y),k)) :
    ∃ d, Reach P ω c d ∧ d.pc=b+11 ∧ (d.mem 12).toNat=x.val ∧ (d.mem 3).toNat=y.val ∧
      d.coinPos=c.coinPos+k ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ a, a≠3 → a≠4 → a≠12 → d.mem a=c.mem a) ∧
      d.written⊆c.written∪{3,4,5,12} := by
  obtain ⟨l,m,hl,hm,rfl⟩ := (fieldPair_iff fit _ _ _ _).mp done
  let t:=5*(l-1)+4
  let f:=run P ω c t
  obtain ⟨fpc,fval,fpos,fin,fout,frame,foot⟩ := inline_field_read code.first fit hp ω c pc modulus unit x l hl
  change f.pc=b+5 at fpc
  change (f.mem 3).toNat=x.val at fval
  change f.coinPos=c.coinPos+l at fpos
  change ∀ a, a≠3 → a≠4 → f.mem a=c.mem a at frame
  have copy : f.mem 11=0 := (frame 11 (by decide) (by decide)).trans zero
  let g:=f.assign 12 (f.mem 3)
  have next : step P ω f=g := by simp [step,fpc,code.save,copy,g]
  have gpc : g.pc=b+6 := by change f.pc+1=_; rw [fpc]
  have gframe (a : ℕ) (h3 : a≠3) (h4 : a≠4) (h12 : a≠12) : g.mem a=c.mem a := by
    simp [g,Config.assign,Function.update_of_ne,h12,frame a h3 h4]
  have hmod : (g.mem 1).toNat=p := by rw [gframe 1 (by decide) (by decide) (by decide),modulus]
  have shift : afterWords g.coinPos ω=afterWords l (afterWords c.coinPos ω) := by
    change afterWords f.coinPos ω=_
    rw [fpos]
    ext i; simp [afterWords,Nat.add_assoc]
  rw [←shift] at hm
  let s:=5*(m-1)+4
  let d:=run P ω g s
  obtain ⟨q,val,pos,inn,out,keep,bound⟩:=inline_field_read code.second fit hp ω g gpc hmod
    ((gframe 2 (by decide) (by decide) (by decide)).trans unit) y m hm
  have c2g : Reach P ω c g := (show Reach P ω c f from ⟨t,rfl⟩).trans (Reach.one next)
  refine ⟨d,c2g.trans ⟨s,rfl⟩,by simpa [Nat.add_assoc] using q,?_,val,?_,inn.trans fin,out.trans fout,?_,?_⟩
  · rw [show d.mem 12=g.mem 12 from keep 12 (by decide) (by decide)]
    simpa [g,Config.assign] using fval
  · change d.coinPos=g.coinPos+m at pos
    change d.coinPos=c.coinPos+(l+m)
    rw [pos,show g.coinPos=c.coinPos+l from fpos,Nat.add_assoc]
  · intro a h3 h4 h12; exact (keep a h3 h4).trans (gframe a h3 h4 h12)
  · have left : f.written⊆c.written∪{3,4,5} := foot t le_rfl
    have right : d.written⊆g.written∪{3,4,5} := bound s le_rfl
    intro a ha; specialize right ha
    change a∈insert 12 f.written ∪ {3,4,5} at right
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at right ⊢
    rcases right with (h|h)|h
    · tauto
    · have z:=left h
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at z
      tauto
    · tauto

end ExactPatternStream.ImplementationProof

namespace ExactPatternStream.ImplementationProof.SeedRow

theorem digit_lt {p : ℕ} [NeZero p] (xy : ZMod p × ZMod p) : digit xy< p*p := by
  have a:=ZMod.val_lt xy.1
  have b:= Nat.mul_le_mul_right p (show xy.2.val+1≤ p from ZMod.val_lt _)
  dsimp [digit]; nlinarith

theorem word_groups (p q w k : ℕ) (positive : 0< q) (width : 2*q≤ w) (primeSize : p≤2^q) :
    let g:=w/(2*q)
    0< g ∧ 2*g<2^w ∧ (p*p)^g≤2^w ∧ (k/g+1)*w≤4*q*k+w := by
  let g:=w/(2*q)
  have q2 : 0<2*q := by omega
  have gp : 1≤ g := (Nat.le_div_iff_mul_le q2).mpr (by simpa using width)
  have limit : g*(2*q)≤ w := Nat.div_mul_le_self _ _
  have bound : w≤(4*q)*g := calc
    _ = w%(2*q)+(2*q)*g := (Nat.mod_add_div _ _).symm
    _ ≤ 2*q+(2*q)*g := Nat.add_le_add_right (Nat.mod_lt _ q2).le _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (2*q) gp]
  have two : 2*g≤ w := by nlinarith [Nat.mul_le_mul_left (2*g) (show 1≤ q from positive)]
  refine ⟨gp,two.trans_lt Nat.lt_two_pow_self,?_,?_⟩
  · calc
      (p*p)^g ≤ ((2^q)*(2^q))^g := Nat.pow_le_pow_left (Nat.mul_le_mul primeSize primeSize) _
      _ = (2:ℕ)^((q+q)*g) := by rw [←pow_add,←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · change (k/g+1)*w≤ _
    rw [Nat.add_mul,one_mul]
    apply Nat.add_le_add_right
    calc
      k/g*w ≤ k/g*((4*q)*g) := Nat.mul_le_mul_left _ bound
      _ = (4*q)*(k/g*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem Packed.push_value (s : Packed) {g R d : ℕ} (hu : s.used< g)
    (hv : s.value< R^s.used) (hd : d< R) :
    s.value*R+d< R^(s.used+1) ∧ (s.push g R d).used< g ∧
      (s.push g R d).value< R^(s.push g R d).used := by
  have bound:=Nat.mul_le_mul_right R (show s.value+1≤ R^s.used from hv)
  have size : s.value*R+d< R^(s.used+1) := by rw [pow_succ]; nlinarith
  refine ⟨size,?_⟩
  by_cases full : s.used+1=g
  · simp [Packed.push,full]; omega
  · simp only [Packed.push,if_neg full]; exact ⟨by omega,size⟩

theorem Packed.push_pos (s : Packed) {g R d : ℕ} (hu : s.used< g) :
    g*(s.push g R d).addr+(s.push g R d).used=g*s.addr+s.used+1 ∧
      s.addr≤(s.push g R d).addr := by
  by_cases full : s.used+1=g <;> simp [Packed.push,full,Nat.mul_add] <;> omega

theorem Packed.push_mem (s : Packed) (g R d a : ℕ) :
    (s.push g R d).mem a=if a=s.addr then s.value*R+d else s.mem a := by
  unfold Packed.push; split <;> simp [Function.update_apply]

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem View.frame {w p g n k : ℕ} {s : Packed} {c d : Config w} (h : View c p g n k s)
    (same : ∀ a, a≠3 → a≠4 → a≠12 → a≠17 → d.mem a=c.mem a) : View d p g n k s := by
  constructor
  all_goals first
    | rw [same _ (by decide) (by decide) (by decide) (by decide)]; first
        | exact h.modulus | exact h.unit | exact h.todo | exact h.save | exact h.addr
        | exact h.left | exact h.group | exact h.active | exact h.zero | exact h.radix
    | intro a ha; rw [same _ (by omega) (by omega) (by omega) (by omega)]; exact h.heap _ ha

theorem signed_zero {w : ℕ} (v : BitVec w) (hw : 0< w) (cap : 2*v.toNat<2^w) :
    (v-1#w).msb=decide (v.toNat=0) := by
  by_cases h : v.toNat=0
  · have ez : v=0 := BitVec.eq_of_toNat_eq (by simpa using h)
    simp [ez,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero h
    have ev : v=BitVec.ofNat w (k+1) := calc
      v = BitVec.ofNat w v.toNat := by rw [BitVec.ofNat_toNat]; simp
      _ = _ := congrArg (BitVec.ofNat w) ek
    have sub : v-1=BitVec.ofNat w k := by rw [ev,BitVec.ofNat_add]; simp
    change (v-1).msb=_
    rw [sub,decide_eq_false h]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^w)]
    omega

theorem test_count {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=0) (h : View c p g n k s) (hw : 0< w) (cap : 2*n<2^w) :
    run code ω c 2=tested c 5 (if n=0 then 31 else 2) := by
  have flag:=signed_zero (c.mem 5) hw (h.todo ▸ cap)
  by_cases z : n=0 <;> simp [tested,run,Function.iterate_succ_apply',step,Config.assign,code,
      pc,h.unit,flag,h.todo,z]

theorem test_keep {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=13) (h : View c p g n k s) (hw : 0< w) (cap : 2*k<2^w) :
    run code ω c 2=tested c 6 (if k=0 then 29 else 15) := by
  have flag:=signed_zero (c.mem 6) hw (h.save ▸ cap)
  by_cases z : k=0 <;> simp [tested,run,Function.iterate_succ_apply',step,Config.assign,code,
      pc,h.unit,flag,h.save,z]

theorem tested_view {w p g n k : ℕ} {s : Packed} (c : Config w) (r target : ℕ)
    (h : View c p g n k s) : View (tested c r target) p g n k s := by
  apply h.frame
  intro a _ _ _ neq; simp [tested,Config.assign,Function.update_of_ne,neq]

theorem count_down {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w)
    (pc : c.pc=29) (h : View c p g (n+1) k s) (hw : 0< w) :
    run code ω c 2=decremented c ∧ View (decremented c) p g n k s := by
  constructor
  · simp [decremented,run,Function.iterate_succ_apply',step,Config.assign,code,pc]
  · obtain ⟨modulus,unit,todo,save,addr,left,group,active,zero,radix,heap⟩:=h
    have one : (c.mem 2).toNat=1 := by simp [unit,BitVec.toNat_one hw]
    have lower : c.mem 2≤ c.mem 5 := by rw [BitVec.le_def,one,todo]; omega
    have down : (c.mem 5-c.mem 2).toNat=n := by rw [BitVec.toNat_sub_of_le lower,todo,one]; omega
    constructor
    · simpa [decremented,Config.assign] using modulus
    · simpa [decremented,Config.assign] using unit
    · simpa only [decremented,Config.assign,Function.update_self] using down
    · simpa [decremented,Config.assign] using save
    · simpa [decremented,Config.assign] using addr
    · simpa [decremented,Config.assign] using left
    · simpa [decremented,Config.assign] using group
    · simpa [decremented,Config.assign] using active
    · simpa [decremented,Config.assign] using zero
    · simpa [decremented,Config.assign] using radix
    · intro a ha; simpa [decremented,Config.assign,Function.update_of_ne (by omega : a≠5)] using heap a ha

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem store_steps {w : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=15) (ha : 18≤(c.mem 7).toNat) :
    run code ω c 7=committed c := by
  have h2 : 2≠(c.mem 7).toNat := by omega
  have h6 : 6≠(c.mem 7).toNat := by omega
  have h8 : 8≠(c.mem 7).toNat := by omega
  simp [run,Function.iterate_succ_apply',step,code,Config.assign,committed,pc,h2,h6,h8]

private theorem lemma92SeedRow_nat_mul_add {w : ℕ} (a b d : BitVec w) (cap : a.toNat*b.toNat+d.toNat<2^w) :
    (a*b+d).toNat=a.toNat*b.toNat+d.toNat := by
  simp [BitVec.toNat_add,BitVec.toNat_mul,Nat.mod_eq_of_lt cap,
    Nat.mod_eq_of_lt (by omega : a.toNat*b.toNat<2^w)]

theorem stored_view {w p g n k : ℕ} [NeZero p] {s : Packed} (c : Config w)
    (h : View c p g n (k+1) s) (x y : ZMod p) (hx : (c.mem 12).toNat=x.val)
    (hy : (c.mem 3).toNat=y.val) (ha : 18≤ s.addr) (hw : 0< w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (cap : (p*p)^g≤2^w) :
    View (committed c) p g n k (mid s (p*p) (digit (x,y))) := by
  have radixPos : 0< p*p := Nat.mul_pos (NeZero.pos p) (NeZero.pos p)
  have dig := digit_lt (x,y)
  have rle : p*p≤2^w := calc
    p*p ≤ (p*p)^g := Nat.le_self_pow (by omega) _
    _ ≤ _ := cap
  have newSmall := (s.push_value hu hv dig).1.trans_le
    ((Nat.pow_le_pow_right radixPos hu).trans cap)
  let d:=c.mem 3*c.mem 1+c.mem 12
  let v:=c.mem 10*c.mem 16+d
  have dv : d.toNat=digit (x,y) := by
    change (c.mem 3*c.mem 1+c.mem 12).toNat=_
    rw [lemma92SeedRow_nat_mul_add _ _ _ (by rw [hy,h.modulus,hx]; exact dig.trans_le rle),hy,h.modulus,hx]
    rfl
  have vv : v.toNat=s.value*(p*p)+digit (x,y) := by
    change (c.mem 10*c.mem 16+d).toNat=_
    rw [lemma92SeedRow_nat_mul_add _ _ _ (by rw [h.active,h.radix,dv]; exact newSmall),h.active,h.radix,dv]
  have one : (c.mem 2).toNat=1 := by simp [h.unit,BitVec.toNat_one hw]
  have dec (a : BitVec w) (lo : 0< a.toNat) : (a-c.mem 2).toNat=a.toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one]; omega),one]
  have addrNe (a : ℕ) (lo : a<18) : a≠(c.mem 7).toNat := by rw [h.addr]; omega
  have h5:=addrNe 5 (by decide); have h1:=addrNe 1 (by decide); have h2:=addrNe 2 (by decide)
  have h7:=addrNe 7 (by decide); have h9:=addrNe 9 (by decide); have h10:=addrNe 10 (by decide)
  have h11:=addrNe 11 (by decide); have h16:=addrNe 16 (by decide)
  have ds := dec (c.mem 6) (by rw [h.save]; omega)
  have dl := dec (c.mem 8) (by rw [h.left]; omega)
  have value : (c.mem 10*c.mem 16+(c.mem 3*c.mem 1+c.mem 12)).toNat=s.value*(p*p)+digit (x,y) := vv
  constructor
  · simpa [committed,h1] using h.modulus
  · simpa [committed,h2] using h.unit
  · simpa [committed,h5] using h.todo
  · simp [committed,ds,h.save]
  · simpa [committed,h7,mid] using h.addr
  · simp [committed,dl,h.left,mid]; omega
  · simpa [committed,h9] using h.group
  · simp [committed,h10,value,mid]
  · simpa [committed,h11] using h.zero
  · simpa [committed,h16] using h.radix
  · intro a big
    have a8 : a≠8 := by omega
    have a6 : a≠6 := by omega
    have a10 : a≠10 := by omega
    have a15 : a≠15 := by omega
    by_cases eqn : a=(c.mem 7).toNat
    · subst a
      have n8 : s.addr≠8 := by omega
      have n6 : s.addr≠6 := by omega
      simp [committed,mid,value,h.addr,n8,n6]
    · have ne : a≠s.addr := h.addr ▸ eqn
      simp [committed,a8,a6,mid,Function.update_of_ne,eqn,ne,a10,a15,h.heap _ big]

theorem post_store {w p g n k : ℕ} {s : Packed} (ω : Tape w) (c : Config w) (d : ℕ)
    (h : View c p g n k (mid s (p*p) d)) (pc : c.pc=22) (hw : 0< w) (hu : s.used< g)
    (size : 2*g<2^w) (addrCap : s.addr+1<2^w) :
    ∃ e, Reach code ω c e ∧ e.pc=29 ∧ View e p g n k (s.push g (p*p) d) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
      e.written⊆c.written∪Finset.range 18 := by
  have left : (c.mem 8).toNat=g-(s.used+1) := h.left
  have test:=signed_zero (c.mem 8) hw (by omega)
  by_cases full : s.used+1=g
  · let e:=reset (tested c 8 25) 29
    have z : (c.mem 8).toNat=0 := by omega
    have endAt : run code ω c 6=e := by
      simp [e,reset,tested,run,Function.iterate_succ_apply',step,code,Config.assign,pc,h.unit,test,z]
    have st : s.push g (p*p) d =
        {mid s (p*p) d with addr:=s.addr+1,used:=0,value:=0} := by simp [Packed.push,mid,full]
    refine ⟨e,⟨6,endAt⟩,rfl,?_,rfl,rfl,rfl,?_⟩
    · rw [st]
      obtain ⟨modulus,unit,todo,save,addr,l,group,active,zero,radix,heap⟩:=h
      have addr0 : (c.mem 7).toNat=s.addr:=addr
      constructor <;> simp [e,reset,tested,Config.assign,modulus,unit,todo,save,addr0,l,group,active,zero,
        radix,mid,BitVec.toNat_add,BitVec.toNat_one hw,Nat.mod_eq_of_lt addrCap]
      intro a ha
      simp [Function.update_of_ne (by omega : a≠10),Function.update_of_ne (by omega : a≠8),
        Function.update_of_ne (by omega : a≠7),Function.update_of_ne (by omega : a≠17)]
      exact heap _ ha
    · simp [e,reset,tested,Config.assign,Finset.insert_subset_iff]
  · let e:=tested c 8 29
    have z : (c.mem 8).toNat≠0 := by omega
    have endAt : run code ω c 3=e := by
      simp [e,tested,run,Function.iterate_succ_apply',step,code,Config.assign,pc,h.unit,test,z]
    have st : s.push g (p*p) d=mid s (p*p) d := by simp [Packed.push,mid,full]
    refine ⟨e,⟨3,endAt⟩,rfl,st ▸ tested_view c 8 29 h,rfl,rfl,rfl,?_⟩
    simp [e,tested,Config.assign,Finset.insert_subset_iff]

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof MeasureTheory
open scoped ENNReal

private theorem lemma92SeedRow_pair_code : HasPairCode code 2 := by
  refine ⟨?_,rfl,?_⟩ <;> intro i hi <;> interval_cases i <;> rfl

private theorem lemma92SeedRow_round {w p g n k : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g (n+1) k s)
    (keep : k≤ n+1) (cnt : 2*(n+1)<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr) (acap : s.addr+1<2^w)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R) (dest : s.addr∈R) (old : c.written⊆R)
    (xy : ZMod p×ZMod p) (l : ℕ) (read : (fieldPair p w fit).read (afterWords c.coinPos ω)=some (xy,l)) :
    ∃ e, Reach code ω c e ∧ e.pc=0 ∧ View e p g n (k-1) (advance s k g (p*p) (digit xy)) ∧
      e.coinPos=c.coinPos+l ∧ e.input=c.input ∧ e.output=c.output ∧ e.written⊆R := by
  obtain ⟨x,y⟩:=xy
  have hw : 0< w := by by_contra! hz; rw [show w=0 by omega,pow_zero] at cnt; omega
  let h0:=tested c 5 2
  have run0 : Reach code ω c h0 := ⟨2,by simpa [h0] using test_count ω c pc h hw cnt⟩
  have v0:=tested_view c 5 2 h
  obtain ⟨f,first,fpc,xval,yval,fpos,fin,fout,frame,charged⟩:=pair_run lemma92SeedRow_pair_code fit hp ω h0 rfl
    v0.modulus v0.unit v0.zero x y l read
  have vf : View f p g (n+1) k s := v0.frame (fun a h3 h4 h12 _ => frame a h3 h4 h12)
  have fwi : f.written⊆R := charged.trans (Finset.union_subset
    (Finset.insert_subset (fixed 17 (by decide)) old)
    (by simp [Finset.insert_subset_iff,fixed 3 (by decide),fixed 4 (by decide),fixed 5 (by decide),fixed 12 (by decide)]))
  have toF:=run0.trans first
  obtain ⟨z,toZ,zpc,vz,zpos,zin,zout,zwi⟩ : ∃ z, Reach code ω f z ∧ z.pc=29 ∧
      View z p g (n+1) (k-1) (advance s k g (p*p) (digit (x,y))) ∧
        z.coinPos=f.coinPos ∧ z.input=f.input ∧ z.output=f.output ∧ z.written⊆R := by
    cases k with
    | zero =>
      let z:=tested f 6 29
      exact ⟨z,⟨2,by simpa [z] using test_keep ω f fpc vf hw (by omega)⟩,rfl,
        tested_view _ _ _ vf,rfl,rfl,rfl,Finset.insert_subset (fixed 17 (by decide)) fwi⟩
    | succ k =>
      let z:=tested f 6 15
      have reach : Reach code ω f z := ⟨2,by simpa [z] using test_keep ω f fpc vf hw (by omega)⟩
      have view:=tested_view f 6 15 vf
      have z12 : (z.mem 12).toNat=x.val := by simpa [z,tested,Config.assign] using xval
      have z3 : (z.mem 3).toNat=y.val := by simpa [z,tested,Config.assign] using yval
      have stored : Reach code ω z (committed z) := ⟨7,store_steps ω z rfl (by rw [view.addr]; exact ha)⟩
      have midView:=stored_view z view x y z12 z3 ha hw hu hv cap
      obtain ⟨e,post,ePC,eView,ii,oo,cc,bound⟩:=post_store ω (committed z) (digit (x,y)) midView rfl hw hu hg acap
      refine ⟨e,(reach.trans stored).trans post,ePC,by simpa [advance] using eView,cc,ii,oo,?_⟩
      apply bound.trans (Finset.union_subset ?_ (fun a ha => fixed a (Finset.mem_range.mp ha)))
      have zw : z.written⊆R:=Finset.insert_subset (fixed 17 (by decide)) fwi
      have storeAddr : (z.mem 7).toNat=s.addr := view.addr
      simpa [committed,Finset.insert_subset_iff,storeAddr,dest,fixed 8 (by decide),fixed 6 (by decide),
        fixed 10 (by decide),fixed 15 (by decide)] using zw
  obtain ⟨last,view⟩:=count_down ω z zpc vz hw
  exact ⟨decremented z,((toF.trans toZ).trans ⟨2,last⟩),rfl,view,zpos.trans fpos,zin.trans fin,
    zout.trans fout,Finset.insert_subset (fixed 5 (by decide)) zwi⟩

theorem continue_row {w p g : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (n k : ℕ) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (v : Fin n→ZMod p×ZMod p) (l : ℕ)
    (done : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    ∃ d, Reach code ω c d ∧ d.pc=31 ∧ View d p g 0 0 (kept s g k (List.ofFn v)) ∧
      d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧ d.written⊆R := by
  induction n generalizing k c s l with
  | zero =>
    obtain rfl : k=0 := by omega
    have hw : 0< w := by by_contra! hz; rw [show w=0 by omega,pow_zero] at hg; omega
    have val : l=0 := by simpa [TapeDraw.vector,TapeDraw.unique] using congrArg (Option.map Prod.snd) done.symm
    subst l
    exact ⟨tested c 5 31,⟨2,by simpa using test_count ω c pc h hw cnt⟩,rfl,
      by simpa [kept] using tested_view c 5 31 h,by simp [tested,Config.assign],rfl,rfl,
      Finset.insert_subset (fixed 17 (by decide)) old⟩
  | succ n ih =>
    let a:=fieldPair p w fit
    rw [TapeDraw.vector_read_succ] at done
    cases first : a.read (afterWords c.coinPos ω) with
    | none => simp [a] at first; simp [first] at done
    | some u =>
      obtain ⟨xy,l1⟩:=u
      change (fieldPair p w fit).read _=_ at first
      simp only [first] at done
      cases tail : (a.vector n).read (afterWords l1 (afterWords c.coinPos ω)) with
      | none => change ((fieldPair p w fit).vector n).read _=_ at tail; simp [tail] at done
      | some zz =>
        obtain ⟨vs,l2⟩:=zz
        change ((fieldPair p w fit).vector n).read _=_ at tail
        simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at done
        obtain ⟨rfl,rfl⟩:=done
        let s':=advance s k g (p*p) (digit xy)
        have cur:=room s.addr le_rfl (by omega)
        obtain ⟨e,re,pe,ve,pcursor,inp,out,wr⟩:=lemma92SeedRow_round fit hp ω c pc s h keep cnt hg cap hu hv ha cur.2 R fixed cur.1 old xy l1 first
        have next : s'.used< g ∧ s'.value<(p*p)^s'.used ∧ s.addr≤ s'.addr ∧
            g*s'.addr+s'.used+(k-1)≤ g*s.addr+s.used+k := by
          by_cases hk : k=0
          · simp [s',advance,hk,hu,hv]
          · have vv:=s.push_value hu hv (digit_lt xy)
            have pp:=s.push_pos (R:=p*p) (d:=digit xy) hu
            simp only [s',advance,if_neg hk]
            exact ⟨vv.2.1,vv.2.2,pp.2,by omega⟩
        have ts : afterWords e.coinPos ω=afterWords l1 (afterWords c.coinPos ω) := by
          rw [pcursor]; ext i; simp [afterWords,Nat.add_assoc]
        rw [←ts] at tail
        obtain ⟨d,ed,pd,vd,last,i,o,r⟩:=ih (k-1) e pe s' ve (by omega) (by omega) next.1 next.2.1
          (ha.trans next.2.2.1) (fun j hj bound => room j (next.2.2.1.trans hj) (bound.trans next.2.2.2)) wr vs l2 tail
        have eqn : kept s g k (List.ofFn (Fin.cons xy vs))=kept s' g (k-1) (List.ofFn vs) := by
          cases k <;> simp [s',advance,kept,List.ofFn_succ]
        exact ⟨d,re.trans ed,pd,eqn ▸ vd,by rw [last,pcursor,Nat.add_assoc],i.trans inp,o.trans out,r⟩

theorem completion_extension {w p n : ℕ} [NeZero p] (fit : p≤2^w) (P : Program)
    (ω : Tape w) (c : Config w) (t : ℕ) :
    ∃ (η : Tape w) (v : Fin n→ZMod p×ZMod p) (l : ℕ),
      ((fieldPair p w fit).vector n).read (afterWords c.coinPos η)=some (v,l) ∧
      ∀ j≤ t,run P η c j=run P ω c j := by
  let draw:=(fieldPair p w fit).vector n
  let E:=draw.successes Set.univ
  let μ:=DynBrooks.coinMeasure w
  let : IsProbabilityMeasure μ := by unfold μ DynBrooks.coinMeasure; infer_instance
  have full : μ E=1 := (mem_ae_iff_prob_eq_one (draw.successes_law Set.univ).1).mp draw.ae_success
  obtain ⟨tail,hE,same⟩:=extend_full_measure (afterWords c.coinPos ω) t E
    ⟨E,(draw.successes_law _).1,fun _ q => q,full.ge⟩
  obtain ⟨v,_,l,returned⟩:=(draw.mem_successes _ _).mp hE
  let η : Tape w:=fun j => if j< c.coinPos then ω j else tail (j-c.coinPos)
  have etail : afterWords c.coinPos η=tail := by ext j; simp [afterWords,η]
  refine ⟨η,v,l,by rw [etail]; exact returned,?_⟩
  intro j hj
  apply run_coin_prefix
  intro i hi; by_cases small : i< c.coinPos
  · simp [η,small]
  · have v:=same (i-c.coinPos) (by omega)
    simpa [η,small,afterWords,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using v

private theorem lemma92SeedRow_footprint_of_return {w p n : ℕ} [NeZero p] (fit : p≤2^w)
    (ω : Tape w) (c : Config w) (R : Finset ℕ)
    (finish : ∀ (η : Tape w) (v : Fin n→ZMod p×ZMod p) (l : ℕ),
      ((fieldPair p w fit).vector n).read (afterWords c.coinPos η)=some (v,l) →
      ∃ d, Reach code η c d ∧ d.pc=31 ∧ d.written⊆R) (t : ℕ) :
    (run code ω c t).written⊆R := by
  obtain ⟨η,v,l,done,eqn⟩:=completion_extension (n:=n) fit code ω c t
  obtain ⟨d,⟨u,atU⟩,exitPC,bound⟩:=finish η v l done
  rw [←eqn t le_rfl]
  rcases le_total t u with small|large
  · exact (PackedRAM.run_written_mono _ _ _ small).trans (atU ▸ bound)
  · have hold (j : ℕ) : run code η d j=d := by
      induction j with
      | zero => rfl
      | succ j ih => rw [run_succ,ih]; simp [step,exitPC,code]
    rw [show t=u+(t-u) by omega,run_add,atU,hold]; exact bound

theorem continue_all_clock {w p g n k : ℕ} [NeZero p] (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=0) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (t : ℕ) :
    (run code ω c t).written⊆R := by
  apply lemma92SeedRow_footprint_of_return (n:=n) fit ω c _ _ t
  intro η v l done
  obtain ⟨d,r,pc,_,_,_,_,bound⟩:=continue_row fit hp η n k c pc s h keep cnt hg cap hu hv ha R fixed room old v l done
  exact ⟨d,r,pc,bound⟩

end ExactPatternStream.ImplementationProof.SeedRow

namespace ExactPatternStream.ImplementationProof.SeedRow

theorem Packed.fold_position (s : Packed) (g R : ℕ) (xs : List ℕ)
    (hu : s.used< g) (hv : s.value< R^s.used) (bounds : ∀ x∈xs, x< R) :
    let t:=xs.foldl (fun st d => st.push g R d) s
    g*t.addr+t.used=g*s.addr+s.used+xs.length ∧ s.addr≤ t.addr ∧
      t.used< g ∧ t.value< R^t.used := by
  induction xs generalizing s with
  | nil => exact ⟨by simp,le_rfl,hu,hv⟩
  | cons x xs ih =>
    have v:=s.push_value hu hv (bounds x (by simp))
    have pos:=s.push_pos (R:=R) (d:=x) hu
    obtain ⟨e,l,u,val⟩:=ih (s.push g R x) v.2.1 v.2.2
      (fun a ha => bounds a (by simp [ha]))
    refine ⟨?_,pos.2.trans l,u,val⟩
    simp only [List.foldl_cons,List.length_cons]
    omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SplitPackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_card (base bits w : ℕ) :
    (packedArea base bits w).card = (bits+w-1)/w := by
  rw [packedArea,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),Finset.card_range]

theorem split_packed_charge {w registers seedBase seeds recordsBase records : ℕ}
    {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      packedArea recordsBase records w) :
    spaceBits w c ≤ seeds+records+(registers+2)*w := by
  have card := Finset.card_le_card written
  have totals : c.written.card ≤ registers+(seeds+w-1)/w+(records+w-1)/w := by
    refine card.trans ((Finset.card_union_le _ _).trans ?_)
    rw [packed_area_card]
    apply Nat.add_le_add_right
    simpa [packed_area_card] using Finset.card_union_le (Finset.range registers) (packedArea seedBase seeds w)
  have weighted := Nat.mul_le_mul_left w totals
  rw [Nat.mul_add,Nat.mul_add] at weighted
  have seedProduct : w*((seeds+w-1)/w) ≤ seeds+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (seeds+w-1) w
  have recordProduct : w*((records+w-1)/w) ≤ records+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (records+w-1) w
  have seedBits : w*((seeds+w-1)/w) ≤ seeds+w :=
    seedProduct.trans (Nat.sub_le ..)
  have recordBits : w*((records+w-1)/w) ≤ records+w :=
    recordProduct.trans (Nat.sub_le ..)
  change w*c.written.card ≤ _
  rw [Nat.add_mul,Nat.mul_comm registers w,Nat.two_mul]
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem seed_record_separation {base pairs group bits w : ℕ} :
    Disjoint (Finset.Icc base (base+pairs/group))
      (guardedRecordArea (recordsBaseAfterSeeds base pairs group) bits w) := by
  rw [Finset.disjoint_left]
  intro a seed record
  have le := (Finset.mem_Icc.mp seed).2
  have ge := (packed_area_interval.mp record).1
  unfold recordsBaseAfterSeeds at ge
  omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

theorem guarded_arena_charge {w registers seedBase seeds recBase recBits : ℕ} {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      guardedRecordArea recBase recBits w) :
    spaceBits w c ≤ seeds+recBits+(registers+4)*w := by
  have charge := split_packed_charge written
  calc
    _ ≤ seeds+(recBits+2*w)+(registers+2)*w := charge
    _ = _ := by ring

end ExactPatternStream.PackedRAM
end

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

theorem trained_parent_area_cover (σ m n : ℕ) (B : List Level) (j : ℕ) :
    trainedPayloadStart σ m n B j+2*countHashBits σ m j (lvl B j).c≤ trainedHeapBits σ m n B (j+1) := by
  simp only [trainedPayloadStart,trainedHeapBits,startBit,Finset.sum_range_succ,countRecordBits,trainedCounts,countPayloadBits]
  omega

theorem PausedPromotionSource.frame {w g base : ℕ} {a b : Config w} {s : Packed}
    (h : PausedPromotionSource a g base s)
    (same : ∀ r,r=202 ∨ r=203 ∨ r=205 ∨ 512≤ r → b.mem r=a.mem r) :
    PausedPromotionSource b g base s := by
  constructor
  · rw [same 202 (by simp),h.addr]
  · rw [same 203 (by simp),h.free]
  · rw [same 205 (by simp),h.active]
  · intro r lo hi
    rw [same r (by simp [lo]),h.memory r lo hi]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedRecordMutation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem count_record_heap_writeback {w : ℕ} (c d : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i))
    (old : HeaderImage c base 0 (countRecordHeap height counts payload))
    (target : ℕ) (valid : target< height) (replacement : List Bool)
    (fit : replacement.length=(payload target).length)
    (atTarget : HeaderImage d base
      (startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length) replacement)
    (unchanged : ∀ i : ℕ,
      let start := startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length
      i < start ∨ start+replacement.length ≤ i → readBit d.mem base i=readBit c.mem base i) :
    HeaderImage d base 0 (countRecordHeap height counts (Function.update payload target replacement)) := by
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  let before := pre++countHeader (counts target)
  have lengthRows : rows.length=height := by simp [rows]
  obtain ⟨preLen,previous⟩ := count_record_heap_decompose σ m n height counts payload sizes target valid
  have first : before.length =
      startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length := by
    simp only [before,List.length_append]
    exact congrArg (·+(countHeader (counts target)).length) preLen
  have oldShape : countRecordHeap height counts payload=before++((payload target)++post) := by
    simpa only [before,List.append_assoc] using previous
  have nextRows : (List.range height).map (fun i => (counts i,Function.update payload target replacement i)) =
      rows.set target (counts target,replacement) := by
    apply List.ext_getElem
    · simp [lengthRows]
    · intro i h _
      by_cases same : i=target
      · subst i
        simp [Function.update,rows]
      · simp [Function.update_of_ne same,rows,List.getElem_set_ne (Ne.symm same)]
  have newShape : countRecordHeap height counts (Function.update payload target replacement)=
      before++(replacement++post) := by
    unfold countRecordHeap
    rw [nextRows,List.set_eq_take_append_cons_drop,if_pos (by rwa [lengthRows]),record_heap_append]
    change pre++(countHeader (counts target)++(replacement++post))=_
    simp only [before,List.append_assoc]
  rw [newShape]
  have old' : HeaderImage c base 0 (before++(payload target++post)) := oldShape ▸ old
  have new' : HeaderImage d base before.length replacement := by rw [first]; exact atTarget
  intro i hi
  have length : (before++(replacement++post)).length=(before++(payload target++post)).length := by
    simp only [List.length_append,fit]
  have reads (o : i< before.length ∨ before.length+replacement.length ≤ i) :
      readBit d.mem base (0+i)=(before++(payload target++post))[i]?.getD false := by
    rw [Nat.zero_add,unchanged i (by rwa [←first])]
    simpa only [Nat.zero_add] using old' i (length ▸ hi)
  by_cases prec : i< before.length
  · rw [reads (.inl prec),List.getElem?_append_left prec,List.getElem?_append_left prec]
  · have start : before.length ≤ i := by omega
    rw [List.getElem?_append_right start]
    by_cases inside : i< before.length+replacement.length
    · have hi' : i-before.length< replacement.length := by omega
      rw [List.getElem?_append_left hi']
      have atBit := new' (i-before.length) hi'
      simpa only [Nat.add_sub_of_le start,Nat.zero_add] using atBit
    · rw [reads (.inr (by omega)),List.getElem?_append_right start,
        List.getElem?_append_right (by omega : (payload target).length ≤ i-before.length),
        List.getElem?_append_right (by omega : replacement.length ≤ i-before.length),fit]

end ExactPatternStream.PackedRAM
end

/- Stage.PromotionHeapImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM CounterProof HashProof

namespace PromotionHeapImage
variable {σ w : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {j : ℕ}
    {z d : Config w} {payload : ℕ → List Bool}

theorem transport (h : PromotionHeapImage P T seed j z payload)
    (outside : ∀ a,
      (let B := seededBuild P T seed
       let off := trainedPayloadStart σ P.length T.length B j
       let cap := countHashBits σ P.length j (trainedCounts B j)
       a < off+cap ∨ off+2*cap ≤ a) →
        readBit d.mem (promotionHeapBase w σ P.length) a =
          readBit z.mem (promotionHeapBase w σ P.length) a) :
    PromotionHeapImage P T seed j d payload := by
  classical
  let m := P.length
  let n := T.length
  let B := seededBuild P T seed
  let counts := trainedCounts B
  let off := trainedPayloadStart σ m n B j
  let cap := countHashBits σ m j (counts j)
  let base := promotionHeapBase w σ m
  obtain ⟨row,sizes,image,zero,matchBits⟩ := h
  let old := Function.update payload j row
  have here : old j = row := Function.update_self ..
  have length : row.length = countPayloadBits σ m n j (counts j) := by
    simpa only [Function.update_self] using sizes j (Nat.lt_succ_self _)
  have room : 2*cap ≤ row.length := by
    rw [length]
    simp only [countPayloadBits]
    change 2*cap ≤ 2*cap + _ + _ + _ + _ + _
    omega
  let fresh := List.ofFn (fun k : Fin row.length => readBit d.mem base (off+k.val))
  have len : fresh.length = row.length := by simp [fresh]
  have freshImage : HeaderImage d base off fresh := by
    intro k hk
    have lt : k< row.length := len ▸ hk
    simp [fresh, List.getElem?_ofFn, lt]
  have data : Function.update old j fresh = Function.update payload j fresh := by
    funext a
    by_cases eq : a=j
    · subst a; simp
    · simp [old,Function.update_of_ne eq]
  have oldImage : HeaderImage z base off row := by
    have r := (count_record_heap_slices z base σ m n (j+1) counts old sizes image j (Nat.lt_succ_self _)).2
    rw [here] at r
    exact r
  have full := count_record_heap_writeback z d base σ m n (j+1) counts old sizes image j
    (Nat.lt_succ_self _) fresh (by rw [here,len]) freshImage (by
      intro a start ha
      change a < off ∨ off+fresh.length ≤ a at ha
      apply outside a
      rw [len] at ha
      change a < off+cap ∨ off+2*cap ≤ a
      omega)
  rw [data] at full
  refine ⟨fresh,?_,full,?_,?_⟩
  · intro a ha
    by_cases eq : a=j
    · subst a; simpa only [Function.update_self] using len.trans length
    · simpa only [Function.update_of_ne eq] using sizes a ha
  · intro a ha
    have bound : off+2*cap ≤ trainedHeapBits σ m n B (j+1) := trained_parent_area_cover σ m n B j
    exact (outside a (Or.inr (bound.trans ha))).trans (zero a ha)
  · intro k hk away
    have lt : k < row.length := len ▸ hk
    have frame := outside (off+k) (by
      change off+k < off+cap ∨ off+2*cap ≤ off+k
      change k< cap ∨ 2*cap≤ k at away
      omega)
    exact (freshImage k hk).symm.trans (frame.trans ((oldImage k lt).trans (matchBits k lt away)))

theorem frame (h : PromotionHeapImage P T seed j z payload)
    (same : ∀ a, promotionHeapBase w σ P.length ≤ a → d.mem a = z.mem a) :
    PromotionHeapImage P T seed j d payload := by
  apply h.transport
  intro a _
  unfold readBit
  rw [same _ (Nat.le_add_right ..)]

theorem frame512 (h : PromotionHeapImage P T seed j z payload)
    (same : ∀ a, 512 ≤ a → d.mem a = z.mem a) :
    PromotionHeapImage P T seed j d payload := by
  apply h.frame
  intro a ha
  have lower : 512 ≤ promotionHeapBase w σ P.length := (Nat.le_add_right 512 _).trans (Nat.le_succ _)
  exact same a (lower.trans ha)

end PromotionHeapImage
end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

theorem projection_bank_budget (b q d : Nat) (hb : 4≤ b) (hq : 2*q≤ b) :
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤10*b*(d+1) := by
  have frame : 4*q+2≤3*b := by omega
  have pad : 4*q≤2*b := by omega
  calc
    _ ≤ d*(3*b)+2*b+(d+1)*(3*b) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d frame) pad)
        (Nat.mul_le_mul_left (d+1) frame)
    _ ≤ _ := by
      rw [Nat.succ_mul d (3*b),Nat.mul_left_comm d 3 b,Nat.mul_add  (10*b) d 1,
        Nat.mul_one,Nat.mul_assoc 10 b d,Nat.mul_comm d b]
      omega

end ExactPatternStream.HashProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

end ExactPatternStream.MachineProof
end

/- Stage.OnlineReportHash -/
section
namespace ExactPatternStream.OnlineReport

private theorem lemma92OnlineReportHash_sum_range_list {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem fingerprint_append_one {p : ℕ} (a : ZMod p) (X : List Leaf) (x : Leaf) :
    fR a (X ++ [x]) = ((fR a X).1 + 1, (fR a X).2 * a + fpEnc p x) := by
  apply Prod.ext
  · simp [fR]
  · simp only [fR, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      lemma92OnlineReportHash_sum_range_list, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have e : X.length - i = (X.length - 1 - i) + 1 := by omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h,Nat.add_sub_cancel,e,pow_succ,mul_assoc]
    · simp [List.getD_eq_getElem?_getD]

theorem fingerprint_append_padding {p : ℕ} (a : ZMod p) (X : List Leaf) (n : ℕ) :
    fR a (X ++ List.replicate n .hash) = ((fR a X).1+n,(fR a X).2*a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,fingerprint_append_one,ih]
    simp [fpEnc,pow_succ,mul_assoc,Nat.add_assoc]

theorem appendItem_correct {p : ℕ} (a : ZMod p) (X : List Leaf) (item : LeafItem) :
    appendItem a (fR a X) item = fR a (X++item.expand) := by
  cases item with
  | one x => exact (fingerprint_append_one a X x).symm
  | padding n => exact (fingerprint_append_padding a X n).symm

theorem pattern_register {p : ℕ} (a : ZMod p) (events : List (Option LeafItem)) (X : List Leaf) :
    events.foldl (patternStep a) (fR a X) = fR a (events.foldl suffixStep X) := by
  induction events generalizing X with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | none => simpa [patternStep,suffixStep,show fR a []=(0,0) from rfl] using ih []
    | some item => simp [patternStep,suffixStep,appendItem_correct,ih]

end ExactPatternStream.OnlineReport
end

/- Stage.CompletenessEnds -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private theorem lemma92CompletenessEnds_stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : lemma92CompletenessEnds_Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold lemma92CompletenessEnds_Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤ runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply lemma92CompletenessEnds_stops_aux
  simp

end ExactPatternStream.CompletenessProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j< S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

end ExactPatternStream.CompletenessProof
end

/- Stage.EndpointTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j< q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0< g := by dsimp [g]; omega
    have hstart : j*g< Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j< q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g< C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0< g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.CompletenessProof
end

/- Stage.RootShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j< P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j< T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

private theorem lemma92ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact lemma92ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.CompletenessProof
end

/- Stage.OnlineReportRun -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

private theorem lemma92OnlineReportRun_run_prefix (s : List Label) (u : Label) :
    s.take ((s.takeWhile (·=u)).length)=List.replicate ((s.takeWhile (·=u)).length) u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases e : a=u
    · subst a; simp [List.replicate_succ,ih]
    · simp [e]

private theorem lemma92OnlineReportRun_all_runs (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, lemma92OnlineReportRun_PrefixRun L := by
  have run : let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      slice s 1 (c+1)=List.replicate c u := by
    dsimp [slice,runLength]
    apply lemma92OnlineReportRun_run_prefix
  induction fuel generalizing i w P A T C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl
    simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with h₁ h₂
    · intro L h; rcases List.mem_singleton.mp h with rfl
      simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
    · intro L h; rcases List.mem_singleton.mp h with rfl
      exact run
    · intro L h
      rcases List.mem_cons.mp h with rfl|mem
      · exact run
      · apply ih _ _ _ _ _ _ _ _ _ _ _ L mem
        dsimp [slice,runLength]
        apply lemma92OnlineReportRun_run_prefix

theorem top_run_word (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    slice (labels L.P) 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := by
  let B:=build F P T
  have ne : B≠[] := by apply ResidualProof.buildFrom_ne_nil
  have fit : topIndex B < B.length := by
    have := List.length_pos_iff.mpr ne; unfold topIndex; omega
  have mem : lvl B (topIndex B)∈B := by
    simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit] using List.getElem_mem fit
  exact lemma92OnlineReportRun_all_runs F _ _ _ _ _ _ _ _ _ _ _ _ mem

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReport -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

theorem pattern_after_reset {p : ℕ} (a : ZMod p) (L : Level) (events : List (Option LeafItem))
    (spells : events.foldl suffixStep []=L.Res) :
    events.foldl (patternStep a) (0,0) = fR a L.Res := by
  simpa [spells,show fR a []=(0,0) from rfl] using pattern_register a events []

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTrace -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

mutual
  theorem expand_nodeItems : ∀ t : ParseTree, (nodeItems t).flatMap LeafItem.expand=t.leaves
    | .base _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .padding _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .node _ _ cs => expand_childItems cs
  theorem expand_childItems : ∀ ts : List (Bool × ParseTree),
      (childItems ts).flatMap LeafItem.expand=ParseTree.leavesChildren ts
    | [] => rfl
    | (_,t)::ts => by
      simp [childItems,ParseTree.leavesChildren,expand_nodeItems t,expand_childItems ts]
end

theorem expand_forest (S : List ParseTree) :
    (S.flatMap nodeItems).flatMap LeafItem.expand=leavesOf S := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    simp [leavesOf] at ih ⊢
    simp [expand_nodeItems,ih]

private theorem lemma92OnlineReportTrace_suffix_items (xs : List LeafItem) (pre : List Leaf) :
    (xs.map some).foldl suffixStep pre=pre++xs.flatMap LeafItem.expand := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih => simp [suffixStep,ih,List.append_assoc]

theorem patternEvents_correct {p : ℕ} (a : ZMod p) (L : Level) :
    (patternEvents L).foldl (patternStep a) (0,0)=fR a L.Res := by
  apply pattern_after_reset
  have reset (ts : List ParseTree) :
      (ts.flatMap (fun t => (nodeItems t).map some ++ [none])).foldl suffixStep []=[] := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [suffixStep,ih]
  simp [patternEvents,reset,lemma92OnlineReportTrace_suffix_items,expand_forest,Level.Res]

end ExactPatternStream.OnlineReport
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

end ExactPatternStream.ImplementationProof
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_scan_append (pre post : Program) (hit miss : ℕ) :
    JobScanAt (pre++jobScanCode pre.length hit miss++post) pre.length hit miss := by
  let a:=stackPadTest miss
  let b:=jobTagArgs.map Assignment.instr
  let c:=getFieldCode
  let d:=slotDispatchCode (pre.length+32)
  let e : Program := [.bor 20 30 30,.jmp hit,.sub 30 30 23,.jmp pre.length]
  have al : a.length=4 := rfl
  have bl : b.length=5 := rfl
  have cl : c.length=16 := rfl
  have dl : d.length=5 := rfl
  have tail (j : ℕ) (small : j<4) : (pre++jobScanCode pre.length hit miss++post)[pre.length+30+j]?=e[j]? := by
    have atEnd:=inline_append (pre++a++b++c++d) e post j (show j< e.length from small)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,al,bl,cl,dl] at atEnd
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using atEnd
  constructor
  · intro j h
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using
      inline_append pre a (b++c++d++e++post) j (al ▸ h)
  · intro j h
    have a2:=inline_append (pre++a) b (c++d++e++post) j (bl ▸ h)
    rw [List.length_append,al] at a2
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc,List.getElem?_map] using a2
  · intro j h
    have a3:=inline_append (pre++a++b) c (d++e++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at a3
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a3
  · intro j h
    have a4:=inline_append (pre++a++b++c) d (e++post) j (dl ▸ h)
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at a4
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a4
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobSearchABI_job_search_exit_append (pre post : Program) (dst : ℕ) :
    JobSearchExitAt (pre++jobSearchExit dst++post) pre.length dst := by
  let a:=jobSearchRestore.map Assignment.instr
  have al : a.length=2 := rfl
  constructor
  · intro j h
    simpa only [jobSearchExit,a,List.append_assoc,List.getElem?_map] using
      inline_append pre a ([.jmp dst]++post) j (al ▸ h)
  · have j:=inline_append (pre++a) [.jmp dst] post 0 (by change 0<1; decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp dst]:Program)[0]?=some (.jmp dst) from rfl] at j
    simpa only [jobSearchExit,a,List.append_assoc] using j

theorem job_search_append (pre post : Program) (hit miss : ℕ) :
    JobSearchAt (pre++jobSearchCode pre.length hit miss++post) pre.length hit miss := by
  let a:=jobSearchEnter.map Assignment.instr
  let b:=jobScanCode (pre.length+6) (pre.length+40) (pre.length+43)
  let c:=jobSearchExit hit
  let d:=jobSearchExit miss
  have al : a.length=6 := rfl
  have bl : b.length=34 := rfl
  have cl : c.length=3 := rfl
  constructor
  · intro j h
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j (al ▸ h)
  · have atScan:=job_scan_append (pre++a) (c++d++post) (pre.length+40) (pre.length+43)
    rw [List.length_append,al] at atScan
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using atScan
  · have found:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b) (d++post) hit
    rw [List.length_append,List.length_append,al,bl] at found
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using found
  · have empty:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b++c) post miss
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at empty
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using empty

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_pop_write_append (pre post : Program) :
    JobPopWriteAt (pre++jobPopWriteCode++post) pre.length := by
  let args:=jobPopStoreOps.map Assignment.instr
  have pl : popJobCode.length=13 := rfl
  have al : args.length=6 := rfl
  constructor
  · intro j h
    simpa only [jobPopWriteCode,args,List.append_assoc] using
      inline_append pre popJobCode (args++putFieldCode++post) j (pl ▸ h)
  · intro j h
    have pos:=inline_append (pre++popJobCode) args (putFieldCode++post) j (al ▸ h)
    rw [List.length_append,pl] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc,List.getElem?_map] using pos
  · intro j h
    have pos:=inline_append (pre++popJobCode++args) putFieldCode post j h
    rw [List.length_append,List.length_append,pl,al] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_bank_pop_append (pre post : Program) :
    JobBankPopAt (pre++jobBankPopCode++post) pre.length := by
  let ops:=jobBankAddressOps.map Assignment.instr
  have al : ops.length=4 := rfl
  have gl : getFieldCode.length=16 := rfl
  constructor
  · intro j h
    simpa only [jobBankPopCode,ops,List.append_assoc,List.getElem?_map] using
      inline_append pre ops (getFieldCode++jobPopWriteCode++post) j (al ▸ h)
  · intro j h
    have atRead := inline_append (pre++ops) getFieldCode (jobPopWriteCode++post) j (gl ▸ h)
    rw [List.length_append,al] at atRead
    simpa only [jobBankPopCode,ops,List.append_assoc] using atRead
  · have finish := job_pop_write_append (pre++ops++getFieldCode) post
    rw [List.length_append,List.length_append,al,gl] at finish
    simpa only [jobBankPopCode,ops,List.append_assoc] using finish

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_append (pre post : Program) (empty : ℕ) :
    JobDispatchAt (pre++jobDispatchCode pre.length empty++post) pre.length empty := by
  let s:=jobSearchCode pre.length (pre.length+46) empty
  have sl : s.length=46 := rfl
  constructor
  · simpa only [jobDispatchCode,List.append_assoc] using job_search_append pre (jobBankPopCode++post) (pre.length+46) empty
  · have loc:=job_bank_pop_append (pre++s) post
    rw [List.length_append,sl] at loc
    simpa only [s,jobDispatchCode,List.append_assoc] using loc

end ExactPatternStream.HashProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

private theorem lemma92ClogRAM_pow_clog_cap {x : ℕ} (hx : 0< x) : 2^Nat.clog 2 x≤2*x := by
  cases e : Nat.clog 2 x with
  | zero => simp; omega
  | succ j =>
    have h : j< Nat.clog 2 x := by omega
    have hh:=Nat.pow_lt_of_lt_clog h
    rw [pow_succ]; omega

private theorem lemma92ClogRAM_clog_loop {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) (j : ℕ) (hj : j≤ Nat.clog 2 x) :
    lemma92ClogRAM_ClogLoop (run clogCode ω c (3+5*j)) x j := by
  induction j with
  | zero => simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc,input]
  | succ j ih =>
    let q:=run clogCode ω c (3+5*j)
    obtain ⟨pc',num,unit,pow,cnt⟩ := ih (by omega)
    change q.pc=3 at pc'
    change (q.mem 0).toNat=x at num
    change q.mem 1=1 at unit
    change q.mem 2=BitVec.ofNat w (2^j) at pow
    change q.mem 3=BitVec.ofNat w j at cnt
    have small : 2^j< x := Nat.pow_lt_of_lt_clog (by omega : j< Nat.clog 2 x)
    have value : (q.mem 2).toNat=2^j := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sign : (q.mem 2-q.mem 0).msb=true := by
      rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_true small]
    have plus : q.mem 2+q.mem 2=BitVec.ofNat w (2^(j+1)) := by
      rw [pow,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have next : q.mem 3+q.mem 1=BitVec.ofNat w (j+1) := by
      rw [cnt,unit,BitVec.ofNat_add]; rfl
    rw [unit] at next
    rw [show 3+5*(j+1)=(3+5*j)+5 by omega,run_add]
    change lemma92ClogRAM_ClogLoop (run clogCode ω q 5) x (j+1)
    simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign,num,plus,unit]
    exact next

theorem clog_machine {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) :
    let k:=Nat.clog 2 x
    let d:=run clogCode ω c (3+5*k+3)
    d.pc=9 ∧ d.mem 2=BitVec.ofNat w (2^k) ∧ d.mem 3=BitVec.ofNat w k := by
  let k:=Nat.clog 2 x
  let q:=run clogCode ω c (3+5*k)
  obtain ⟨pc',num,unit,pow,cnt⟩:=lemma92ClogRAM_clog_loop ω c pc input hx cap k le_rfl
  change q.pc=3 at pc'
  change (q.mem 0).toNat=x at num
  change q.mem 2=BitVec.ofNat w (2^k) at pow
  change q.mem 3=BitVec.ofNat w k at cnt
  have lim : 2^k≤2*x := lemma92ClogRAM_pow_clog_cap hx
  have reached : x≤2^k := Nat.le_pow_clog (by decide) x
  have value : (q.mem 2).toNat=2^k := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : (q.mem 2-q.mem 0).msb=false := by
    rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_false reached.not_gt]
  dsimp only
  rw [run_add]
  change (run clogCode ω q 3).pc=9 ∧ (run clogCode ω q 3).mem 2=_ ∧ (run clogCode ω q 3).mem 3=_
  simp [run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign]
  exact ⟨by simpa [k] using pow,cnt⟩

theorem clog_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run clogCode ω c t).written⊆c.written∪Finset.range 5 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem job_terminal_append (pre post : Program) (frame scan : ℕ) :
    JobTerminalAt (pre++jobTerminalCode frame scan++post) pre.length frame scan := by
  let a : Program := [.sub 35 34 17,.bltz 35 frame]
  let b := jobTerminalOps.map Assignment.instr
  have al : a.length=2 := rfl
  have bl : b.length=5 := rfl
  have start (j : ℕ) (h : j<2) :
      (pre++jobTerminalCode frame scan++post)[pre.length+j]?=a[j]? := by
    simpa only [jobTerminalCode,a,b,List.append_assoc] using inline_append pre a (b++([.jmp scan]++post)) j (al ▸ h)
  constructor
  · simpa only [a,Nat.add_zero,List.getElem?_cons_zero] using start 0 (by decide)
  · exact start 1 (by decide)
  · intro j h
    have atOp:=inline_append (pre++a) b ([.jmp scan]++post) j (bl ▸ h)
    rw [List.length_append,al] at atOp
    simpa only [jobTerminalCode,a,b,List.append_assoc,List.getElem?_map] using atOp
  · have atJ:=inline_append (pre++a++b) [.jmp scan] post 0 (by change 0<1; decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero,show ([.jmp scan]:Program)[0]?=some (.jmp scan) from rfl] at atJ
    simpa only [jobTerminalCode,a,b,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_kernel_head_append (pre post : Program) (frame empty : ℕ) :
    JobKernelHeadAt (pre++jobKernelHead pre.length frame empty++post) pre.length frame empty := by
  let a:=jobDispatchCode pre.length empty
  have al : a.length=111 := rfl
  constructor
  · simpa only [jobKernelHead,List.append_assoc] using job_dispatch_append pre (jobTerminalCode frame pre.length++post) empty
  · have t:=job_terminal_append (pre++a) post frame pre.length
    rw [List.length_append,al] at t
    simpa only [a,jobKernelHead,List.append_assoc] using t

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_tail_append (pre post : Program) (scan : ℕ) :
    JobFrameTailAt (pre++frameTailCode pre.length scan++post) pre.length scan := by
  let a:=frameTagOps.map Assignment.instr
  let b : Program := [.bltz 35 (pre.length+4),.jmp (pre.length+43)]
  let e:=jobChildrenArgs.map Assignment.instr
  let f:=putFieldCode
  let g:=frameResumeOps.map Assignment.instr
  let h : Program := [.jmp scan]
  have atBlock (x y z : Program) (eqn : x++y++z=frameTailCode pre.length scan)
      (j : ℕ) (hj : j < y.length) :
      (pre++frameTailCode pre.length scan++post)[pre.length+x.length+j]?=y[j]? := by
    have hh:=inline_append (pre++x) y (z++post) j hj
    simpa only [←eqn,List.length_append,List.append_assoc] using hh
  have atA:=atBlock [] a (b++e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atB:=atBlock a b (e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atE:=atBlock (a++b) e (f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atF:=atBlock (a++b++e) f (g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atG:=atBlock (a++b++e++f) g h (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atH:=atBlock (a++b++e++f++g) h [] (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have a0 : ([]:Program).length=0 := rfl
  have ab : (a++b).length=4 := rfl
  have abef : (a++b++e++f).length=43 := rfl
  exact ⟨fun j hj=> by simpa only [a0,Nat.add_zero,a,List.getElem?_map] using atA j hj,
    atB 0 (by change 0 < 2; decide),atB 1 (by change 1 < 2; decide),
    fun j hj=> by simpa only [ab,e,List.getElem?_map] using atE j hj,fun j hj=> atF j hj,
    fun j hj=> by simpa only [abef,g,List.getElem?_map] using atG j hj,atH 0 (by change 0 < 1; decide)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_call_append (pre post : Program) :
    FrameCallAt (pre++frameCallCode pre.length++post) pre.length := by
  let args := projectionFrameArgs.map Assignment.instr
  have len : args.length=15 := rfl
  constructor
  · intro j h
    have a := inline_append pre args (packedRoundUpdateCode.map (offsetInstr (pre.length+15))++post) j
      (by simpa [args] using h)
    simpa only [frameCallCode,args,List.append_assoc,List.getElem?_map] using a
  · have k := atBoundary_append (pre++args) packedRoundUpdateCode post packedRoundUpdateCode.length le_rfl
    simpa only [List.length_append,len,args,frameCallCode,List.take_length,List.append_assoc] using k

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_start_append (pre post : Program) (scan : ℕ) :
    JobStartAt (pre++jobStartCode scan++post) pre.length scan := by
  let a:=jobStartOps.map Assignment.instr
  let b:=putFieldCode
  let tail : Program := [.bor 12 19 19,.jmp scan]
  have al : a.length=9 := rfl
  have bl : b.length=26 := rfl
  have atEnd (j : ℕ) (h : j<2) : (pre++jobStartCode scan++post)[pre.length+35+j]?=tail[j]? := by
    have atJ:=inline_append (pre++a++b) tail post j (show j< tail.length from h)
    rw [List.length_append,List.length_append,al,bl] at atJ
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using atJ
  constructor
  · intro j h
    simpa only [a,b,tail,jobStartCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(tail++post)) j (al ▸ h)
  · intro j h
    have pos:=inline_append (pre++a) b (tail++post) j (bl ▸ h)
    rw [List.length_append,al] at pos
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using pos
  · exact atEnd 0 (by decide)
  · exact atEnd 1 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.WriteFootprintFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

private theorem lemma92WriteFootprintFrame_step_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) :
    step Q ω (withPriorWrites cells c) = withPriorWrites cells (step Q ω c) := by
  cases f : Q[c.pc]? with
  | none => simp [withPriorWrites,step,f]
  | some i =>
    cases i with
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,withPriorWrites,f,test]
    | read i =>
      cases h : c.input <;> simp [step,withPriorWrites,f,h,Config.assign,Finset.insert_union]
    | _ => simp [withPriorWrites,step,f,Config.assign,Finset.insert_union]

theorem run_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) (t : ℕ) :
    run Q ω (withPriorWrites cells c) t = withPriorWrites cells (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,run_succ,ih,lemma92WriteFootprintFrame_step_prior]

private theorem lemma92WriteFootprintFrame_step_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (i : ℕ) (away : i ∉ (step Q ω c).written) :
    (step Q ω c).mem i = c.mem i := by
  cases f : Q[c.pc]? with
  | none => simp [step,f]
  | some instr =>
    cases instr with
    | bltz k l => by_cases test : (c.mem k).msb=true <;> simp [step,f,test]
    | read k =>
      cases inp : c.input <;> simp [step,f,Config.assign,inp] at away ⊢
      exact Function.update_of_ne away.1 _ _
    | _ =>
      simp [step,f,Config.assign] at away ⊢
      all_goals exact Function.update_of_ne away.1 _ _

theorem run_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (t i : ℕ) (away : i ∉ (run Q ω c t).written) :
    (run Q ω c t).mem i = c.mem i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at away ⊢
    exact (lemma92WriteFootprintFrame_step_mem_of_unwritten Q ω _ _ away).trans
      (ih (fun h => away (step_written_mono Q ω _ h)))

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_push_append (pre post : Program) (done : ℕ) :
    ProjectionPushAt (pre++projectionPushCode pre.length done++post) pre.length done := by
  let a:=jobStartCode (pre.length+37)
  let b:=jobKernelHead (pre.length+37) (pre.length+156) done
  let c:=frameCallCode (pre.length+156)
  let e:=frameTailCode (pre.length+272) (pre.length+37)
  have al : a.length=37 := rfl
  have bl : b.length=119 := rfl
  have cl : c.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+156 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+272 := by rw [List.length_append,ab,cl]
  constructor
  · simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using job_start_append pre (b++(c++(e++post))) (pre.length+37)
  · have h:=job_kernel_head_append (pre++a) (c++(e++post)) (pre.length+156) done
    rw [List.length_append,al] at h
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using h
  · have f:=frame_call_append (pre++a++b) (e++post)
    rw [ab] at f
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using f
  · have tail:=frame_tail_append (pre++a++b++c) post (pre.length+37)
    rw [abc] at tail
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using tail

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_bit_append (pre post : Program) (done : ℕ) :
    ProjectionBitAt (pre++projectionBitCode pre.length done++post) pre.length done := by
  let a:=projectionBitOps.map Assignment.instr
  let b : Program := [.bltz 55 done]
  let e:=projectionBitEmitOps.map Assignment.instr
  let f:=projectionPushCode (pre.length+10) done
  have al : a.length=6 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_push_append (pre++a++b++e) post done
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem pause_label_append (pre post : Program) : PauseLabelAt (pre++pauseLabelCode++post) pre.length := by
  let a:=pauseLabelArgs.map Assignment.instr
  let b:=putFieldCode
  let e:Program:=[.bor 12 19 19]
  have al : a.length=14 := rfl
  have bl : b.length=26 := rfl
  constructor
  · intro j hj
    simpa only [a,b,e,pauseLabelCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(e++post)) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) e post 0 (show 0 < e.length by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem resume_label_append (pre post : Program) : ResumeLabelAt (pre++resumeLabelCode++post) pre.length := by
  let a:=resumeLabelArgs.map Assignment.instr
  let b:=getFieldCode
  let e:=resumeLabelDecode.map Assignment.instr
  have al : a.length=9 := rfl
  have bl : b.length=16 := rfl
  constructor
  · intro j hj
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using inline_append pre a (b++e++post) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e post j (show j < e.length from hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_word_append (pre post : Program) (done : ℕ) :
    ProjectionWordAt (pre++projectionWordCode pre.length done++post) pre.length done := by
  let a:=projectionWordCount.map Assignment.instr
  let b : Program := [.bltz 54 done]
  let e:=projectionWordSelect.map Assignment.instr
  let f:=projectionBitCode (pre.length+6) pre.length
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_bit_append (pre++a++b++e) post pre.length
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackContinue -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 4096 in
theorem projection_callback_continue_append (pre post : Program) :
    ProjectionCallbackContinueAt (pre++projectionCallbackContinueCode pre.length++post) pre.length := by
  let w:=projectionWordCode (pre.length+34) (pre.length+373)
  have rl : resumeLabelCode.length=34 := rfl
  have wl : w.length=339 := rfl
  constructor
  · simpa only [projectionCallbackContinueCode,List.append_assoc] using resume_label_append pre (w++pauseLabelCode++post)
  · have h:=projection_word_append (pre++resumeLabelCode) (pauseLabelCode++post) (pre.length+373)
    rw [List.length_append,rl] at h
    simpa only [projectionCallbackContinueCode,List.append_assoc] using h
  · have h:=pause_label_append (pre++resumeLabelCode++w) post
    rw [List.length_append,List.length_append,rl,wl,show pre.length+34+339=pre.length+373 by omega] at h
    simpa only [w,projectionCallbackContinueCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_transfer_append (pre post : Program) :
    FlushTransferAt (pre++flushTransferCode++post) pre.length := by
  constructor <;> first
  | intro j hj
    have h:=inline_append pre flushTransferCode post
    first
    | simpa [flushTransferCode,List.getElem?_append_left (show j < (flushLoadArgs.map Assignment.instr).length from hj),
        List.getElem?_map] using h j (show j < flushTransferCode.length by change j < 62; omega)
    | simpa only [flushTransferCode,List.append_assoc,Nat.add_assoc,
        List.getElem?_append_right (show (flushLoadArgs.map Assignment.instr).length ≤ 4+j by change 4 ≤ 4+j; omega),
        show (flushLoadArgs.map Assignment.instr).length=4 from rfl,Nat.add_sub_cancel_left,
        List.getElem?_append_left (show j < getFieldCode.length from hj)] using
        h (4+j) (show 4+j < flushTransferCode.length by change 4+j < 62; omega)
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode).length=pre.length+20 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode) (flushMoveOps.map Assignment.instr)
        (putFieldCode++([.bor 12 19 19]++post)) j (show j < (flushMoveOps.map Assignment.instr).length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc,List.getElem?_map] using B
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr).length=pre.length+35 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr)
        putFieldCode ([.bor 12 19 19]++post) j (show j < putFieldCode.length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc] using B
  | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode).length=pre.length+61 := by simp only [List.length_append]; rfl
    have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode)
      [.bor 12 19 19] post 0 (by decide)
    rw [A] at B
    simpa only [flushTransferCode,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using B

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_projection_append (pre post : Program) (done : Nat) :
    FlushProjectionAt (pre++flushProjectionCode pre.length done++post) pre.length done := by
  let a:=flushGuardOps.map Assignment.instr
  let b : Program:=[.bltz 10 done]
  let c:=flushTransferCode
  let d:=jobKernelHead (pre.length+65) (pre.length+184) pre.length
  let e:=frameCallCode (pre.length+184)
  let f:=frameTailCode (pre.length+300) (pre.length+65)
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have cl : c.length=62 := rfl
  have dl : d.length=119 := rfl
  have el : e.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+3 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+65 := by rw [List.length_append,ab,cl]
  have abcd : (pre++a++b++c++d).length=pre.length+184 := by rw [List.length_append,abc,dl]
  have abcde : (pre++a++b++c++d++e).length=pre.length+300 := by rw [List.length_append,abcd,el]
  constructor
  · intro j hj
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++e++f++post) j (show j < a.length from hj)
  · have h:=inline_append (pre++a) b (c++d++e++f++post) 0 (show 0 < b.length from Nat.zero_lt_succ 0)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=flush_transfer_append (pre++a++b) (d++e++f++post)
    rw [ab] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=job_kernel_head_append (pre++a++b++c) (e++f++post) (pre.length+184) pre.length
    rw [abc] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_call_append (pre++a++b++c++d) (f++post)
    rw [abcd] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_tail_append (pre++a++b++c++d++e) post (pre.length+65)
    rw [abcde] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem heap_hash_end_append (pre post : Program) :
    HeapHashEndAt (pre++heapHashEndCode++post) pre.length := by
  constructor
  · intro j hj
    have left : j < heapHashEndCode.length := by change j < 12; omega
    rw [List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_left hj]
  · intro j hj
    have left : 5+j < heapHashEndCode.length := by change 5+j < 12; omega
    rw [Nat.add_assoc,List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_right (show heapHashEndArgs.length ≤ 5+j by change 5 ≤ 5+j; omega)]
    simp [heapHashEndArgs]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_pad_append (pre post : Program) (done : ℕ) :
    ProjectionPadAt (pre++projectionPadCode pre.length done++post) pre.length done := by
  let a:=projectionPadOps.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j hj
    simpa only [a,projectionPadCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (projectionWordCode (pre.length+5) done++post) j (al ▸ hj)
  · have h:=projection_word_append (pre++a) post done
    rw [List.length_append,al] at h
    simpa only [projectionPadCode,a,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_hash_return_append (pre post : Program) :
    ProjectionHashReturnAt (pre++projectionHashReturnCode pre.length++post) pre.length := by
  let a:=projectionPadCode pre.length (pre.length+344)
  let b:=flushProjectionCode (pre.length+344) (pre.length+695)
  let c:=heapHashEndCode
  have al : a.length=344 := rfl
  have bl : b.length=351 := rfl
  have ab : (pre++a++b).length=pre.length+695 := by rw [List.length_append,List.length_append,al,bl]
  constructor
  · simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using
      projection_pad_append pre (b++c++post) (pre.length+344)
  · have h:=flush_projection_append (pre++a) (c++post) (pre.length+695)
    rw [List.length_append,al] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h
  · have h:=heap_hash_end_append (pre++a++b) post
    rw [ab] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_last_label_append (pre post : Program) :
    ProjectionLastLabelAt (pre++projectionLastLabelCode pre.length++post) pre.length := by
  let a:=projectionWordCode pre.length (pre.length+339)
  let b:=projectionHashReturnCode (pre.length+339)
  have al : a.length=339 := rfl
  constructor
  · simpa only [projectionLastLabelCode,a,b,List.append_assoc] using
      projection_word_append pre (b++post) (pre.length+339)
  · have h:=projection_hash_return_append (pre++a) post
    rw [List.length_append,al] at h
    simpa only [projectionLastLabelCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem projection_callback_end_append (pre post : Program) :
    ProjectionCallbackEndAt (pre++projectionCallbackEndCode pre.length++post) pre.length := by
  have len : resumeLabelCode.length=34 := rfl
  constructor
  · simpa only [projectionCallbackEndCode,List.append_assoc] using
      resume_label_append pre (projectionLastLabelCode (pre.length+34)++post)
  · have site:=projection_last_label_append (pre++resumeLabelCode) post
    rw [List.length_append,len] at site
    simpa only [projectionCallbackEndCode,List.append_assoc] using site

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem replay_group_append (pre post : Program) :
    ReplayGroupAt (pre++replayGroupCode pre.length++post) pre.length := by
  let a:=replayDispatchOps.map Assignment.instr
  let b:Program:=[.bltz 59 (pre.length+424)]
  let m:=projectionCallbackContinueCode (pre.length+9)
  let j:Program:=[.jmp pre.length]
  let z:=projectionCallbackEndCode (pre.length+424)
  have al:a.length=8 := rfl
  have ml:m.length=414 := rfl
  have atB:(pre++a).length=pre.length+8 := by rw [List.length_append,al]
  have atM:(pre++a++b).length=pre.length+9 := by rw [List.length_append,atB];rfl
  have atJ:(pre++a++b++m).length=pre.length+423 := by rw [List.length_append,atM,ml]
  have atZ:(pre++a++b++m++j).length=pre.length+424 := by rw [List.length_append,atJ];rfl
  constructor
  · intro i hi
    have h:=inline_append pre a (b++m++j++z++post) i (al ▸ hi)
    simpa only [a,replayGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a) b (m++j++z++post) 0 (by change 0 < 1;decide)
    rw [atB,Nat.add_zero] at h
    simpa only [b,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_continue_append (pre++a++b) (j++z++post)
    rw [atM] at h
    simpa only [replayGroupCode,List.append_assoc] using h
  · have h:=inline_append (pre++a++b++m) j (z++post) 0 (by change 0 < 1;decide)
    rw [atJ,Nat.add_zero] at h
    simpa only [j,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_end_append (pre++a++b++m++j) post
    rw [atZ] at h
    simpa only [replayGroupCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 8192 in
theorem learned_group_append (pre post : Program) :
    LearnedGroupAt (pre++learnedGroupCode pre.length++post) pre.length := by
  let a:=projectionCallbackContinueCode pre.length
  let b:=replayGroupCode (pre.length+414)
  constructor
  · simpa only [learnedGroupCode,a,b,List.append_assoc] using projection_callback_continue_append pre (b++post)
  · have h:=replay_group_append (pre++a) post
    rw [List.length_append,show a.length=414 from rfl] at h
    simpa only [learnedGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_slot_append (pre post : Program) : SeedSlotAt (pre++seedSlotCode++post) pre.length := by
  let a:=seedLoadArgs.map Assignment.instr
  let b:=getFieldCode
  let c:=seedStoreArgs.map Assignment.instr
  have al : a.length=4 := rfl
  have bl : b.length=16 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using inline_append pre a (b++(c++(putFieldCode++post))) j (al ▸ h)
  · intro j h
    have item:=inline_append (pre++a) b (c++(putFieldCode++post)) j (bl ▸ h)
    rw [List.length_append,al] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item
  · intro j h
    have item:=inline_append (pre++a++b) c (putFieldCode++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using item
  · intro j h
    have item:=inline_append (pre++a++b++c) putFieldCode post j h
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_clear_append (pre post : Program) : SeedClearAt (pre++seedClearCode++post) pre.length := by
  let a:=seedClearArgs.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j h
    simpa only [seedClearCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a (putFieldCode++post) j (al ▸ h)
  · intro j h
    have atJ:=inline_append (pre++a) putFieldCode post j h
    rw [List.length_append,al] at atJ
    simpa only [seedClearCode,a,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedControl_seed_choose_append (pre post : Program) (body done : ℕ) :
    SeedChooseAt (pre++seedChooseCode body done++post) pre.length body done := by
  let a:=seedChooseOps.map Assignment.instr
  let tail : Program := [.bltz 35 body,.jmp done]
  have al : a.length=4 := rfl
  have endAt (j : ℕ) (h : j<2) : (pre++seedChooseCode body done++post)[pre.length+4+j]?=tail[j]? := by
    have pos:=inline_append (pre++a) tail post j (show j< tail.length from h)
    rw [List.length_append,al] at pos; simpa only [seedChooseCode,a,tail,List.append_assoc] using pos
  constructor
  · intro j h
    simpa only [seedChooseCode,a,tail,List.append_assoc,List.getElem?_map] using inline_append pre a (tail++post) j (al ▸ h)
  · exact endAt 0 (by decide)
  · exact endAt 1 (by decide)

private theorem lemma92ProjectionSeedControl_seed_next_append (pre post : Program) (loop : ℕ) :
    SeedNextAt (pre++seedNextCode loop++post) pre.length loop := by
  let a:=seedNextOps.map Assignment.instr
  have al : a.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedNextCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a ([.jmp loop]++post) j (al ▸ h)
  · have pos:=inline_append (pre++a) [.jmp loop] post 0 (show 0<1 from by decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp loop]:Program)[0]?=some (.jmp loop) from rfl] at pos
    simpa only [seedNextCode,a,List.append_assoc] using pos

theorem seed_loop_append (pre post : Program) (done : ℕ) :
    SeedLoopAt (pre++seedInitLoop pre.length done++post) pre.length done := by
  let a:=seedClearCode
  let b:=seedChooseCode (pre.length+37) done
  let c:=seedSlotCode
  let e:=seedNextCode pre.length
  have al : a.length=31 := rfl
  have ab : (pre++a++b).length=pre.length+37 := by rw [List.length_append,List.length_append,al]; rfl
  have abc : (pre++a++b++c).length=pre.length+91 := by rw [List.length_append,ab]; rfl
  constructor
  · simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using seed_clear_append pre (b++(c++(e++post)))
  · have pos:=lemma92ProjectionSeedControl_seed_choose_append (pre++a) (c++(e++post)) (pre.length+37) done
    rw [List.length_append,al] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=seed_slot_append (pre++a++b) (e++post)
    rw [ab] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=lemma92ProjectionSeedControl_seed_next_append (pre++a++b++c) post pre.length
    rw [abc] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos

theorem projection_seed_init_append (pre post : Program) (done : ℕ) :
    ProjectionSeedInitAt (pre++projectionSeedInitCode pre.length done++post) pre.length done := by
  let a:=seedBeginOps.map Assignment.instr
  have al : a.length=6 := rfl
  constructor
  · intro j h
    simpa only [a,projectionSeedInitCode,List.append_assoc,List.getElem?_map] using inline_append pre a (seedInitLoop (pre.length+6) done++post) j (al ▸ h)
  · have pos:=seed_loop_append (pre++a) post done
    rw [List.length_append,al] at pos; simpa only [a,projectionSeedInitCode,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_group_start_append (pre post : Program) :
    ProjectionGroupStartAt (pre++projectionGroupStartCode pre.length++post) pre.length := by
  let a:=projectionSeedInitCode pre.length (pre.length+106)
  let b:=emptyParserOps.map Assignment.instr
  have al : a.length=106 := rfl
  have bl : b.length=2 := rfl
  constructor
  · simpa only [projectionGroupStartCode,a,b,List.append_assoc] using
      projection_seed_init_append pre (b++pauseLabelCode++post) (pre.length+106)
  · intro j hj
    have h:=inline_append (pre++a) b (pauseLabelCode++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,List.getElem?_map] using h
  · have h:=pause_label_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,Nat.add_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem projection_group_first_append (pre post : Program) :
    ProjectionGroupFirstAt (pre++projectionGroupFirstCode pre.length++post) pre.length := by
  let a:Program:=[.bor 56 37 37]
  let b:=projectionGroupStartCode (pre.length+1)
  let c:Program:=[.bor 37 56 56]
  have al : a.length=1 := rfl
  have bl : b.length=149 := rfl
  constructor
  · have h:=inline_append pre a (b++c++post) 0 (by decide)
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using h
  · have h:=projection_group_start_append (pre++a) (c++post)
    rw [List.length_append,al] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) c post 0 (by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupFromRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem learned_record_group_append (pre post : Program) :
    LearnedRecordGroupAt (pre++learnedRecordGroupCode pre.length++post) pre.length := by
  let a:=projectionGroupFirstCode pre.length
  let b:=learnedGroupCode (pre.length+151)
  constructor
  · simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using projection_group_first_append pre (b++post)
  · have h:=learned_group_append (pre++a) post
    rw [List.length_append,show a.length=151 from rfl] at h
    simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCount -/
section
namespace ExactPatternStream.HashProof

theorem roundsD_two : roundsD 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le (s := {r | dNext^[r] 2 = 2})
  rfl

theorem roundsD_succ_step {d : ℕ} (h : 2 < d) :
    roundsD d = roundsD (dNext d) + 1 := by
  have hn : 2 ≤ dNext d := by unfold dNext; omega
  have witness : dNext^[roundsD (dNext d) + 1] d = 2 := by
    rw [Function.iterate_succ_apply, rounds_reach _ hn]
  have upper : roundsD d ≤ roundsD (dNext d) + 1 :=
    Nat.sInf_le (s := {r | dNext^[r] d = 2}) witness
  have atD := rounds_reach d (by omega)
  cases k : roundsD d with
  | zero => rw [k] at atD; change d = 2 at atD; omega
  | succ j =>
    rw [k, Function.iterate_succ_apply] at atD
    have lower : roundsD (dNext d) ≤ j :=
      Nat.sInf_le (s := {r | dNext^[r] (dNext d) = 2}) atD
    omega

end ExactPatternStream.HashProof
end

/- Stage.HashRoundCountRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks HashProof

private theorem lemma92HashRoundCountRAM_round_loop {w : ℕ} (ω : ℕ → BitVec w) (d : ℕ) (hd : 2 ≤ d)
    (cap : 2*d < 2^w) (three : 6 < 2^w) (j : ℕ) (c : Config w) (pc : c.pc=15)
    (dim : (c.mem 0).toNat=d) (unit : c.mem 1=1) (divisor : (c.mem 5).toNat=3)
    (cnt : c.mem 6=BitVec.ofNat w j) :
    let y := run hashRoundCountCode ω c (6*roundsD d+2)
    y.pc=21 ∧ y.mem 6=BitVec.ofNat w (j+roundsD d) := by
  induction d using Nat.strong_induction_on generalizing j c with
  | h d ih =>
    by_cases base : d=2
    · have sign : (c.mem 0-c.mem 5).msb=true := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,base]; decide
      simp [base,roundsD_two,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,cnt]
    · have shrink : dNext d < d := by unfold dNext; omega
      have nextlo : 2 ≤ dNext d := by unfold dNext; omega
      have eqRound := roundsD_succ_step (show 2 < d by omega)
      have sign : (c.mem 0-c.mem 5).msb=false := by
        rw [signed_compare _ _ (by omega) (by omega),dim,divisor,decide_eq_false (by omega)]
      have quo : (c.mem 0/c.mem 5).toNat=d/3 := by rw [BitVec.toNat_udiv,dim,divisor]
      have red : (c.mem 0-(c.mem 0/c.mem 5)).toNat=dNext d := by
        rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,dim,quo]; omega),dim,quo]
        unfold dNext; omega
      let y := run hashRoundCountCode ω c 6
      have hstep : y.pc=15 ∧ (y.mem 0).toNat=dNext d ∧ y.mem 1=1 ∧
          (y.mem 5).toNat=3 ∧ y.mem 6=BitVec.ofNat w (j+1) := by
        simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,sign,red,unit,divisor,cnt,BitVec.ofNat_add]
      obtain ⟨pc',n',u',f',j'⟩ := hstep
      have finish := ih (dNext d) shrink nextlo (by omega) (j+1) y pc' n' u' f' j'
      dsimp only
      rw [show 6*roundsD d+2=6+(6*roundsD (dNext d)+2) by omega,run_add]
      exact ⟨finish.1,finish.2.trans (congrArg (BitVec.ofNat w) (by omega))⟩

theorem hash_round_count_machine {w L b : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=0) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, (run hashRoundCountCode ω c t).pc=21 ∧
      (run hashRoundCountCode ω c t).mem 6=BitVec.ofNat w (hashRounds L b) := by
  let a := run hashRoundCountCode ω c 4
  have setup : a.pc=4 ∧ (a.mem 0).toNat=L ∧ (a.mem 2).toNat=b ∧ a.mem 1=1 ∧
      a.mem 3=BitVec.ofNat w 2 ∧ a.mem 5=BitVec.ofNat w 3 ∧ a.mem 6=0 := by
    simp [a,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,pc,len,width]
    exact ⟨(BitVec.ofNat_add 1 1).symm,by rw [← BitVec.ofNat_add 1 1]; exact (BitVec.ofNat_add 2 1).symm⟩
  obtain ⟨ap,alen,awid,au,atwo,athree,az⟩ := setup
  have two : (a.mem 3).toNat=2 := by rw [atwo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have three : (a.mem 5).toNat=3 := by rw [athree,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  by_cases hl : L ≤ b
  · have sign : (a.mem 2-a.mem 0).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_false (by omega)]
    refine ⟨4+3,?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,az,hashRounds,hl]
  have sign : (a.mem 2-a.mem 0).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),awid,alen,decide_eq_true (by omega)]
  let y := run hashRoundCountCode ω a 2
  have prefixState : y.pc=7 ∧ (y.mem 0).toNat=L ∧ (y.mem 2).toNat=b ∧ y.mem 1=1 ∧
      (y.mem 3).toNat=2 ∧ (y.mem 5).toNat=3 ∧ y.mem 6=0 := by
    simp [y,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,ap,sign,alen,awid,au,two,three,az]
  obtain ⟨yp,ylen,ywid,yu,ytwo,ythree,yz⟩ := prefixState
  by_cases hb : b ≤ 3
  · have small : (y.mem 5-y.mem 2).msb=false := by
      rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_false (by omega)]
    refine ⟨4+(2+3),?_⟩
    rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
    rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
    simp [run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,small,yz,hashRounds,hb]
  have large : (y.mem 5-y.mem 2).msb=true := by
    rw [signed_compare _ _ (by omega) (by omega),ythree,ywid,decide_eq_true (by omega)]
  let z := run hashRoundCountCode ω y 2
  have dispatch : z.pc=10 ∧ (z.mem 0).toNat=L ∧ (z.mem 2).toNat=b ∧ z.mem 1=1 ∧
      (z.mem 3).toNat=2 ∧ (z.mem 5).toNat=3 ∧ z.mem 6=0 := by
    simp [z,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,yp,large,ylen,ywid,yu,ytwo,ythree,yz]
  obtain ⟨zp,zlen,zwid,zu,ztwo,zthree,zz⟩ := dispatch
  let q := z.mem 2/z.mem 3
  let k := q-z.mem 1
  let u := z.mem 0+k
  have one : (z.mem 1).toNat=1 := by
    rw [zu]; change 1 % 2^w=1; apply Nat.mod_eq_of_lt; omega
  have hq : q.toNat=b/2 := by dsimp only [q]; rw [BitVec.toNat_udiv,zwid,ztwo]
  have hk : k.toNat=b/2-1 := by
    dsimp only [k]
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hq,one]; omega),hq,one]
  have hu : u.toNat=L+(b/2-1) := by
    dsimp only [u]
    rw [BitVec.toNat_add,zlen,hk,Nat.mod_eq_of_lt (by omega)]
  have num : (u-z.mem 1).toNat=L+(b/2-1)-1 := by
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow,hu,one]; omega),hu,one]
  have blocks : ((u-z.mem 1)/k).toNat=hashBlocks L b := by
    rw [BitVec.toNat_udiv,num,hk]; rfl
  let v := run hashRoundCountCode ω z 5
  have vStart : v.pc=15 ∧ (v.mem 0).toNat=hashBlocks L b ∧ v.mem 1=1 ∧
      (v.mem 5).toNat=3 ∧ v.mem 6=0 := by
    dsimp [u,k,q] at blocks
    rw [zu] at blocks
    simp [v,run,Function.iterate_succ_apply',hashRoundCountCode,step,Config.assign,zp,zu,zthree,zz]
    simpa using blocks
  obtain ⟨vp,vD,vu,vthree,vz⟩ := vStart
  have blo := at_least_three_blocks (L:=L) (b:=b) (by omega) (by omega)
  have bound : hashBlocks L b ≤ L+(b/2-1)-1 := Nat.div_le_self _ _
  have finish := lemma92HashRoundCountRAM_round_loop ω (hashBlocks L b) (by omega) (by omega) (by omega) 0 v vp vD vu vthree vz
  refine ⟨4+(2+(2+(5+(6*roundsD (hashBlocks L b)+2)))),?_⟩
  rw [run_add, ←show a=run hashRoundCountCode ω c 4 from rfl]
  rw [run_add, ←show y=run hashRoundCountCode ω a 2 from rfl]
  rw [run_add, ←show z=run hashRoundCountCode ω y 2 from rfl]
  rw [run_add]
  exact ⟨finish.1,by simpa [hashRounds,hl,hb] using finish.2⟩

end ExactPatternStream.MachineProof
end

/- Stage.CounterSpace -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterSpace_clog_cost {r : ℕ} (hr : 2≤ r) :
    (Nat.clog 2 r+1:ℕ) ≤ 3 * Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h1 : 1≤ Real.logb 2 r := by
    simpa [Real.logb_self_eq_one h2] using
      Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤ r by exact_mod_cast hr)
  have hn : Nat.clog 2 r≤ Nat.log 2 r+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r).le
  have hc : (Nat.clog 2 r:ℝ)≤(Nat.log 2 r:ℝ)+1 := by exact_mod_cast hn
  have hl : (Nat.log 2 r:ℝ)≤ Real.logb 2 r := by simpa using Real.natLog_le_logb r 2
  push_cast
  linarith

theorem bit_bound {k r N : ℕ} (hk : 1≤ k) (hr : 2≤ r) (hN : 4≤ N) :
    (((Nat.clog 2 r+1)*slotBits k N:ℕ):ℝ) ≤
      12*((k:ℝ)+Real.logb 2 (Real.logb 2 N))*Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hlogN : 2≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc : Nat.clog 2 (Nat.log 2 N+1)≤ Nat.log 2 (Nat.log 2 N)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have hcast : (Nat.clog 2 (Nat.log 2 N+1):ℝ)≤(Nat.log 2 (Nat.log 2 N):ℝ)+1 := by exact_mod_cast hc
  have hinner : (Nat.log 2 N:ℝ)≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have houter : (Nat.log 2 (Nat.log 2 N):ℝ)≤ Real.logb 2 (Real.logb 2 N) := by
    calc
      _ ≤ Real.logb 2 (Nat.log 2 N:ℝ) := by simpa using Real.natLog_le_logb (Nat.log 2 N) 2
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0< Nat.log 2 N by omega)) hinner
  have houter0 : 0≤ Real.logb 2 (Real.logb 2 N) :=
    (show 0≤(Nat.log 2 (Nat.log 2 N):ℝ) by positivity).trans houter
  have hk' : (1:ℝ)≤ k := by exact_mod_cast hk
  have hs : (slotBits k N:ℝ)≤4*((k:ℝ)+Real.logb 2 (Real.logb 2 N)) := by
    unfold slotBits
    push_cast
    linarith
  have ht := lemma92CounterSpace_clog_cost hr
  rw [Nat.cast_mul]
  calc
    _ ≤ (3*Real.logb 2 r)*(4*((k:ℝ)+Real.logb 2 (Real.logb 2 N))) :=
      mul_le_mul ht hs (by positivity) (by linarith [show (0:ℝ)≤(Nat.clog 2 r+1:ℕ) by positivity])
    _ = _ := by ring

theorem counters : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  refine ⟨12,?_⟩
  intro k hk
  constructor
  · intro zs _ hv
    obtain ⟨h1,h2,h3⟩ := sum_spec k zs hv
    exact ⟨h1,h2,h3,sum_propagation k zs hv⟩
  · intro r N hr hN
    obtain ⟨ev,hbits,hrun⟩ := counter_reader k r N
    exact ⟨ev,hbits ▸ bit_bound hk hr hN,hrun⟩

end ExactPatternStream.CounterProof
end

/- Stage.WeightInvariant -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream

private theorem lemma92WeightInvariant_padding_ok (σ m d i w : ℕ) : Accurate σ m d (.padding i w) := by
  simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

private theorem lemma92WeightInvariant_base_ok (σ m : ℕ) (l : Leaf) (a : Bool) : Accurate σ m 0 (.base l a) := by
  cases l <;> simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val,
     Nat.one_lt_two_pow_iff]

private theorem lemma92WeightInvariant_expanded_ok {σ m d : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ)
    (h : ∀ z∈S, Accurate σ m d z) : ∀ z∈expand S ρ (.padding i w), Accurate σ m d z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact lemma92WeightInvariant_padding_ok ..

private theorem lemma92WeightInvariant_wt_append (x y : List Leaf) : wt (x++y)=wt x+wt y := by simp [wt]

private theorem lemma92WeightInvariant_wt_children (zs : List (Bool×ParseTree)) :
    wt (ParseTree.leavesChildren zs)=(zs.map (fun z => wt z.2.leaves)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z
    simp [ParseTree.leavesChildren,lemma92WeightInvariant_wt_append,ih]

private theorem lemma92WeightInvariant_parent_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i c : ℕ)
    (u v : Label) (G : List (Bool×ParseTree)) (hlen : G.length=c+2)
    (h : ∀ z∈G, Accurate σ m d z.2) :
    Accurate σ m (d+Nat.clog 2 (c+2)) (parentNode (seededF ω) i u v c G) := by
  let k := kCnt σ m
  let zs := G.map fun z => cntOf σ m z.2.label
  let xs := G.map fun z => (wt z.2.leaves:ℝ)
  have hz : zs.length=c+2 := by simpa [zs] using hlen
  have hcnt : ∀ z∈zs, IsCounter k z := by
    intro z hmem
    rcases List.mem_map.mp hmem with ⟨a,ha,rfl⟩
    exact (h a ha).1
  have hre : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp ((d:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) zs xs := by
    dsimp [zs,xs]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun a ha => (h a ha).2
  obtain ⟨_,h7⟩ := ExactPatternStream.CounterProof.counters
  obtain ⟨hnorm,_,_,hp⟩ := (h7 k hk).1 zs (by omega) hcnt
  have hs := hp xs ((d:ℝ)*(2:ℝ)⁻¹^k) hre
  have hwt : (wt (parentNode (seededF ω) i u v c G).leaves:ℝ)=xs.sum := by
    change (wt (ParseTree.leavesChildren G):ℝ)=_
    rw [lemma92WeightInvariant_wt_children]
    simp [xs,Function.comp_def]
  have hc : cntOf σ m (parentNode (seededF ω) i u v c G).label = sumK k zs := by
    simp [parentNode,seededF,ParseTree.label,cntOf,zs,k,List.map_map,Function.comp_def]
  unfold Accurate
  dsimp only
  rw [hc,hwt]
  refine ⟨hnorm,hs.1,?_⟩
  simpa only [hz,Nat.cast_add,add_mul] using hs.2

theorem parents_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i w : ℕ) (u : Label)
    (c : ℕ) (v : Label) (S : List ParseTree) (A : List Bool) (h : ∀ z∈S, Accurate σ m d z) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1, Accurate σ m (d+Nat.clog 2 (c+2)) z := by
  let ls := labels S
  let H := expand S (padRho ls A u c v) (.padding i w)
  let Z := (pad ls A u c v (.marker i)).2.zip H
  let g := c+2
  intro z hz
  change z∈(List.range (Z.length/g)).map (fun j =>
    parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hj
  have hspan : (j+1)*g≤ Z.length :=
    (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  apply lemma92WeightInvariant_parent_ok ω hk
  · simp only [slice,List.length_take,List.length_drop]
    dsimp [g] at *
    rw [Nat.add_mul,one_mul] at *
    omega
  · intro y hy
    have hz := List.mem_of_mem_drop (List.mem_of_mem_take hy)
    have hh : y.2∈H := by
      exact (List.of_mem_zip hz).2
    exact lemma92WeightInvariant_expanded_ok S _ i w h _ hh

theorem levels_accurate {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (fuel i w d : ℕ)
    (P : List ParseTree) (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ z∈P, Accurate σ m d z) (ht : ∀ z∈T, Accurate σ m d z) :
    let B := buildFrom (seededF ω) fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (∀ z∈(lvl B j).P, Accurate σ m (d+cost B j) z) ∧
      ∀ z∈(lvl B j).T, Accurate σ m (d+cost B j) z := by
  dsimp only
  induction fuel generalizing i w d P AP T AT RP RT sP sT with
  | zero =>
    intro j hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    simpa [buildFrom,lvl,lastLevel,cost_zero] using And.intro hp ht
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      cases j with
      | zero => simpa [cost_zero,lvl,List.getD] using And.intro hp ht
      | succ j =>
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
        have hh := ih _ _ _ _ _ _ _ _ _ _ _ (parents_ok ω hk d i w _ _ _ P AP hp)
          (parents_ok ω hk d i w _ _ _ T AT ht) j hj
        simpa only [cost_tail,← Nat.add_assoc,lvl,List.getD,List.getElem?_cons_succ] using hh

theorem initial_ok (σ m : ℕ) (P T : List ℕ) :
    (∀ z∈(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)), Accurate σ m 0 z) ∧
    ∀ z∈T.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
  have h (S : List ℕ) : ∀ z∈S.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact lemma92WeightInvariant_base_ok ..
  refine ⟨?_,h T⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact lemma92WeightInvariant_base_ok ..
  · exact h P z hz

end ExactPatternStream.WeightProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

end ExactPatternStream.SoundProof
end

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤ g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤ r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤ S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤ S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤ Z.length := by simpa [←hz] using hmax
  have qpos : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k< g := (List.length_take_le ..).trans_lt' hk
    have hks : k< S.length := hkg.trans_le hg
    have hkh : k< H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [lemma92FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

theorem level_width_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) j).w≤2^bigL σ P.length := by
  let B:=seededBuild P T ω
  have bound (r : ℕ) (hr : r≤ topIndex B) : (lvl B r).w≤2^WeightProof.cost B r := by
    induction r with
    | zero =>
      rw [WeightProof.cost_zero,pow_zero]
      dsimp [B,seededBuild,build]; rw [buildFrom]; dsimp only
      split_ifs <;> exact le_rfl
    | succ r ih =>
      have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) r (show r< topIndex B by omega)
      have wnext : (lvl B (r+1)).w=(lvl B r).w*(lvl B r).g :=(parent_facts _ _ _ adj).width
      rw [wnext,WeightProof.cost,Finset.sum_range_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_pow_clog (by decide) _)
  exact (bound j hj).trans (Nat.pow_le_pow_right (by decide) (WeightProof.cost_bound P T ω hm hj))

theorem rounds_le_blocks {d : ℕ} (hd : 2≤ d) : roundsD d≤ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d=2
    · subst d
      exact (Nat.sInf_le (show (0:ℕ)∈{t | dNext^[t] 2=2} from rfl)).trans (by decide)
    have small : dNext d< d := by unfold dNext; omega
    have two : 2≤ dNext d := by unfold dNext; omega
    have hit:=HashProof.rounds_reach _ two
    have mem : roundsD (dNext d)+1∈{t | dNext^[t] d=2} := by
      change dNext^[roundsD (dNext d)+1] d=2; rwa [Function.iterate_succ_apply]
    exact (Nat.sInf_le mem).trans (by have:=ih _ small two; omega)

theorem hashRounds_le_length (L b : ℕ) : hashRounds L b≤ L := by
  unfold hashRounds
  split_ifs with h
  · omega
  · have hL : b< L := by omega
    have hb : 4≤ b := by omega
    have hr:=rounds_le_blocks (d:=hashBlocks L b) (by have:=HashProof.at_least_three_blocks hL hb; omega)
    apply hr.trans
    let w:=hashQ b-1
    have hw : 1≤ w := by dsimp [w,hashQ]; omega
    change (L+w-1)/w≤ L
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have hh:=Nat.le_mul_of_pos_right L hw
    rw [Nat.succ_mul]; omega

theorem seed_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) {i : ℕ}
    (hi : i< topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) i
    L.i< P.length+2 ∧ hashRounds (L.g*levelBits σ P.length L.i) (hashB σ P.length)≤ blockLen σ P.length := by
  let L:=lvl (seededBuild P T ω) i
  have dim:=dimensions (seededF ω) (rawStr P) (rawStr T) i hi.le
  have hg:=(adjacent (seededF ω) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have hs : L.g≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have hbits : levelBits σ P.length L.i≤ Nat.clog 2 (σ+2)+hashB σ P.length+bCnt σ P.length+2 := by
    unfold levelBits; split <;> omega
  refine ⟨?_,(hashRounds_le_length _ _).trans (Nat.mul_le_mul (show L.g≤ P.length+3 by omega) hbits)⟩
  change L.i< P.length+2
  rw [show L.i=i from dim.1]
  simpa [rawStr] using hi.trans_le dim.2.1

end ExactPatternStream.SoundProof
end

/- Stage.HashRoundCountPlaced -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92HashRoundCountPlaced_hash_count_frame {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    let d := run hashRoundCountCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → d.mem i=c.mem i) := by
  have one (z : Config w) : let a := step hashRoundCountCode ω z
      a.input=z.input ∧ a.output=z.output ∧ a.coinPos=z.coinPos ∧
      ∀ i, 7 ≤ i → a.mem i=z.mem i := by
    cases h : hashRoundCountCode[z.pc]? with
    | none => simp [step,h]
    | some ins =>
      have hx := List.mem_of_getElem? h
      simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,h,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨a,b,e,f⟩ := one (run hashRoundCountCode ω c t)
    rw [run_succ]
    exact ⟨a.trans ih.1,b.trans ih.2.1,e.trans ih.2.2.1,fun i h => (f i h).trans (ih.2.2.2 i h)⟩

private theorem lemma92HashRoundCountPlaced_hash_count_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run hashRoundCountCode ω c t).written ⊆ c.written∪Finset.range 7 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [hashRoundCountCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

theorem inline_hash_round_count {Q : Program} {entry w L b : ℕ}
    (code : AtBoundary Q hashRoundCountCode entry 21) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (len : (c.mem 0).toNat=L) (width : (c.mem 2).toNat=b)
    (room : 2*(L+b+4) < 2^w) :
    ∃ t, let z := run Q ω c t
      z.pc=entry+21 ∧ (z.mem 6).toNat=hashRounds L b ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ i, 7 ≤ i → z.mem i=c.mem i) ∧
      ∀ j ≤ t,(run Q ω c j).written ⊆ c.written∪Finset.range 7 := by
  let a := {c with pc:=0}
  have start : atBase entry a=c := by cases c; simp_all [a,atBase]
  obtain ⟨t,loc,count⟩ := hash_round_count_machine ω a rfl len width room
  let y := run hashRoundCountCode ω a t
  obtain ⟨s,finish,trace⟩ := inline_to_halt code (by decide) (by decide) ω a y ⟨t,rfl⟩ loc
  rw [start] at finish trace
  obtain ⟨input,output,cursor,frame⟩ := lemma92HashRoundCountPlaced_hash_count_frame ω a t
  have bound := SoundProof.hashRounds_le_length L b
  have small : (y.mem 6).toNat=hashRounds L b := by
    change ((run hashRoundCountCode ω a t).mem 6).toNat=_
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨s,?_⟩
  dsimp only
  rw [finish]
  refine ⟨congrArg (entry+·) loc,small,input,output,cursor,frame,?_⟩
  intro j hj
  rw [trace j hj]
  exact lemma92HashRoundCountPlaced_hash_count_writes ω a j

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionScannedCallback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_callback_append (pre post : Program) :
    ScannedCallbackAt (pre++scannedCallbackCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:Program:=[.bor 37 56 56]
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedCallbackCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c) g post 0 (by decide)
    rw [atC,Nat.add_zero] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedScanned -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_learned_append (pre post : Program) :
    ScannedLearnedAt (pre++scannedLearnedCode pre.length++post) pre.length := by
  let a:=scannedCallbackCode pre.length
  let b:=scannedReplayArgs.map Assignment.instr
  let c:=learnedRecordGroupCode (pre.length+69)
  have al : a.length=66 := rfl
  have bl : b.length=3 := rfl
  constructor
  · simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using scanned_callback_append pre (b++c++post)
  · intro j hj
    have eq:=inline_append (pre++a) b (c++post) j (bl ▸ hj)
    rw [List.length_append,al] at eq
    simpa only [a,b,c,scannedLearnedCode,List.getElem?_map,List.append_assoc] using eq
  · have eq:=learned_record_group_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl,Nat.add_assoc] at eq
    simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using eq

end ExactPatternStream.HashProof
end

/- Stage.OnlineReportPattern -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

private theorem lemma92OnlineReportPattern_fixed_stays (g u v : Label) (c : ℕ) (tail : List Label) :
    tail.foldl probeRead (.fixed g u c v)=.fixed g u c v := by
  induction tail with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportPattern_count_copies (g u : Label) (n c : ℕ) :
    (List.replicate n u).foldl probeRead (.counting g u c)=.counting g u (c+n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,probeRead,ih,Nat.add_comm,Nat.add_left_comm]

theorem probe_run (g u : Label) (c : ℕ) (pos : 0< c) :
    ([g]++List.replicate c u).foldl probeRead .first=.counting g u c := by
  cases c with
  | zero => omega
  | succ n =>
    simp [List.replicate_succ,probeRead,lemma92OnlineReportPattern_count_copies,Nat.add_comm]

theorem probe_group (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v) (tail : List Label) :
    (([g]++List.replicate c u)++v::tail).foldl probeRead .first=.fixed g u c v := by
  rw [List.foldl_append,probe_run _ _ _ pos]
  simp [probeRead,Ne.symm diff,lemma92OnlineReportPattern_fixed_stays]

theorem probe_nonfinal (s : List Label) (h₁ : s.length≠1)
    (h₂ : runLength s (s.getD 1 default)≠s.length-1) :
    let g:=s.getD 0 default; let u:=s.getD 1 default; let c:=runLength s u
    let v:=s.getD (c+1) default
    s.take (c+2)=([g]++List.replicate c u)++[v] ∧
    s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v) := by
  let g:=s.getD 0 default
  let u:=s.getD 1 default
  let c:=runLength s u
  let v:=s.getD (c+1) default
  obtain ⟨pos,span,diff⟩ := ResidualProof.trigger_parameters s h₁ h₂
  change 1≤ c at pos
  change c+2 ≤ s.length at span
  change u≠v at diff
  have word := run_word s u c rfl span
  have head : s.take 1=[g] := by
    cases s with
    | nil => simp at span
    | cons x xs => rfl
  have pre : s.take (c+2)=([g]++List.replicate c u)++[v] := by
    calc
      _ = s.take 1 ++ slice s 1 (c+2) := by
        simpa [slice,show c+2-1=c+1 by omega,show 1+(c+1)=c+2 by omega] using
          (List.take_add (l:=s) (i:=1) (j:=c+1))
      _ = _ := by rw [head,word]; simp [v]
  change _ ∧ s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v)
  refine ⟨pre,?_,?_⟩
  · conv_lhs => rw [←List.take_append_drop (c+2) s,pre]
    simpa only [List.append_assoc,List.singleton_append] using probe_group g u v c pos diff (s.drop (c+2))
  · rw [pre,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,triggerRead,if_neg (Ne.symm diff)]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportFirst -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof SoundProof ResidualProof

theorem first_parent_hash (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (i w c : ℕ) (hne : u≠v) (fit : c+2≤ S.length)
    (fix : padRho (labels S) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S A
    let r:=F i u v c ((labels S).take (c+2))
    G.2.2.2.2.1.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) := by
  let g:=c+2
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let r:=padRho (labels S) A u c v
  change g≤ S.length at fit
  have strict : StrictMono r := rho_strict ..
  have size : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have nodes : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  change r g=g at fix
  have wide := strict.monotone fit
  rw [fix,←size] at wide
  have zlen : g≤ Z.length := by simpa [←nodes] using wide
  have full : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using zlen)
  have inherited : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left wide,Nat.min_eq_left fit])
    intro k bound _
    have kg : k< g := (List.length_take_le ..).trans_lt' bound
    have ks := kg.trans_le fit
    have kh := kg.trans_le wide
    have e:=expand_eq S r (.padding i w) strict ks
    have gap:=strict.add_le_nat (g-k) k
    rw [Nat.sub_add_cancel kg.le,fix] at gap
    have lower : k≤ r k := strict.le_apply
    rw [show r k=k by omega] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ks,List.getElem?_eq_getElem kh] using e
  have labels_eq : (Z.take g).map (fun z => z.2.label)=(labels S).take g := by
    calc
      _ = ((Z.map Prod.snd).take g).map ParseTree.label := by simp [List.map_map,Function.comp_def]
      _ = _ := by rw [nodes,inherited]; simp [labels]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.label)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using full),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero]
  exact congrArg (fun xs => let z:=F i u v c xs; some (Label.node z.1 z.2.1 z.2.2)) labels_eq

theorem probe_terminal (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B); let s:=labels L.P
    s.foldl probeRead .first =
      if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
      else .counting (s.getD 0 default) (terminalSymbol L) L.c := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  let s:=labels L.P
  have word : slice s 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := top_run_word F P T
  have size : L.c=s.length-1 := by
    have hr : L.c=L.mi := terminal_run F P T
    simpa only [s,labels,List.length_map,Level.mi] using hr
  change s.foldl probeRead .first=if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
    else .counting (s.getD 0 default) (terminalSymbol L) L.c
  cases h : s with
  | nil => simp
  | cons g xs =>
    have len : L.c=xs.length := by simpa [h] using size
    have rest : xs=List.replicate L.c (terminalSymbol L) := by
      simpa [h,slice,len] using word
    by_cases empty : L.c=0
    · have xsNil : xs=[] := List.length_eq_zero_iff.mp (len.symm.trans empty)
      subst xs
      simp [empty,probeRead,s,List.getD_eq_getElem?_getD]
    · have hh := probe_run g (terminalSymbol L) L.c (by omega)
      have eqn : g::xs=[g]++List.replicate L.c (terminalSymbol L) := by rw [rest]; rfl
      simp only [List.cons_ne_nil,if_false,if_neg empty]
      change (g::xs).foldl probeRead .first=.counting g (terminalSymbol L) L.c
      rw [eqn]
      exact hh

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTraining -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportTraining_probes_from (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sp st : List ParseTree) :
    let B:=buildFrom F fuel i w P A T C RP RT sp st
    ∀ j< topIndex B, Discovered (lvl B j) := by
  dsimp only
  induction fuel generalizing i w P A T C RP RT sp st with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      let v:=s.getD (c+1) default; let g:=s.getD 0 default
      obtain ⟨pos,_,diff⟩:=trigger_parameters (labels P) hl hs
      obtain ⟨pre,fixed,reg⟩:=probe_nonfinal (labels P) hl hs
      intro j h; cases j with
      | zero =>
        change 0< c ∧ s.take (c+2)=_ ∧ (s.take (c+2)).foldl probeRead .first=_ ∧ _ ∧ _
        refine ⟨pos,pre,?_,fixed,reg⟩
        rw [pre]
        exact probe_group g u v c pos diff []
      | succ j =>
        apply ih
        simp [topIndex] at h ⊢
        omega

theorem discovered_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Discovered (lvl (build F P T) j) := lemma92OnlineReportTraining_probes_from F _ _ _ _ _ _ _ _ _ _ _ j hj

theorem promotion_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
    let g:=(labels L.P).getD 0 default
    let z:=F L.i L.u L.v L.c (([g]++List.replicate L.c L.u)++[L.v])
    Discovered L ∧ D.P.head?.map ParseTree.label=some (.node z.1 z.2.1 z.2.2) ∧
      D.P.head?.map ParseTree.leaves=some (leavesOf (L.P.take L.g)) := by
  let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
  have h : Adjacent F L D := adjacent F P T j hj
  have probe : Discovered L := discovered_at_level F P T j hj
  have hash:=first_parent_hash F L.P L.AP L.u L.v L.i L.w L.c h.distinct h.span h.first
  have leaves:=first_payload F L.P L.AP L.i L.w L.c L.u L.v h.distinct h.span h.first
  refine ⟨probe,?_,?_⟩
  · rw [h.next.pat]
    let mk (xs : List Label) := let z:=F L.i L.u L.v L.c xs; some (Label.node z.1 z.2.1 z.2.2)
    exact hash.trans (congrArg mk probe.2.1)
  · rw [h.next.pat]; exact leaves

private theorem lemma92OnlineReportTraining_spelled_append (xs ys : List (Option LeafItem)) :
    spelled (xs++ys)=spelled xs++spelled ys := by simp [spelled]

private theorem lemma92OnlineReportTraining_spell_nodes (ts : List ParseTree) : spelled (completionsOf ts)=leavesOf ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change spelled (((nodeItems t).map some++[none])++completionsOf ts)=_
    rw [lemma92OnlineReportTraining_spelled_append,ih]
    simp [spelled,expand_nodeItems,leavesOf]

private theorem lemma92OnlineReportTraining_prefix_tail_nodes {t : ParseTree} (ts : List ParseTree) (g : ℕ) (hg : 0< g) (ht : t∈ts.head?) :
    t.leaves ++ leavesOf ((ts.take g).drop 1)=leavesOf (ts.take g) := by
  cases ts with
  | nil => simp at ht
  | cons x xs =>
    have e : x=t := Option.some.inj ht
    subst x; cases g with
    | zero => omega
    | succ g => rfl

theorem training_prefix_spells (F : GroupHash) (P T : List ℕ) (j : ℕ)
    (hj : j≤ topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j
    L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) := by
  let B:=build F P T
  change j≤ topIndex B at hj
  change (lvl B j).P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j))
  induction j with
  | zero =>
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> rfl
  | succ j ih =>
    have smaller : j< topIndex B := by omega
    obtain ⟨_,_,head⟩:=promotion_at_level F P T j smaller
    have old:=ih smaller.le
    let L:=lvl B j
    change L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) at old
    change (lvl B (j+1)).P.head?.map ParseTree.leaves=some _ 
    rw [head]
    have len : 0< L.g := by simp [Level.g]
    cases e : L.P.head? with
    | none => simp [e] at old
    | some t =>
      have v : t.leaves=[Leaf.guard]++spelled (trainingPrefix B j) := by simpa [e] using old
      have join:=lemma92OnlineReportTraining_prefix_tail_nodes L.P L.g len (show t∈L.P.head? from e)
      rw [v] at join
      simp only [trainingPrefix,lemma92OnlineReportTraining_spelled_append,promotionPhase,lemma92OnlineReportTraining_spell_nodes]
      change some (leavesOf (L.P.take L.g))=some ([Leaf.guard]++(spelled (trainingPrefix B j)++
        (leavesOf ((L.P.take L.g).drop 1)++[])))
      simp only [List.append_nil,←List.append_assoc]
      exact congrArg some join.symm

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportLearn -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportLearn_fixed_absorbs (q : Probe) (xs : List Label) (h : q.locked=true) :
    xs.foldl probeRead q=q := by
  cases q <;> simp [Probe.locked] at h
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportLearn_scan_prefix {Item : Type*} (q : Probe) (pre rest : List (LevelEvent Item Label))
    (waiting : ((pre.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q (pre++rest)=discoverEvents ((pre.filterMap LevelEvent.done?).foldl probeRead q) rest := by
  induction pre generalizing q with
  | nil => rfl
  | cons e pre ih =>
    cases e with
    | leaf x => simpa [discoverEvents,LevelEvent.done?] using ih q waiting
    | done x =>
      have no : (probeRead q x).locked=false := by
        by_contra! hk
        have locked : (probeRead q x).locked=true := by cases h : (probeRead q x).locked <;> simp_all
        change ((pre.filterMap LevelEvent.done?).foldl probeRead (probeRead q x)).locked=false at waiting
        rw [lemma92OnlineReportLearn_fixed_absorbs _ _ locked,locked] at waiting
        contradiction
      simpa [discoverEvents,LevelEvent.done?,no] using ih (probeRead q x) waiting

theorem discover_unlocked {Item : Type*} (q : Probe) (es : List (LevelEvent Item Label))
    (h : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q es=(((es.filterMap LevelEvent.done?).foldl probeRead q),none) := by
  simpa [discoverEvents] using lemma92OnlineReportLearn_scan_prefix q es [] h

private theorem lemma92OnlineReportLearn_frame_done {Item : Type*} (frames : List (TraceNode Item Label)) :
    (frames.flatMap nodeEvents).filterMap LevelEvent.done?=frames.map Prod.snd := by
  induction frames with
  | nil => rfl
  | cons n ns ih => simp [nodeEvents,LevelEvent.done?,ih]

theorem skip_items {Item : Type*} (q : Probe) (items : List Item) (rest : List (LevelEvent Item Label)) :
    discoverEvents q (items.map LevelEvent.leaf++rest)=discoverEvents q rest := by
  induction items with | nil => rfl | cons x xs ih => simpa [discoverEvents] using ih

theorem discover_first_group {Item : Type*} (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v)
    (pre : List (TraceNode Item Label)) (lastItems : List Item) (rest : List (LevelEvent Item Label))
    (word : pre.map Prod.snd=[g]++List.replicate c u) :
    discoverEvents .first (pre.flatMap nodeEvents++(lastItems.map LevelEvent.leaf++(.done v::rest))) =
      (.fixed g u c v,some rest) := by
  have state : ((pre.flatMap nodeEvents).filterMap LevelEvent.done?).foldl probeRead .first=.counting g u c := by
    rw [lemma92OnlineReportLearn_frame_done,word,probe_run g u c pos]
  rw [lemma92OnlineReportLearn_scan_prefix _ _ _ (by rw [state]; rfl),state,skip_items]
  simp [discoverEvents,probeRead,Ne.symm diff,Probe.locked]

private theorem lemma92OnlineReportLearn_trace_cut {Item : Type*} (nodes : List (TraceNode Item Label)) (tail : List Item)
    (j : ℕ) (hj : j< nodes.length) :
    levelTrace nodes tail=(nodes.take j).flatMap nodeEvents ++
      (nodes[j].1.map LevelEvent.leaf ++ .done nodes[j].2 :: levelTrace (nodes.drop (j+1)) tail) := by
  have split : nodes=(nodes.take j)++nodes[j]::nodes.drop (j+1) := by
    rw [List.getElem_cons_drop,List.take_append_drop]
  calc
    _ = levelTrace ((nodes.take j)++nodes[j]::nodes.drop (j+1)) tail := congrArg (fun ns=> levelTrace ns tail) split
    _ = _ := by simp only [levelTrace,List.flatMap_append,List.flatMap_cons,nodeEvents,List.append_assoc,
      List.nil_append,List.cons_append]

theorem discover_reachable (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let s:=labels L.P
    let frames:=L.P.map (fun t=>(nodeItems t,t.label))
    let tail:=L.stackP.flatMap nodeItems
    discoverEvents .first (levelTrace frames tail) =
      (.fixed (s.getD 0 default) L.u L.c L.v,some (levelTrace (frames.drop L.g) tail)) := by
  let B:=build F P T; let L:=lvl B j; let s:=labels L.P
  let fs:=L.P.map (fun t=>(nodeItems t,t.label))
  let tail:=L.stackP.flatMap nodeItems; let k:=L.c+1; let g:=s.getD 0 default
  have probe : Discovered L:=discovered_at_level F P T j hj
  have pos : 0< L.c:=probe.1
  have pre : s.take (k+1)=([g]++List.replicate L.c L.u)++[L.v] := probe.2.1
  have adj : Adjacent F L (lvl B (j+1)):=adjacent F P T j hj
  have fit : k< fs.length := by
    have span : L.c+2≤ L.P.length:=adj.span
    simp only [fs,List.length_map,k]; omega
  have mapEq : fs.map Prod.snd=s := by simp [fs,s,labels,List.map_map,Function.comp_def]
  have split : (fs.take (k+1)).map Prod.snd=(fs.take k).map Prod.snd++[fs[k].2] := by
    rw [List.take_succ_eq_append_getElem fit,List.map_append,List.map_singleton]
  rw [List.map_take,mapEq,pre] at split
  have last : L.v=fs[k].2 := by
    have e:=congrArg List.getLast? split
    simp only [List.getLast?_concat] at e
    exact Option.some.inj e
  have pref : (fs.take k).map Prod.snd=[g]++List.replicate L.c L.u := by
    rw [last] at split
    exact (List.append_cancel_right split).symm
  change discoverEvents .first (levelTrace fs tail)=(_,some (levelTrace (fs.drop (k+1)) tail))
  rw [lemma92OnlineReportLearn_trace_cut fs tail k fit,←last]
  exact discover_first_group g L.u L.v L.c pos adj.distinct _ _ _ pref

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportDigest -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem discoverDigest_probe {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) :
    ((discoverDigest a q d es).1.1,(discoverDigest a q d es).2)=discoverEvents q es := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _
    | done x =>
      simp only [discoverDigest,discoverEvents]
      split <;> simp_all

theorem discoverDigest_cleared {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es rest : List (LevelEvent LeafItem Label)) (h : (discoverDigest a q d es).2=some rest) :
    (discoverDigest a q d es).1.2=(0,0) := by
  induction es generalizing q d with
  | nil => contradiction
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest] at h ⊢
      split at * <;> simp_all

theorem discoverDigest_end {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) (h : (discoverDigest a q d es).2=none) :
    (discoverDigest a q d es).1 =
      ((es.filterMap LevelEvent.done?).foldl probeRead q,
       (es.map LevelEvent.leaf?).foldl (patternStep a) d) := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest] at h ⊢
      split at * <;> simp_all [LevelEvent.leaf?,patternStep]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlinePadTrace -/
section
namespace ExactPatternStream.ImplementationProof

variable {L α : Type*}

@[simp] theorem trace_completions (nodes : List (TraceNode L α)) (trailing : List L) :
    (levelTrace nodes trailing).filterMap LevelEvent.done?=nodes.map Prod.snd := by
  have onlyLeaves (ys : List L) : (ys.map (LevelEvent.leaf (α:=α))).filterMap LevelEvent.done?=[] := by
    induction ys <;> simp [*]
  induction nodes with
  | nil => simp [levelTrace,onlyLeaves]
  | cons n ns ih =>
    have e : (nodeEvents n).filterMap LevelEvent.done?=[n.2] := by
      simp [nodeEvents,onlyLeaves,List.filterMap_append]
    simpa [levelTrace,List.append_assoc,List.filterMap_append,e] using congrArg (n.2 :: ·) ih

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternTerminal -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

private theorem lemma92OnlinePatternTerminal_trace_options (ts : List ParseTree) (xs : List LeafItem) :
    (levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs).map LevelEvent.leaf? =
      completionsOf ts ++ xs.map some := by
  induction ts with
  | nil => simp [levelTrace,completionsOf,LevelEvent.leaf?,List.map_map,Function.comp_def]
  | cons t ts ih =>
    have e : levelTrace ((t::ts).map (fun t=>(nodeItems t,t.label))) xs=
        nodeEvents (nodeItems t,t.label)++levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs := by
      simp [levelTrace,List.append_assoc]
    rw [e,List.map_append,ih]
    simp [completionsOf,nodeEvents,LevelEvent.leaf?,List.map_map,Function.comp_def,List.append_assoc]

private theorem lemma92OnlinePatternTerminal_tail_residual {p : ℕ} (a : ZMod p) (L : Level) (head : ParseTree)
    (xs : List ParseTree) (hn : L.P=head::xs) :
    ((patternTail L).map LevelEvent.leaf?).foldl (patternStep a) (0,0)=fR a L.Res := by
  have full:=patternEvents_correct a L
  rw [patternTail,lemma92OnlinePatternTerminal_trace_options]
  rw [patternEvents,hn] at full
  simpa [hn,completionsOf,patternStep] using full

theorem discover_terminal {p : ℕ} (a : ZMod p) (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    let out:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    out.2=none ∧ out.1.2=fR a L.Res ∧
      out.1.1=(if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
  let B:=build F P T; let L:=lvl B (topIndex B)
  have hh:=training_prefix_spells F P T (topIndex B) le_rfl
  have non : L.P≠[] := by
    intro e
    change L.P.head?.map ParseTree.leaves=_ at hh
    simp [e] at hh
  obtain ⟨t,ts,e⟩:=List.exists_cons_of_ne_nil non
  let es:=patternTail L; let q:=Probe.symbol (patternHead L)
  have pc:=probe_terminal F P T
  have hhead : patternHead L=t.label := by simp [patternHead,labels,e,List.getD_eq_getElem?_getD]
  have fc : (es.filterMap LevelEvent.done?).foldl probeRead q=
      (if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
    change (labels L.P).foldl probeRead .first=_ at pc
    rw [show labels L.P=t.label::labels ts by simp [e,labels]] at pc
    simp only [List.cons_ne_nil,if_false,List.foldl_cons,probeRead] at pc
    change ((levelTrace _ _).filterMap LevelEvent.done?).foldl probeRead q=_
    rw [trace_completions]
    simpa [q,hhead,e,labels,List.map_map,Function.comp_def,List.getD_eq_getElem?_getD] using pc
  have unlocked : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false := by
    rw [fc]; split <;> rfl
  have done:=discoverDigest_probe a q (0,0) es
  rw [discover_unlocked q es unlocked] at done
  have no:=congrArg Prod.snd done
  have fin:=discoverDigest_end a q (0,0) es no
  exact ⟨no,(congrArg Prod.snd fin).trans (lemma92OnlinePatternTerminal_tail_residual a L t ts e),(congrArg Prod.fst fin).trans fc⟩

end ExactPatternStream.OnlineReport
end

/- Stage.SeedFirstCopyArgs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof CounterProof

theorem retained_length_from_cursor {g start address unused D : ℕ} (pos : start≤ address)
    (free : unused≤ g) (eq : g*address+(g-unused)=g*start+D) :
    g*(address-start)+(g-unused)=D := by
  have add : address=start+(address-start) := by omega
  conv at eq => lhs; rw [add,Nat.mul_add]
  omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstAddressBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem first_record_address_bounds {k n m σ j w : ℕ} (hm : 1≤ m) (mn : m≤ n) (npos : 3≤ n)
    (alph : 1≤ σ) (alphabet : σ≤ n^k) (trigger : j≤ m)
    (word : (2048*(k+1))*ell n≤ w) :
    0< w ∧ 544<2^w ∧ 2≤ m+σ ∧ 4*(m+σ)<2^w ∧ 4*(j+2)<2^w ∧
    512+68*(8*Nat.clog 2 (m+σ))+1<2^w ∧ 2*Nat.clog 2 (j+2)+1<2^w := by
  let e:=ell n
  let a:=(k+1)*e
  have ep : 1≤ e := le_max_left _ _
  have ea : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have spacious : 2048*a≤ w := by simpa only [a,e,Nat.mul_assoc] using word
  have nBound : n+1≤2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have mBound : m≤2^a := (mn.trans (by omega : n≤2^e)).trans (Nat.pow_le_pow_right (by decide) ea)
  have σBound : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have b4 : 16*(2^a)≤2^w := calc
    _ = 2^(a+4) := by rw [pow_add];omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have powPos : 0<2^a := Nat.two_pow_pos _
  have mlog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have jlog : Nat.clog 2 (j+2)≤ a+2 := Nat.clog_le_of_le_pow (by rw [pow_add];omega)
  have wlt : w<2^w := Nat.lt_two_pow_self
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProbeCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92ProbeCircuit_probe_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval probeOps m
    let eq:=eqWord (m 0) (m 1)
    z 10=m 3*(1-eq) ∧ z 1=m 1+(1-m 3)*(m 0-m 1) ∧ z 2=1+m 3*(m 2+eq-1) ∧ z 3=1 := by
  let eq := m 8 - ((m 0 ^^^ m 1)/(m 0 ^^^ m 1))
  have h10 : regEval probeOps m 10 = m 3*(m 8-eq) := rfl
  have h1 : regEval probeOps m 1 = m 1+(m 8-m 3)*(m 0-m 1) := rfl
  have h2 : regEval probeOps m 2 = m 8+m 3*(m 2+eq-m 8) := rfl
  have h3 : regEval probeOps m 3 = 1 := rfl
  simpa only [eq,one,eqWord] using And.intro h10 (And.intro h1 (And.intro h2 h3))

theorem probe_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (code : ∀ i< probeOps.length,Q[z.pc+i]?=probeOps[i]?.map Assignment.instr)
    (enc : Label→BitVec w) (head u a : Label) (n : ℕ) (counting : Bool)
    (incoming : z.mem 0=enc a)
    (runSymbol : counting=true → z.mem 1=enc u) (cmp : counting=true → (enc a=enc u ↔ a=u))
    (count : counting=true → z.mem 2=BitVec.ofNat w n)
    (flag : z.mem 3=bitWord w counting) (one : z.mem 8=1) :
    let d:=run Q ω z probeOps.length
    let q:=if counting then Probe.counting head u n else .symbol head
    d.pc=z.pc+probeOps.length ∧ d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      d.written=z.written∪regCells probeOps ∧ d.mem 3=1 ∧
      match probeRead q a with
      | .counting _ s k => d.mem 10=0 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k
      | .fixed _ s k v => d.mem 10=1 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k ∧ z.mem 0=enc v
      | _ => False := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω probeOps z code
  obtain ⟨prom,sym,num,on⟩:=lemma92ProbeCircuit_probe_eval z.mem one
  dsimp only at prom sym num on ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem];exact on,?_⟩
  rw [mem]
  have restore (x y : BitVec w) : y + (x-y) = x := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases counting with
  | false => simp [probeRead,prom,sym,num,incoming,flag,bitWord,restore]
  | true =>
    by_cases e : a=u <;>
      simp [probeRead,e,prom,sym,num,eqWord_correct,incoming,runSymbol rfl,cmp rfl,
        flag,bitWord,count rfl,BitVec.ofNat_add,restore] <;>
      exact BitVec.add_comm _ _

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_done_charge :
    regCells trainingDoneOps = ({1, 2, 3, 4, 5, 9, 10, 11, 12} : Finset ℕ) := by decide

private theorem lemma92TrainingProbeRAM_circuit_keep {w : ℕ} (ops : List Assignment) (m : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops m i = m i := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    have avoid : i ≠ op.dst ∧ i ∉ regCells ops := by
      simpa [regCells] using outside
    change regEval ops (op.apply m) i = m i
    rw [ih _ avoid.2]
    simp [Assignment.apply, avoid.1]

theorem training_done_inline {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (digest : ℕ × ZMod p) (oldLocked : Bool)
    (enc : Label → BitVec w) (head u incomingLabel : Label) (count : ℕ) (counting : Bool)
    (code : ∀ j < trainingDoneOps.length,
      Q[z.pc + j]? = trainingDoneOps[j]?.map Assignment.instr)
    (incoming : z.mem 0 = enc incomingLabel)
    (runSymbol : counting = true → z.mem 1 = enc u)
    (cmp : counting = true → (enc incomingLabel = enc u ↔ incomingLabel = u))
    (num : counting = true → z.mem 2 = BitVec.ofNat w count) (flag : z.mem 3 = bitWord w counting)
    (savedHead : z.mem 6 = enc head) (one : z.mem 8 = 1) :
    let d := run Q coins z trainingDoneOps.length
    let q := if counting then Probe.counting head u count else .symbol head
    let r := trainSink a (q, digest, oldLocked) (.done incomingLabel)
    d.pc = z.pc + trainingDoneOps.length ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.written = z.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = z.mem j) ∧
      d.mem 6 = enc head ∧ d.mem 3 = 1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 ∧
      match r.1 with
      | .counting g s n => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n
      | .fixed g s n v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n ∧ d.mem 0 = enc v
      | _ => False := by
  let mid := run Q coins z probeOps.length
  have pre : ∀ j < probeOps.length, Q[z.pc + j]? = probeOps[j]?.map Assignment.instr := by
    intro j hj
    rw [code j (by simp [trainingDoneOps]; omega)]
    simp [trainingDoneOps, List.getElem?_append_left hj]
  obtain ⟨_, _, _, _, _, setFlag, law⟩ :=
    probe_block Q coins z pre enc head u incomingLabel count counting incoming runSymbol cmp num flag one
  change mid.mem 3 = 1 at setFlag
  obtain ⟨pc, mem, inp, out, coin, written⟩ := reg_circuit Q coins trainingDoneOps z code
  obtain ⟨_, midMem, _, _, _, _⟩ := reg_circuit Q coins probeOps z pre
  let d := run Q coins z trainingDoneOps.length
  have keep (j : ℕ) (hj : j ∉ regCells trainingDoneOps) : d.mem j = z.mem j :=
    congrFun mem j |>.trans (lemma92TrainingProbeRAM_circuit_keep _ _ _ hj)
  have progressed (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) : d.mem j = mid.mem j := by
    rw [mem, midMem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have clear4 : d.mem 4 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have clear5 : d.mem 5 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have h6 : d.mem 6 = enc head := (keep 6 (by decide)).trans savedHead
  have h3 : d.mem 3 = 1 := (progressed 3 (by decide) (by decide)).trans setFlag
  dsimp only
  refine ⟨pc, inp, out, coin, written, keep, h6, h3, ?_⟩
  simp only [trainSink]
  refine ⟨clear4, by rw [ZMod.val_zero]; exact clear5, ?_⟩
  have dq : probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel =
      if counting then
        if incomingLabel = u then .counting head u (count+1) else .fixed head u count incomingLabel
      else .counting head incomingLabel 1 := by
    cases counting <;> simp [probeRead]
  change (match probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel with
    | .counting _ s k => mid.mem 10 = 0 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k
    | .fixed _ s k v => mid.mem 10 = 1 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k ∧ z.mem 0 = enc v
    | _ => False) at law
  rw [dq] at law ⊢
  have h10 := progressed 10 (by decide) (by decide)
  have h1 := progressed 1 (by decide) (by decide)
  have h2 := progressed 2 (by decide) (by decide)
  have h0 := keep 0 (by decide)
  cases counting with
  | false =>
    obtain ⟨off, symbol, n⟩ := law
    exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
  | true =>
    by_cases e : incomingLabel = u
    · simp only [if_true, if_pos e] at law ⊢
      obtain ⟨off, symbol, n⟩ := law
      exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
    · simp only [if_true, if_neg e] at law ⊢
      obtain ⟨on, symbol, n, v⟩ := law
      exact ⟨h10.trans on, h6, h1.trans symbol, h2.trans n, h0.trans v⟩

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_probe_frame {w : ℕ} (enc : Label → BitVec w) {c d : Config w}
    (q : Probe) (mem : ∀ j, j∈({0,1,2,3,6} : Finset ℕ) → d.mem j=c.mem j)
    (rep : trainingProbeRep enc c q) : trainingProbeRep enc d q := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  have h3 := mem 3 (by decide)
  have h6 := mem 6 (by decide)
  cases q <;> simpa only [trainingProbeRep,h0,h1,h2,h3,h6] using rep

private theorem lemma92TrainingProbeState_active_training_probe {w : ℕ} (enc : Label → BitVec w) (c : Config w)
    (q : Probe) (incoming : Label) (active : q.locked = false)
    (rep : trainingProbeRep enc c q) (cmp : trainingProbeComparison enc incoming q) :
    ∃ (head u : Label) (n : ℕ) (counting : Bool),
      q = (if counting then .counting head u n else .symbol head) ∧
      c.mem 6 = enc head ∧ c.mem 3 = bitWord w counting ∧
      (counting = true → c.mem 1 = enc u) ∧
      (counting = true → c.mem 2 = BitVec.ofNat w n) ∧
      (counting = true → (enc incoming = enc u ↔ incoming = u)) := by
  cases q with
  | first => exact False.elim rep
  | symbol head =>
    refine ⟨head,default,0,false,rfl,rep.1,rep.2,?_,?_,?_⟩ <;> intro h <;> cases h
  | counting head u n =>
    exact ⟨head,u,n,true,rfl,rep.1,rep.2.1,fun _ => rep.2.2.1,fun _ => rep.2.2.2,fun _ => cmp⟩
  | fixed h u n v =>
    simp [Probe.locked] at active

theorem training_probe_transition {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (a : ZMod p) (q : ProbeAcc p) (enc : Label → BitVec w) (incoming : Label)
    (code : ∀ j < trainingDoneOps.length, Q[c.pc+j]? = trainingDoneOps[j]?.map Assignment.instr)
    (label : c.mem 0 = enc incoming) (unit : c.mem 8 = 1) (active : q.1.locked = false)
    (rep : trainingProbeRep enc c q.1) (cmp : trainingProbeComparison enc incoming q.1) :
    let d := run Q coins c trainingDoneOps.length
    let r := trainSink a q (.done incoming)
    d.pc = c.pc + trainingDoneOps.length ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written = c.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = c.mem j) ∧
      trainingProbeRep enc d r.1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 := by
  obtain ⟨head,u,n,counting,eq,hd,flag,symbol,count,compare⟩ :=
    lemma92TrainingProbeState_active_training_probe enc c q.1 incoming active rep cmp
  obtain ⟨q₀,digest,locked⟩ := q
  change q₀ = (if counting then .counting head u n else .symbol head) at eq
  subst q₀
  let next := trainSink a ((if counting then Probe.counting head u n else .symbol head), digest, locked)
    (.done incoming)
  let d := run Q coins c trainingDoneOps.length
  obtain ⟨pc,inp,out,coin,writes,frame,_,setFlag,clear4,clear5,promote,result⟩ :=
    training_done_inline Q coins c a digest locked enc head u incoming n counting code label
      symbol compare count flag hd unit
  refine ⟨pc,inp,out,coin,writes,frame,?_,clear4,clear5,promote⟩
  change trainingProbeRep enc d next.1
  change (match next.1 with
    | .counting g s k => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k
    | .fixed g s k v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k ∧ d.mem 0 = enc v
    | _ => False) at result
  cases eqn : next.1 with
  | first => rw [eqn] at result; exact False.elim result
  | symbol h => rw [eqn] at result; exact False.elim result
  | counting h s k =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩
  | fixed h s k v =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩

end ExactPatternStream.MachineProof
end

/- Stage.ReachableCodes -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem expand_coded (σ m i w : ℕ) (S : List ParseTree) (ρ : ℕ→ℕ) (h : ∀ z∈S,Coded σ m i z.label) :
    ∀ z∈expand S ρ (.padding i w),Coded σ m i z.label := by
  intro z hz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
  split
  · rename_i a he
    have ha:=List.mem_of_find?_eq_some he; simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact .marker i

private theorem lemma92ReachableCodes_parents_coded {σ m : ℕ} (ω : Seeds σ m) (i w c : ℕ) (u v : Label) (S : List ParseTree)
    (A : List Bool) (h : ∀ z∈S,Coded σ m i z.label) (d : ℕ)
    (sized : ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,
      WeightProof.Accurate σ m d z ∧ wt z.leaves≤2^bigL σ m) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,Coded σ m (i+1) z.label := by
  let H:=paddedNodes S A i w u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  intro z hz
  obtain ⟨acc,small⟩:=sized z hz
  change z∈(List.range (Z.length/g)).map (fun j => parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
  have span : (j+1)*g≤ Z.length := (Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  let X:=G.map (fun a => a.2.label)
  have len : X.length=g := by simp [X,G,slice,Nat.add_mul] at span ⊢; omega
  have legal : ∀ l∈X,Coded σ m i l := by
    intro l hl; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have ha' : a∈Z:=List.mem_of_mem_drop (List.mem_of_mem_take ha)
    exact expand_coded σ m i w S _ h _ (List.of_mem_zip ha').2
  have keylen : (keyOf σ m i X).length=g*levelBits σ m i := (key_width X legal).trans (by rw [len])
  let z:=sumK (kCnt σ m) (X.map (cntOf σ m))
  have hlower : val z≤ wt (parentNode (seededF ω) i u v c G).leaves := by exact_mod_cast acc.2.1
  have hf:=counter_fields (show IsCounter (kCnt σ m) z from acc.1) (hlower.trans small)
  exact Coded.node (HashProof.hash_width _ _ _ _ keylen) hf.1 hf.2

set_option maxHeartbeats 600000 in
theorem levels_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ z∈L.P,Coded σ P.length j z.label) ∧ ∀ z∈L.T,Coded σ P.length j z.label := by
  let m:=P.length
  let B:=seededBuild P T ω
  have hs : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have:=List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩:=WeightProof.initial_ok σ m (rawStr P) (rawStr T)
  have ha:=WeightProof.levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true)
    _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have accur (r : ℕ) (hr : r≤ topIndex B) :=
    ha r (hr.trans_lt hlast)
  have start (S : List (Fin σ)) : ∀ z∈(rawStr S).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
    intro z hz; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha; exact .raw b.isLt
  induction j with
  | zero =>
    have hP : ∀ z∈ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact .guard
      · exact start P _ hz
    unfold seededBuild build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨hP,start T⟩
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j (show j< topIndex B from hj)
    have ind : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j (Nat.le_of_lt hj)).1
    obtain ⟨pc,tc⟩:=ih (Nat.le_of_lt hj)
    have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) (j+1) hj
    have width:=level_width_bound P T ω hm (j+1) hj
    have small (z : ParseTree) (hz : z.leaves.length=D.w) : wt z.leaves≤2^bigL σ m :=
      (List.length_filter_le _ _).trans (hz.le.trans width)
    have raw:=accur (j+1) hj
    change Adjacent (seededF ω) L D at adj
    change (∀ z∈L.P,Coded σ m j z.label) at pc
    change (∀ z∈L.T,Coded σ m j z.label) at tc
    have pnext:=adj.next.pat
    have tnext:=adj.next.txt
    change D.P=_ at pnext; change D.T=_ at tnext
    change (∀ z∈D.P,Coded σ m (j+1) z.label) ∧ ∀ z∈D.T,Coded σ m (j+1) z.label
    rw [←ind] at pc tc ⊢
    constructor
    · rw [pnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.P L.AP pc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←pnext] at hz; exact ⟨raw.1 z hz,small z (shape.1.width z hz)⟩
    · rw [tnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.T L.AT tc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←tnext] at hz; exact ⟨raw.2 z hz,small z (shape.2.width z hz)⟩

end ExactPatternStream.SoundProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

theorem copyBank_cells (src dst n a : ℕ) :
    a ∈ regCells (copyBank src dst n) ↔ dst ≤ a ∧ a < dst+n := by
  induction n with
  | zero => simp [regCells,copyBank]
  | succ n ih =>
    have step : regCells (copyBank src dst (n+1))=insert (dst+n) (regCells (copyBank src dst n)) := by
      ext j
      simp [regCells,copyBank,or_comm]
    rw [step,Finset.mem_insert,ih]
    omega

theorem copyBank_image {w src dst n : ℕ} (mem : ℕ → BitVec w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    (∀ i < n, regEval (copyBank src dst n) mem (dst+i)=mem (src+i)) ∧
    ∀ a, a < dst ∨ dst+n ≤ a → regEval (copyBank src dst n) mem a=mem a := by
  induction n with
  | zero => simp [copyBank,regEval]
  | succ n ih =>
    obtain ⟨copied,other⟩ := ih (by omega)
    have last : regEval (copyBank src dst n) mem (src+n)=mem (src+n) := other _ (by omega)
    have update : regEval (copyBank src dst (n+1)) mem =
        Function.update (regEval (copyBank src dst n) mem) (dst+n) (mem (src+n)) := by
      simp [copyBank,regEval,List.foldl_append,Assignment.apply,RegOp.eval,regEval] at last ⊢
      rw [last]
    rw [update]
    constructor
    · intro i hi
      by_cases e : i=n
      · subst i; simp
      · rw [Function.update_of_ne (by omega : dst+i≠dst+n)]
        exact copied i (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega : a≠dst+n)]
      exact other a (by omega)

theorem copy_register_bank {Q : Program} {w src dst n : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (code : ∀ i < n, Q[c.pc+i]?=(copyBank src dst n)[i]?.map Assignment.instr) :
    let d := run Q ω c n
    d.pc=c.pc+n ∧ (∀ i < n, d.mem (dst+i)=c.mem (src+i)) ∧
      (∀ a, a < dst ∨ dst+n ≤ a → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ a, a ∈ d.written ↔ a ∈ c.written ∨ dst ≤ a ∧ a < dst+n := by
  obtain ⟨pc,view,inp,out,cur,foot⟩ := reg_circuit Q ω (copyBank src dst n) c (by simpa using code)
  simp only [copyBank_length] at pc view inp out cur foot
  obtain ⟨copied,other⟩ := copyBank_image c.mem apart
  exact ⟨pc,fun i hi => view ▸ copied i hi,fun a ha => view ▸ other a ha,inp,out,cur,
    fun a => by rw [foot,Finset.mem_union,copyBank_cells]⟩

end ExactPatternStream.MachineProof
end

/- Stage.ClogInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem clog_io {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d:=run clogCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step clogCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run clogCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem clog_register {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t a : ℕ)
    (outside : a∉({1,2,3,4} : Finset ℕ)) : (run clogCode ω c t).mem a=c.mem a := by
  have h1 : a≠1 := by rintro rfl; simp at outside
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have one (z : Config w) : (step clogCode ω z).mem a=z.mem a := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h1] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem inline_clog {Q : Program} {base w x : ℕ} (code : AtBoundary Q clogCode base 9)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=base) (input : (c.mem 0).toNat=x)
    (pos : 0< x) (cap : 4*x<2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=base+9 ∧ d.mem 2=BitVec.ofNat w (2^Nat.clog 2 x) ∧
      d.mem 3=BitVec.ofNat w (Nat.clog 2 x) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written⊆c.written∪Finset.range 5 ∧ ∀ a, 4< a → d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase base c₀=c := by cases c; simp_all [c₀,atBase]
  let t:=3+5*Nat.clog 2 x+3
  let z:=run clogCode ω c₀ t
  obtain ⟨endpc,pow,num⟩:=clog_machine ω c₀ rfl input pos cap
  obtain ⟨k,eqn,_⟩:=inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ endpc
  rw [lift] at eqn
  obtain ⟨inp,out,cur⟩:=clog_io ω c₀ t
  refine ⟨atBase base z,⟨k,eqn⟩,congrArg (base+·) endpc,pow,num,inp,out,cur,
    clog_writes ω c₀ t,?_⟩
  intro a ha
  exact clog_register ω c₀ t a (by simp; omega)

end ExactPatternStream.MachineProof
end

/- Stage.SeedSamplerRoom -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_word_interval (base pairs group w : ℕ) (hw : 0 < w) :
    packedArea base ((pairs/group+1)*w) w = Finset.Icc base (base+pairs/group) := by
  let n := pairs/group+1
  have ceil : (n*w+w-1)/w=n := by
    rw [Nat.add_sub_assoc (by omega : 1 ≤ w),Nat.mul_comm n w,Nat.mul_add_div hw,Nat.div_eq_of_lt (by omega)]
  ext a
  rw [packed_area_interval,Finset.mem_Icc]
  change (base ≤ a ∧ a < base+(n*w+w-1)/w) ↔ _
  rw [ceil]
  dsimp only [n]
  omega

theorem seed_sampler_room {σ w registers g : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1 ≤ P.length)
    (i : ℕ) (live : i < topIndex (seededBuild P T seed)) (s : Packed)
    (hw : 0 < w) (positive : 0 < g) (above : registers ≤ s.addr) :
    let B := seededBuild P T seed
    let rounds := fun j => hashRounds (hashInputWidth σ P.length B j) (hashB σ P.length)
    let pairs := 68*bigL σ P.length
    let bits := (pairs/g+1)*w
    let base := recordsBaseAfterSeeds registers pairs g
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i, rounds j →
    base < 2^w →
    ∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+rounds i →
      a ∈ packedArea registers bits w ∧ a+1 < 2^w ∧
      ∀ recordBits, a ∉ guardedRecordArea base recordBits w := by
  intro B rounds pairs bits base position fits a ha pos
  have count : (∑ j ∈ Finset.range (i+1), rounds j) ≤ pairs :=
    retained_rounds_le P T seed hm (Nat.succ_le_of_lt live)
  rw [Finset.sum_range_succ] at count
  have endPos : g*s.addr+s.used+rounds i ≤ g*registers+pairs := by
    rw [position,Nat.add_assoc]
    exact Nat.add_le_add_left count _
  have scaled : (a-registers)*g ≤ pairs := by
    rw [Nat.sub_mul,Nat.mul_comm a g,Nat.mul_comm registers g]
    have lim := pos.trans endPos
    omega
  have rel := (Nat.le_div_iff_mul_le positive).mpr scaled
  have lower := above.trans ha
  have member : a ∈ Finset.Icc registers (registers+pairs/g) := Finset.mem_Icc.mpr ⟨lower,by omega⟩
  refine ⟨?_,?_,fun recordBits => Finset.disjoint_left.mp (seed_record_separation
    (base:=registers) (pairs:=pairs) (group:=g) (bits:=recordBits) (w:=w)) member⟩
  · rwa [show bits=(pairs/g+1)*w by rfl,seed_word_interval registers pairs g w hw]
  · change registers+pairs/g+1 < 2^w at fits
    omega

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProjectionRegionBudget -/
section
namespace ExactPatternStream.HashProof
open ImplementationProof

theorem projection_workspace_bits (D b : ℕ) (hb : 4 ≤ b) :
    projectionRegionBits D b + projectionJobBits D b ≤ 10*b*(D+1) := by
  have q : 2*hashQ b ≤ b := by unfold hashQ; omega
  exact projection_bank_budget b (hashQ b) D hb q

theorem projection_workspace_fits {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) (long : hashB σ m < hashInputWidth σ m B i) :
    let b := hashB σ m
    let D := hashRounds (hashInputWidth σ m B i) b
    projectionRegionBits D b + projectionJobBits D b ≤ countHashBits σ m i (lvl B i).c := by
  dsimp only
  let L := hashInputWidth σ m B i
  let b := hashB σ m
  let d := Nat.clog 2 ((lvl B i).c+2)
  have large : 1 < bigL σ m := by
    unfold bigL
    have h : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    omega
  have hb : 4 ≤ b := by
    have h : 0 < Nat.clog 2 (bigL σ m) := Nat.clog_pos (by decide) large
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  let tail := 3*d + (if i=0 then bigL σ m else 0)
  have castTail : (tail:ℝ) = 3*(d:ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
    dsimp [tail]
    split_ifs <;> push_cast <;> rfl
  have logle : Real.logb 2 (2+(L:ℝ)/b) ≤ (tail:ℝ) := by
    rw [castTail]
    exact packed_level_log hσ hm B i
  let total := projectionRegionBits (hashRounds L b) b + projectionJobBits (hashRounds L b) b
  have hcast : (total:ℝ) ≤ (10*b*(hashRounds L b+1):ℕ) := by
    exact_mod_cast projection_workspace_bits (hashRounds L b) b hb
  have rate := hcast.trans (projection_bits_le long hb)
  have final : (total:ℝ) ≤ (countHashBits σ m i (lvl B i).c:ℝ) := by
    change (total:ℝ) ≤ ((170*b*tail:ℕ):ℝ)
    push_cast
    exact rate.trans (mul_le_mul_of_nonneg_left logle (by positivity))
  exact_mod_cast final

end ExactPatternStream.HashProof
end

/- Stage.TrainRecordWidth -/
section
namespace ExactPatternStream.MachineProof

theorem train_record_width {k n m σ count w : ℕ} (i : ℕ)
    (lengths : m≤ n) (alphabet : σ≤ n^k) (arity : count≤ m+1)
    (wide : (1024*(k+1))*ell n≤ w) :
    2*levelBits σ m i+3*Nat.clog 2 (count+2)+1≤ w := by
  let e:=ell n
  let a:=(k+1)*e
  have pos : 1≤ e := le_max_left _ _
  have leA : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have cap : n+1≤2^e := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have sig : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have mp : m≤2^a := lengths.trans ((show n≤2^e by omega).trans (Nat.pow_le_pow_right (by decide) leA))
  have maxLog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have big : bigL σ m≤8*(a+1) := Nat.mul_le_mul_left 8 maxLog
  have self (x : ℕ) : Nat.clog 2 x≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have node : 2+hashB σ m+bCnt σ m ≤ 21*bigL σ m+4 := by
    have x:=self (bigL σ m)
    have y:=self (4*bigL σ m)
    have z:=self (bigL σ m+1)
    unfold hashB bCnt kCnt expBits
    omega
  have root : Nat.clog 2 (σ+2)≤ a+2 := by
    apply Nat.clog_le_of_le_pow
    have p : 0<2^a := Nat.two_pow_pos _
    rw [pow_succ,pow_succ];omega
  have labels : levelBits σ m i≤168*a+172 := by
    unfold levelBits
    split <;> omega
  have small : Nat.clog 2 (count+2)≤ e+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_succ]
    omega
  change 1024*(k+1)*e≤ w at wide
  rw [Nat.mul_assoc] at wide
  change 1024*a≤ w at wide
  omega

end ExactPatternStream.MachineProof
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

namespace PrimeSearch

theorem signed_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let w:=(64*(k+2)+3)*ell n
    2*hashPrime (hashB σ m)<2^w ∧ 2*(residualPrime n m σ : ℕ)<2^w := by
  obtain ⟨small,large⟩:=seed_moduli_fit k n m σ hmn hn hσ
  have positive:=MainProof.ell_pos n
  have exponent : (64*(k+2)+2)*ell n+1≤(64*(k+2)+3)*ell n := by nlinarith
  have grow : 2^((64*(k+2)+2)*ell n+1) ≤ 2^((64*(k+2)+3)*ell n) :=
    Nat.pow_le_pow_right (by decide) exponent
  rw [pow_succ'] at grow
  exact ⟨(Nat.mul_lt_mul_of_pos_left small (by decide : 0<2)).trans_le grow,
    (Nat.mul_lt_mul_of_pos_left large (by decide : 0<2)).trans_le grow⟩

end PrimeSearch
end ExactPatternStream.ImplementationProof
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_boot_operands (m σ n : ℕ) :
    4*(m+σ) ≤ 2*(residualPrime n m σ : ℕ) := by
  let p : ℕ := residualPrime n m σ
  change 4*(m+σ) ≤ 2*p
  by_cases small : m+σ ≤ 1
  · have pmin : 2 ≤ p := (residualPrime n m σ).property.two_le
    omega
  · let e := Nat.clog 2 (m+σ)
    have ep : 0 < e := Nat.clog_pos (by decide) (by omega)
    have xle : m+σ ≤ 2^e := Nat.le_pow_clog (by decide) _
    have expo : e+1 ≤ 4*bigL σ m := by change e+1 ≤ 4*(8*e); omega
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) expo
    rw [pow_succ] at bound
    have gt : 2^(4*bigL σ m) < p := (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.1
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_bounds {k n m σ w : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 3 ≤ n)
    (hs : 1 ≤ σ) (bound : σ ≤ n^k) (wide : (8*(64*(k+2)+2))*ell n ≤ w) :
    let ph := hashPrime (hashB σ m)
    let pr : ℕ := residualPrime n m σ
    let L := bigL σ m
    let q := hashQ (hashB σ m)
    let g := w/(2*q)
    n < 2^w ∧ 2*pr < 2^w ∧ 2*ph < 2^w ∧ 4*(m+σ) < 2^w ∧
      4*(L+1) < 2^w ∧ 4*(σ+2) < 2^w ∧ 0 < w ∧ 2*blockLen σ m < 2^w ∧
      0 < q ∧ 2*q < w ∧ 0 < g ∧ 2*g < 2^w ∧ ph*ph < 2^w ∧ (ph*ph)^g ≤ 2^w := by
  intro ph pr L q g
  let W := (8*(64*(k+2)+2))*ell n
  have pow : 2^W ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have minExp : (64*(k+2)+3)*ell n ≤ w := (Nat.mul_le_mul_right (ell n)
    (show 64*(k+2)+3 ≤ 8*(64*(k+2)+2) by omega)).trans wide
  have powS := Nat.pow_le_pow_right (by decide : 0 < 2) minExp
  obtain ⟨hph,hpr⟩ := PrimeSearch.signed_fits k n m σ hmn hn bound
  have rCap : 2*pr < 2^w := hpr.trans_le powS
  have pCap : 2*ph < 2^w := hph.trans_le powS
  obtain ⟨block,qpos,qFit,field,square⟩ := width_from_headers hm hmn hn hs bound
  have qword : 2*q < w := qFit.trans_le wide
  let a := Nat.clog 2 (m+σ)
  have ap : 0 < a := Nat.clog_pos (by decide) (by omega)
  have Lp : 0 < L := by change 0 < 8*a; omega
  have peak : 2^(4*L) < pr := (firstPrimeAbove_spec (x:=2^(4*L)) (by positivity)).2.1
  have cover : m+σ ≤ 2^a := Nat.le_pow_clog (by decide) _
  have two : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ap
  have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+3 ≤ 4*L by change a+3 ≤ 4*(8*a); omega)
  rw [pow_add] at shift
  norm_num at shift
  have sigmaFit : 4*(σ+2) < 2^w := by omega
  have powerL : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have pad := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+2 ≤ 4*L by omega)
  rw [pow_add] at pad
  norm_num at pad
  have logFit : 4*(L+1) < 2^w := by omega
  have ncap : n < 2^w := (MainProof.lt_pow_ell n).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (show 0 < 8*(64*(k+2)+2) by omega)).trans wide))
  have denom : 0 < 2*q := by change 0 < hashQ (hashB σ m) at qpos; dsimp [q]; omega
  have gp : 0 < g := Nat.div_pos qword.le denom
  have packed : (2*q)*g ≤ w := Nat.mul_div_le _ _
  have twice : 2*g ≤ w := (Nat.mul_le_mul_right g (by omega : 2 ≤ 2*q)).trans packed
  have squareFit : ph*ph < 2^w := by simpa [ph,pow_two] using square.trans_le pow
  have capacity : (ph*ph)^g ≤ 2^w := calc
    (ph*ph)^g ≤ (((2:ℕ)^q)*2^q)^g := Nat.pow_le_pow_left (Nat.mul_le_mul field field) _
    _ = 2^((2*q)*g) := by rw [←pow_add,←pow_mul]; congr 2; omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) packed
  refine ⟨ncap,rCap,pCap,(residual_boot_operands m σ n).trans_lt rCap,logFit,sigmaFit,by omega,
    block.trans_le pow,qpos,qword,gp,twice.trans_lt Nat.lt_two_pow_self,squareFit,capacity⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedReservationRate -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_reservation_rate (k cw : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3 ≤ n → 1 ≤ m → m ≤ n → 1 ≤ σ → σ ≤ n^k →
      let w := cw*ell n
      let q := hashQ (hashB σ m)
      let g := w/(2*q)
      ((((68*bigL σ m)/g+1)*w : ℕ) : ℝ) ≤ C*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨D,parameters⟩ := packed_parameter_bounds k
  obtain ⟨H,wordCost⟩ := MainProof.one_word_cost
  refine ⟨272*D*D+cw*H,?_⟩
  intro n m σ hn hm lengths symbol alphabet w q g
  let bits := 68*bigL σ m
  have groupCost : (bits/g+1)*w ≤ 4*q*bits+w := by
    by_cases hq : 0 < q
    · by_cases enough : 2*q ≤ w
      · exact (word_groups 1 q w bits hq enough (Nat.one_le_two_pow)).2.2.2
      · have zero : g=0 := Nat.div_eq_of_lt (by omega)
        simp [zero]
    · have zero : g=0 := by simp [g,show q=0 by omega]
      simp [zero]
  obtain ⟨big,hash,_⟩ := parameters n m σ hn hm lengths symbol alphabet
  have field : q ≤ hashB σ m := Nat.div_le_self _ _
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have qbound : (q:ℝ) ≤ (D:ℝ)*y := (show (q:ℝ) ≤ (hashB σ m:ℝ) by exact_mod_cast field).trans hash
  have prod := mul_le_mul big qbound (Nat.cast_nonneg q) ((Nat.cast_nonneg _).trans big)
  have work : (w:ℝ) ≤ (cw:ℝ)*((H:ℝ)*x*y) := by
    simpa only [w,Nat.cast_mul] using mul_le_mul_of_nonneg_left (wordCost n hn) (Nat.cast_nonneg cw)
  have charge : (((bits/g+1)*w : ℕ):ℝ) ≤ (4:ℝ)*q*(68*(bigL σ m:ℝ))+w := by
    exact_mod_cast groupCost
  apply charge.trans
  push_cast
  change (4:ℝ)*q*(68*(bigL σ m:ℝ))+w ≤ (272*(D:ℝ)*D+cw*H)*x*y
  change (bigL σ m:ℝ)*q ≤ ((D:ℝ)*x)*((D:ℝ)*y) at prod
  linarith only [show 272*((bigL σ m:ℝ)*q) ≤ 272*(((D:ℝ)*x)*((D:ℝ)*y)) from
    mul_le_mul_of_nonneg_left prod (by norm_num),work]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPublicRecordBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof

theorem counted_seed_bits_fit {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) :
    let b := hashB σ m
    let L := hashInputWidth σ m B i
    hashQ b * (2 * hashRounds L b) ≤ countHashBits σ m i (lvl B i).c := by
  intro b L
  by_cases short : L ≤ b
  · simp [hashRounds, short]
  · have bank := projection_workspace_fits hσ hm B i (lt_of_not_ge short)
    let d := hashRounds L b
    let q := hashQ b
    change d*(4*q+2)+4*q+(d+1)*(4*q+2) ≤ _ at bank
    change q*(2*d) ≤ _
    exact le_trans (by nlinarith : q*(2*d) ≤ d*(4*q+2)+4*q+(d+1)*(4*q+2)) bank

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainingDispatchRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_lock_dispatch {w entry stay promote : ℕ} {Q : Program}
    (code : ∀ j < 3, Q[entry+j]? = (trainingLockCode stay promote)[j]?)
    (coins : ℕ → BitVec w) (c : Config w) (locked : Bool) (wid : 0 < w) (pc : c.pc = entry)
    (flag : c.mem 10 = if locked then 1 else 0) (one : c.mem 8 = 1) :
    let d := run Q coins c (if locked then 3 else 2)
    d.pc = (if locked then promote else stay) ∧ d.input = c.input ∧
      d.output = c.output ∧ d.coinPos = c.coinPos ∧ d.written = insert 24 c.written ∧
      (∀ j ≠ 24, d.mem j = c.mem j) := by
  have at0 : Q[entry]? = some (.sub 24 10 8) := by
    simpa [trainingLockCode] using code 0 (by decide)
  have at1 : Q[entry+1]? = some (.bltz 24 stay) := by
    simpa [trainingLockCode] using code 1 (by decide)
  have at2 : Q[entry+2]? = some (.jmp promote) := by
    simpa [trainingLockCode] using code 2 (by decide)
  have neg : (-1#w).msb = true := by simp [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes wid]
  cases locked <;>
    simp [run, Function.iterate_succ_apply', step, Config.assign, at0, at1, at2, pc, flag,
      one, neg, Nat.add_assoc]
  all_goals
    intro j h
    exact Function.update_of_ne h _ _

end ExactPatternStream.MachineProof
end

/- Stage.SeedRowInline -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem setup_view {w p n k base g : ℕ} (ω : Tape w) (c : Config w) (pc : c.pc=0)
    (prime : (c.mem 1).toNat=p) (count : (c.mem 5).toNat=n) (keep : (c.mem 6).toNat=k)
    (ptr : (c.mem 7).toNat=base) (group : (c.mem 9).toNat=g) (cap : p*p<2^w) :
    let d:=run setup ω c 5
    d.pc=5 ∧ View d p g n k (initial base c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ d.written⊆c.written∪Finset.range 18 := by
  dsimp only
  have values : (c.mem 1*c.mem 1).toNat=p*p := by
    simp [BitVec.toNat_mul,prime,Nat.mod_eq_of_lt cap]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try apply View.mk
  all_goals simp [setup,run,Function.iterate_succ_apply',step,Config.assign,pc,prime,count,keep,
      ptr,group,values,initial,Finset.insert_subset_iff]
  intro a ha
  simp [Function.update_of_ne (by omega : a≠10),Function.update_of_ne (by omega : a≠8),
    Function.update_of_ne (by omega : a≠16),Function.update_of_ne (by omega : a≠11),
    Function.update_of_ne (by omega : a≠2)]

theorem inline_row {P : Program} {b w p g n k : ℕ} [NeZero p]
    (contains : AtBoundary P code b 31) (fit : p≤2^w) (hp : 2≤ p)
    (ω : Tape w) (c : Config w) (pc : c.pc=b) (s : Packed) (h : View c p g n k s)
    (keep : k≤ n) (cnt : 2*n<2^w) (hg : 2*g<2^w) (cap : (p*p)^g≤2^w)
    (hu : s.used< g) (hv : s.value<(p*p)^s.used) (ha : 18≤ s.addr)
    (R : Finset ℕ) (fixed : ∀ i<18,i∈R)
    (room : ∀ a, s.addr≤ a → g*a≤ g*s.addr+s.used+k → a∈R ∧ a+1<2^w)
    (old : c.written⊆R) (v : Fin n→ZMod p×ZMod p) (l : ℕ)
    (done : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    ∃ t, let d:=run P ω c t
         d.pc=b+31 ∧ View d p g 0 0 (kept s g k (List.ofFn v)) ∧
         d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧
         ∀ j≤ t, (run P ω c j).written⊆R := by
  let c₀:={c with pc:=0}
  have lift : atBase b c₀=c := by cases c; simp_all [c₀,atBase]
  have startView : View c₀ p g n k s := h.frame (by intro a _ _ _ _; rfl)
  obtain ⟨d,re,ends,view,cursor,inp,out,_⟩:=continue_row fit hp ω n k c₀ rfl s startView keep cnt hg cap hu hv ha R fixed room old v l done
  obtain ⟨t,last,segment⟩:=inline_to_halt contains (by decide) (by decide) ω c₀ d re ends
  rw [lift] at last segment
  refine ⟨t,?_⟩
  dsimp only
  rw [last]
  have endView : View (atBase b d) p g 0 0 (kept s g k (List.ofFn v)) :=
    view.frame (by intro a _ _ _ _; rfl)
  refine ⟨congrArg (b+·) ends,endView,cursor,inp,out,?_⟩
  intro j hj
  rw [segment j hj]
  exact continue_all_clock fit hp ω c₀ rfl s startView keep cnt hg cap hu hv ha R fixed room old j

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowFrame -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks

theorem Packed.fold_frame (s : Packed) (g R a : ℕ) (xs : List ℕ)
    (hu : s.used< g) (outside : a< s.addr ∨ g*s.addr+s.used+xs.length< g*a) :
    (xs.foldl (fun st d => st.push g R d) s).mem a=s.mem a := by
  induction xs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons] at outside
    let t:=s.push g R d
    have pos:=s.push_pos (R:=R) (d:=d) hu
    change g*t.addr+t.used=g*s.addr+s.used+1 ∧ s.addr≤ t.addr at pos
    have u : t.used< g := by
      dsimp [t,Packed.push]
      split <;> dsimp <;> omega
    have other : a≠s.addr := by rintro rfl; omega
    have next : a< t.addr ∨ g*t.addr+t.used+ds.length< g*a := by omega
    rw [List.foldl_cons,ih t u next,s.push_mem,if_neg other]

theorem kept_frame {p : ℕ} (s : Packed) (g k a : ℕ) (xs : List (ZMod p×ZMod p))
    (hu : s.used< g) (outside : a< s.addr ∨ g*s.addr+s.used+(xs.take k).length< g*a) :
    (kept s g k xs).mem a=s.mem a := by
  simpa only [kept,List.foldl_map] using s.fold_frame g (p*p) a ((xs.take k).map digit) hu (by simpa using outside)

theorem caller_frame {w p g n k : ℕ} (c d : Config w) (s : Packed) (xs : List (ZMod p×ZMod p))
    (entry : View c p g n k s) (exit : View d p g 0 0 (kept s g k xs)) (hu : s.used< g)
    (a : ℕ) (heap : 18≤ a) (outside : a< s.addr ∨ g*s.addr+s.used+(xs.take k).length< g*a) :
    d.mem a=c.mem a := by
  apply BitVec.eq_of_toNat_eq
  rw [exit.heap a heap,entry.heap a heap,kept_frame s g k a xs hu outside]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PauseRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pause_register_bank {Q : Program} {w n saved paused : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (banks : n ≤ saved) (split : saved+n ≤ paused)
    (store : ∀ j < n, Q[c.pc+j]?=(copyBank 0 paused n)[j]?.map Assignment.instr)
    (load : ∀ j < n, Q[c.pc+n+j]?=(copyBank saved 0 n)[j]?.map Assignment.instr) :
    let d := run Q ω c (n+n)
    d.pc=c.pc+(n+n) ∧
      (∀ i < n, d.mem i=c.mem (saved+i) ∧ d.mem (paused+i)=c.mem i) ∧
      (∀ a, n ≤ a → (a < paused ∨ paused+n ≤ a) → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ j ≤ n+n, ∀ a ∈ (run Q ω c j).written,
        a ∈ c.written ∨ a < n ∨ paused ≤ a ∧ a < paused+n := by
  obtain ⟨pcA,copyA,otherA,inA,outA,coinA,writesA⟩ :=
    copy_register_bank (src:=0) (dst:=paused) (n:=n) ω c (Or.inl (by omega)) store
  let a := run Q ω c n
  have loc : a.pc=c.pc+n := pcA
  obtain ⟨pcB,copyB,otherB,inB,outB,coinB,writesB⟩ :=
    copy_register_bank (src:=saved) (dst:=0) (n:=n) ω a (Or.inr (by omega))
      (by simpa only [loc] using load)
  dsimp only
  rw [run_add]
  refine ⟨pcB.trans (by rw [loc,Nat.add_assoc]),?_,?_,inB.trans inA,outB.trans outA,coinB.trans coinA,?_⟩
  · intro i hi
    have savedAt : a.mem (saved+i)=c.mem (saved+i) := otherA _ (Or.inl (by omega))
    have pausedAt := otherB (paused+i) (Or.inr (by omega))
    constructor
    · simpa only [Nat.zero_add] using (copyB i hi).trans savedAt
    · simpa only [Nat.zero_add] using pausedAt.trans (copyA i hi)
  · intro i above outside
    exact (otherB i (Or.inr (by omega))).trans (otherA i outside)
  · intro j hj i wrote
    have final := PackedRAM.run_written_mono Q ω c hj wrote
    rw [run_add] at final
    rcases (writesB i).mp final with intermediate | low
    · rcases (writesA i).mp intermediate with initial | stored
      · exact Or.inl initial
      · exact Or.inr (Or.inr stored)
    · exact Or.inr (Or.inl (by omega))
end ExactPatternStream.MachineProof
end

/- Stage.SeedRowPause -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem row_pauses_for_training {Q : Program} {entry w p g n k bank paused : ℕ} [NeZero p]
    (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr)
    (fit : p ≤ 2^w) (hp : 2 ≤ p) (ω : Tape w) (caller c : Config w)
    (pc : c.pc=entry) (s : Packed) (view : View c p g n k s)
    (saved : ∀ i < 18, c.mem (bank+i)=caller.mem i)
    (nonoverlap : 18 ≤ bank) (split : bank+18 ≤ paused) (reserved : paused+18 ≤ s.addr)
    (keep : k ≤ n) (cnt : 2*n < 2^w) (hg : 2*g < 2^w) (cap : (p*p)^g ≤ 2^w)
    (hu : s.used < g) (hv : s.value < (p*p)^s.used)
    (R : Finset ℕ) (fixed : ∀ i < 18, i ∈ R) (localBank : ∀ i < 18, paused+i ∈ R)
    (room : ∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+k → a ∈ R ∧ a+1 < 2^w)
    (old : c.written ⊆ R) (v : Fin n → ZMod p × ZMod p) (l : ℕ)
    (read : ((fieldPair p w fit).vector n).read (afterWords c.coinPos ω)=some (v,l)) :
    let next := kept s g k (List.ofFn v)
    ∃ t, let d := run Q ω c t
         d.pc=entry+67 ∧ (∀ i < 18, d.mem i=caller.mem i) ∧
           (d.mem (paused+7)).toNat=next.addr ∧ (d.mem (paused+8)).toNat=g-next.used ∧
           (d.mem (paused+10)).toNat=next.value ∧
           (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
           d.coinPos=c.coinPos+l ∧ d.input=c.input ∧ d.output=c.output ∧
           ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  intro next
  obtain ⟨t,exit,packed,last,inp,out,foot⟩ :=
    inline_row contains fit hp ω c pc s view keep cnt hg cap hu hv (by omega) R fixed room old v l read
  let d := run Q ω c t
  have located : d.pc=entry+31 := exit
  have image : View d p g 0 0 next := packed
  have keepBank (i : ℕ) (hi : i < 18) : d.mem (bank+i)=caller.mem i :=
    (caller_frame c d s (List.ofFn v) view image hu (bank+i) (by omega) (Or.inl (by omega))).trans (saved i hi)
  obtain ⟨atEnd,banks,other,endIn,endOut,endCoin,frame⟩ :=
    pause_register_bank (n:=18) ω d nonoverlap split (by simpa only [located] using save)
      (by simpa only [located] using restore)
  let e := run Q ω d (18+18)
  have charge : e.written ⊆ R := by
    intro a wrote
    rcases frame 36 le_rfl a wrote with oldWrite | low | high
    · exact foot t le_rfl oldWrite
    · exact fixed a low
    · have h := localBank (a-paused) (by omega)
      rwa [Nat.add_sub_of_le high.1] at h
  refine ⟨t+(18+18),?_⟩
  dsimp only
  rw [run_add]
  refine ⟨atEnd.trans (by rw [located]),fun i hi => (banks i hi).1.trans (keepBank i hi),
    (congrArg BitVec.toNat (banks 7 (by decide)).2).trans image.addr,
    (congrArg BitVec.toNat (banks 8 (by decide)).2).trans image.left,
    (congrArg BitVec.toNat (banks 10 (by decide)).2).trans image.active,
    fun a ha => (congrArg BitVec.toNat (other a (by omega) (Or.inr ha))).trans (image.heap a (by omega)),
    endCoin.trans last,endIn.trans inp,endOut.trans out,?_⟩
  intro j hj
  apply (PackedRAM.run_written_mono Q ω c hj).trans
  rw [run_add Q ω c t (18+18)]
  exact charge

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedVectorCompletion -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

namespace FilledDraw
universe u
variable {w : ℕ} {S T : Type u} [Fintype S] [Fintype T]

theorem vector_base (a : FilledDraw w S) (n : ℕ) : (a.vector n).base=a.base.vector n := by
  induction n with
  | zero => rfl
  | succ n ih => change (a.base.prod (a.vector n).base).recode _=_; rw [ih]; rfl

theorem vector_take (a : FilledDraw w S) (d n : ℕ) (h : d≤ n) (ω : Tape w) :
    (List.ofFn ((a.vector n).run ω).1).take d=List.ofFn ((a.vector d).run ω).1 := by
  induction d generalizing n ω with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have step (k : ℕ) : ((a.vector (k+1)).run ω).1 =
          Fin.cons (a.run ω).1 (((a.vector k).run (afterWords (a.run ω).2 ω)).1) := rfl
      simp only [step,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.take_succ_cons]
      rw [ih n (by omega)]

theorem vector_prefix (a : FilledDraw w S) {d n k : ℕ} (h : d≤ n) (ω : Tape w)
    (v : Fin d→S) (done : (a.base.vector d).read ω=some (v,k)) :
    (List.ofFn ((a.vector n).run ω).1).take d = List.ofFn v := by
  rw [a.vector_take _ _ h, (a.vector d).agrees ω (v,k) (by simpa [vector_base] using done)]

theorem vector_next (a : FilledDraw w S) {d n : ℕ} (hd : d< n) (ω : Tape w) :
    ((a.vector n).run ω).1 ⟨d,hd⟩ =
      (a.run (afterWords ((a.vector d).run ω).2 ω)).1 := by
  induction d generalizing n ω with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change (a.run ω).1 = (a.run (afterWords 0 ω)).1
      have z : afterWords 0 ω=ω := by ext i; simp [afterWords]
      rw [z]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      let k:=(a.run ω).2
      let τ:=afterWords k ω
      have hdn : d< n := by omega
      change ((a.vector n).run τ).1 ⟨d,hdn⟩ = (a.run (afterWords (k+((a.vector d).run τ).2) ω)).1
      rw [ih hdn]
      congr 2
      ext i; simp [τ,afterWords,Nat.add_assoc]

theorem vector_next_after (a : FilledDraw w S) {d n k : ℕ} (hd : d< n) (ω : Tape w)
    (v : Fin d→S) (done : (a.base.vector d).read ω=some (v,k)) :
    ((a.vector n).run ω).1 ⟨d,hd⟩ = (a.run (afterWords k ω)).1 := by
  rw [vector_next a hd, (a.vector d).agrees ω _ (by simpa [vector_base] using done)]

theorem value_law (a : FilledDraw w S) [Inhabited S] (E : Set S) :
    MeasurableSet ((fun ω => (a.run ω).1) ⁻¹' E) ∧
      DynBrooks.coinMeasure w ((fun ω => (a.run ω).1) ⁻¹' E) =
        ENNReal.ofReal (unifProb (fun s => s∈E)) := by
  classical
  have eqn : (fun ω => (a.run ω).1) ⁻¹' E =
      ⋃ x : E, {ω | (a.run ω).1=x.val ∧ afterWords (a.run ω).2 ω∈Set.univ} := by
    ext ω; simp
  refine ⟨eqn ▸ MeasurableSet.iUnion (fun x : E => a.measurable x.val _ MeasurableSet.univ),?_⟩
  apply Eq.trans (measure_congr ?_) (a.base.value_law E).2
  filter_upwards [a.base.ae_success] with ω h
  obtain ⟨s,_,k,done⟩ := (a.base.mem_successes Set.univ ω).mp h
  change ((a.run ω).1∈E) = (a.base.value ω∈E)
  simp [a.agrees ω _ done,TapeDraw.value,done]

end FilledDraw

theorem filled_seed_law (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let Φ := fun ω => ((filledSeedDraw σ m pR w hfit rfit).run ω).1
    ∀ E : Set (Seeds σ m × ZMod pR), MeasurableSet (Φ ⁻¹' E) ∧
      DynBrooks.coinMeasure w (Φ ⁻¹' E) = ENNReal.ofReal (unifProb (fun s => s∈E)) :=
  (filledSeedDraw σ m pR w hfit rfit).value_law

theorem filled_seed_prefix (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let h := FilledDraw.fill (TapeDraw.word (fieldWord _ w hfit))
    let r := FilledDraw.fill (TapeDraw.word (fieldWord _ w rfit))
    let pair := h.prod h
    let row := pair.vector (blockLen σ m)
    let full := filledSeedDraw σ m pR w hfit rfit
    ∀ (ω : Tape w) (x : ZMod pR) (kR : ℕ) (i : Fin (m+2)) (v : Fin i.val → _)
      (kRows keep : ℕ) (vals : Fin keep → _) (kVals : ℕ),
      keep ≤ blockLen σ m →
      r.base.read ω = some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω) = some (v,kRows) →
      (pair.base.vector keep).read (afterWords kRows (afterWords kR ω)) = some (vals,kVals) →
      (full.run ω).1.2=x ∧ (List.ofFn ((full.run ω).1.1 i)).take keep=List.ofFn vals := by
  intro h r pair row full ω x kR i v kRows keep vals kVals hk hR hRows hVals
  have rad := r.agrees ω _ hR
  change (r.run ω).1=x ∧
    (List.ofFn (((row.vector (m+2)).run (afterWords (r.run ω).2 ω)).1 i)).take keep=_
  rw [rad]
  refine ⟨rfl,?_⟩
  rw [row.vector_next_after i.isLt _ v hRows]
  exact pair.vector_prefix hk _ vals hVals

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedLevelPrefix -/
section
namespace ExactPatternStream.ImplementationProof

theorem level_seed_list {σ m : ℕ} (s : Seeds σ m) (i : Fin (m+2)) (L : ℕ)
    (fits : hashRounds L (hashB σ m) ≤ blockLen σ m) :
    (List.ofFn (s i)).take (hashRounds L (hashB σ m))=List.ofFn (levelSeed s i.val L) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left fits]
  · intro j hj hk
    have lim : j< hashRounds L (hashB σ m) := by simpa using hk
    have low : j< blockLen σ m := lim.trans_le fits
    simp [List.getElem_ofFn,levelSeed,i.isLt,low]

theorem sampled_level_seed (σ m pR w : ℕ) [NeZero pR]
    (hfit : hashPrime (hashB σ m) ≤ 2^w) (rfit : pR ≤ 2^w) :
    let h := FilledDraw.fill (TapeDraw.word (fieldWord _ w hfit))
    let r := FilledDraw.fill (TapeDraw.word (fieldWord _ w rfit))
    let pair := h.prod h
    let row := pair.vector (blockLen σ m)
    let full := filledSeedDraw σ m pR w hfit rfit
    ∀ (ω : Tape w) (x : ZMod pR) (kR : ℕ) (i : Fin (m+2)) (v : Fin i.val → _)
      (kRows L : ℕ) (vals : Fin (blockLen σ m) → _) (kVals : ℕ),
      hashRounds L (hashB σ m) ≤ blockLen σ m →
      r.base.read ω = some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω) = some (v,kRows) →
      (pair.base.vector (blockLen σ m)).read (afterWords kRows (afterWords kR ω)) = some (vals,kVals) →
      (full.run ω).1.2=x ∧
        (List.ofFn vals).take (hashRounds L (hashB σ m))=List.ofFn (levelSeed (full.run ω).1.1 i.val L) := by
  intro h r pair row full ω x kR i v kRows L vals kVals fits hr hrows done
  obtain ⟨rx,allVals⟩:=filled_seed_prefix σ m pR w hfit rfit ω x kR i v kRows (blockLen σ m) vals kVals
    le_rfl hr hrows done
  change (List.ofFn ((full.run ω).1.1 i)).take (blockLen σ m)=List.ofFn vals at allVals
  have eqn : List.ofFn ((full.run ω).1.1 i)=List.ofFn vals := by
    rw [List.take_of_length_le (by simp)] at allVals
    exact allVals
  exact ⟨rx,eqn ▸ level_seed_list (full.run ω).1.1 i L fits⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedReady -/
section
namespace ExactPatternStream.ImplementationProof
open MeasureTheory
open scoped ENNReal

theorem map_after_words (w j : ℕ) :
    (DynBrooks.coinMeasure w).map (afterWords j)=DynBrooks.coinMeasure w :=
  Measure.map_infinitePi_infinitePi_of_inj (f:=fun n : ℕ => j+n) (by intro u v h; exact Nat.add_left_cancel h)

namespace TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S] [Inhabited S]

theorem ready_law (a : TapeDraw w S) :
    MeasurableSet a.ready ∧ DynBrooks.coinMeasure w a.ready=1 := by
  let μ:=DynBrooks.coinMeasure w
  letI : IsProbabilityMeasure μ := by dsimp [μ,DynBrooks.coinMeasure]; infer_instance
  have mb (n j : ℕ) : MeasurableSet ((afterWords j) ⁻¹' (a.vector n).successes Set.univ) :=
    (afterWords_measurable j) ((a.vector n).successes_law _).1
  have whole : MeasurableSet a.ready := MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iInter (mb n))
  refine ⟨whole,(mem_ae_iff_prob_eq_one (μ:=μ) whole).mp ?_⟩
  have fixed (n j : ℕ) : (afterWords j) ⁻¹' (a.vector n).successes Set.univ ∈ae μ := by
    apply (mem_ae_iff_prob_eq_one (mb n j)).mpr
    rw [←Measure.map_apply (afterWords_measurable j) ((a.vector n).successes_law _).1]
    change (DynBrooks.coinMeasure w).map (afterWords j) _=_
    rw [map_after_words]
    exact (mem_ae_iff_prob_eq_one ((a.vector n).successes_law Set.univ).1).mp (a.vector n).ae_success
  have all : ∀ᵐ ω ∂μ, ∀ n j : ℕ, afterWords j ω ∈ (a.vector n).successes Set.univ :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fixed n))
  filter_upwards [all] with ω h
  simpa [ready] using h

theorem ready_read (a : TapeDraw w S) {ω : Tape w} (h : ω∈a.ready) (n j : ℕ) :
    ∃ v l,(a.vector n).read (afterWords j ω)=some (v,l) := by
  have u:=Set.mem_iInter.mp (Set.mem_iInter.mp h n) j
  obtain ⟨v,_,l,d⟩:=((a.vector n).mem_successes Set.univ _).mp u
  exact ⟨v,l,d⟩

end TapeDraw
end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRowAdvance -/
section
namespace ExactPatternStream.ImplementationProof.TapeDraw
variable {w : ℕ} {S : Type*} [Fintype S]

theorem vector_snoc_read (a : TapeDraw w S) (n : ℕ) (ω : Tape w) (v : Fin n→S) (k : ℕ)
    (past : (a.vector n).read ω=some (v,k)) (x : S) (d : ℕ)
    (next : a.read (afterWords k ω)=some (x,d)) :
    (a.vector (n+1)).read ω=some (Fin.snoc v x,k+d) := by
  induction n generalizing ω k with
  | zero =>
    have hk : k=0 := by simpa [vector,unique] using congrArg (Option.map Prod.snd) past.symm
    subst k
    have shift : afterWords 0 ω=ω := by ext j; simp [afterWords]
    rw [shift] at next
    rw [vector_read_succ,next]
    simp only [vector,unique,Option.map_some,Option.some.injEq,Prod.mk.injEq,Nat.zero_add,Nat.add_zero,and_true]
    funext j
    fin_cases j
    simp [Fin.snoc_zero]
  | succ n ih =>
    rw [vector_read_succ] at past
    cases h : a.read ω with
    | none => simp [h] at past
    | some first =>
      obtain ⟨y,i⟩:=first
      simp only [h] at past
      cases tail : (a.vector n).read (afterWords i ω) with
      | none => simp [tail] at past
      | some rem =>
        obtain ⟨vs,j⟩:=rem
        simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at past
        obtain ⟨rfl,rfl⟩:=past
        have shift : afterWords j (afterWords i ω)=afterWords (i+j) ω := by
          ext z; simp [afterWords,Nat.add_assoc]
        have step:=ih (afterWords i ω) vs j tail (by rw [shift]; exact next)
        rw [vector_read_succ,h]
        simp [step,Fin.cons_snoc_eq_snoc_cons,Nat.add_assoc]

end ExactPatternStream.ImplementationProof.TapeDraw
end

/- Stage.SeedRowPauseCanonical -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem pause_canonical_level {Q : Program} {entry w σ m pR g bank paused : ℕ} [NeZero pR]
    (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr)
    (hf : hashPrime (hashB σ m) ≤ 2^w) (rf : pR ≤ 2^w) :
    let p := hashPrime (hashB σ m)
    let n := blockLen σ m
    let h := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := h.prod h
    let row := pair.vector n
    let full := filledSeedDraw σ m pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    ∀ (caller c : Config w) (s : Packed) (i : Fin (m+2)) (L : ℕ)
      (x : ZMod pR) (kR : ℕ) (v : Fin i.val → _) (kRows : ℕ) (R : Finset ℕ),
      let k := hashRounds L (hashB σ m)
      c.pc=entry → View c p g n k s → (∀ j < 18, c.mem (bank+j)=caller.mem j) →
      18 ≤ bank → bank+18 ≤ paused → paused+18 ≤ s.addr →
      k ≤ n → 2*n < 2^w → 2*g < 2^w → (p*p)^g ≤ 2^w → s.used < g → s.value < (p*p)^s.used →
      (∀ a < 18, a ∈ R) → (∀ a < 18, paused+a ∈ R) →
      (∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+k → a ∈ R ∧ a+1 < 2^w) →
      c.written ⊆ R → c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
      (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
      let next := (List.ofFn (levelSeed (full.run ω).1.1 i.val L)).foldl
        (fun st xy => st.push g (p*p) (digit xy)) s
      ∃ t kNew vNew, let d := run Q ω c t
        d.pc=entry+67 ∧ (full.run ω).1.2=x ∧
        (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧ d.coinPos=kR+kNew ∧
        (∀ j < 18, d.mem j=caller.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
        (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
        (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
        d.input=c.input ∧ d.output=c.output ∧ ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  intro p n h residual pair row full ω ready caller c s i L x kR v kRows R k pc view oldRegs
    low split after keep count grp cap used val fixed localBank room old cursor draw previous next
  obtain ⟨vals,l,current⟩ := pair.base.ready_read ready n c.coinPos
  have shift : afterWords c.coinPos ω=afterWords kRows (afterWords kR ω) := by
    rw [cursor]; ext j; simp [afterWords,Nat.add_assoc]
  obtain ⟨rx,segment⟩ := sampled_level_seed σ m pR w hf rf ω x kR i v kRows L vals l
    keep draw previous (shift ▸ current)
  have head : row.base.read (afterWords kRows (afterWords kR ω))=some (vals,l) := by
    simpa only [row,FilledDraw.vector_base,←shift] using current
  have progress := row.base.vector_snoc_read i.val (afterWords kR ω) v kRows previous vals l head
  have interpret : kept s g k (List.ofFn vals)=next := by
    change ((List.ofFn vals).take k).foldl (fun st xy => st.push g (p*p) (digit xy)) s=_
    rw [segment]
  obtain ⟨t,exit,regs,addr,left,active,heap,cur,inp,out,foot⟩ :=
    row_pauses_for_training contains save restore hf (hashPrime_prime _).two_le ω caller c pc s view
      oldRegs low split after keep count grp cap used val R fixed localBank room old vals l current
  rw [interpret] at addr left active heap
  exact ⟨t,kRows+l,Fin.snoc v vals,exit,rx,progress,
    cur.trans (by rw [cursor,Nat.add_assoc]),regs,addr,left,active,heap,inp,out,foot⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountOperands -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem install_group_count_operands {Q : Program} {w arity u b : ℕ}
    (ω : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 5,Q[c.pc+j]?=groupCountOps[j]?.map Assignment.instr)
    (count : (c.mem 2).toNat=arity) (child : (c.mem 46).toNat=u)
    (width : (c.mem 45).toNat=b) (fits : (arity+2)*u < 2^w) :
    let d := run Q ω c 5
    d.pc=c.pc+5 ∧ (d.mem 0).toNat=(arity+2)*u ∧ (d.mem 2).toNat=b ∧
    (∀ i, 7 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    d.coinPos=c.coinPos ∧ ∀ j ≤ 5,(run Q ω c j).written ⊆ c.written∪Finset.range 7 := by
  let d := run Q ω c 5
  obtain ⟨pc,mem,ins,outs,coins,writes⟩ := reg_circuit Q ω groupCountOps c site
  change d.mem=regEval groupCountOps c.mem at mem
  have av : c.mem 2=BitVec.ofNat w arity := by simp [←count]
  have uv : c.mem 46=BitVec.ofNat w u := by simp [←child]
  have total : d.mem 0=BitVec.ofNat w ((arity+2)*u) := by
    rw [mem]
    simp only [groupCountOps,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,
      Function.update_self,Function.update_of_ne (by decide : (0:ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2:ℕ) ≠ 6),Function.update_of_ne (by decide : (6:ℕ) ≠ 0),
      Function.update_of_ne (by decide : (46:ℕ) ≠ 0),Function.update_of_ne (by decide : (46:ℕ) ≠ 6),
      av,uv,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have width' : d.mem 2=c.mem 45 := by
    rw [mem]
    simp [groupCountOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have frame (i : ℕ) (hi : 7 ≤ i) : d.mem i=c.mem i := by
    rw [mem]
    simp (disch := omega) [groupCountOps,regEval,Assignment.apply,Function.update_of_ne]
  have small : regCells groupCountOps ⊆ Finset.range 7 := by decide
  have bound : d.written ⊆ c.written∪Finset.range 7 := by
    change (run Q ω c groupCountOps.length).written ⊆ _
    rw [writes]
    exact Finset.union_subset_union_right small
  dsimp only
  exact ⟨pc,by rw [total,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],
    (congrArg BitVec.toNat width').trans width,frame,ins,outs,coins,
    fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans bound⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowPlacedSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem setup_row_in_caller {Q : Program} {w p n k base g : ℕ} (ω : Tape w) (c : Config w)
    (code : ∀ j < setup.length, Q[c.pc+j]?=setup[j]?)
    (prime : (c.mem 1).toNat=p) (count : (c.mem 5).toNat=n) (keep : (c.mem 6).toNat=k)
    (ptr : (c.mem 7).toNat=base) (group : (c.mem 9).toNat=g) (cap : p*p < 2^w) :
    let d := run Q ω c 5
    d.pc=c.pc+5 ∧ View d p g n k (initial base c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ a, 18 ≤ a → d.mem a=c.mem a) ∧
      ∀ j ≤ 5, (run Q ω c j).written ⊆ c.written ∪ Finset.range 18 := by
  let z := {c with pc:=0}
  have start : atBase c.pc z=c := by cases c; rfl
  have fall : ∀ I ∈ setup, FallThrough I := by
    intro I mem
    simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> trivial
  obtain ⟨same,pc⟩ := inline_block (base:=c.pc) ω code fall z rfl 5 (by decide)
  rw [start] at same
  obtain ⟨_,image,coin,inp,out,writes⟩ := setup_view ω z rfl prime count keep ptr group cap
  let last := run setup ω z 5
  have endView : View (atBase c.pc last) p g n k (initial base c) := image.frame (by intros; rfl)
  have bounded : (run Q ω c 5).written ⊆ c.written ∪ Finset.range 18 := by rw [same]; exact writes
  dsimp only
  refine ⟨?_,same ▸ endView,?_,?_,?_,?_,fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans bounded⟩
  · rw [same]; exact congrArg (c.pc+·) pc
  · rw [same]; exact coin
  · rw [same]; exact inp
  · rw [same]; exact out
  · intro a ha
    apply BitVec.eq_of_toNat_eq
    rw [same]
    exact image.heap a ha

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowCachedSetup -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem cached_setup_row {Q : Program} {w p n k heap g base : ℕ}
    (ω : ℕ→BitVec w) (c : Config w) (high : 18 ≤ base)
    (site : ∀ j < 8,Q[c.pc+j]?=(cachedSetupCode base)[j]?)
    (prime : (c.mem base).toNat=p) (count : (c.mem (base+1)).toNat=n)
    (group : (c.mem (base+2)).toNat=g) (keep : (c.mem 6).toNat=k) (addr : (c.mem 7).toNat=heap)
    (cap : p*p < 2^w) :
    let d := run Q ω c 8
    d.pc=c.pc+8 ∧ View d p g n k (initial heap c) ∧ d.coinPos=c.coinPos ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ i,18 ≤ i → d.mem i=c.mem i) ∧
      ∀ j ≤ 8,(run Q ω c j).written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c 3
  have prep : ∀ i < (loadParameterOps base).length,Q[c.pc+i]?=(loadParameterOps base)[i]?.map Assignment.instr := by
    intro i hi
    change i < 3 at hi
    rw [site _ (by omega)]
    interval_cases i <;> rfl
  obtain ⟨pcA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω (loadParameterOps base) c prep
  change a.mem=regEval (loadParameterOps base) c.mem at memA
  have pval : a.mem 1=c.mem base := by rw [memA]; simp [loadParameterOps,regEval,Assignment.apply,RegOp.eval]
  have nval : a.mem 5=c.mem (base+1) := by
    rw [memA]; simp (disch := omega) [loadParameterOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have gval : a.mem 9=c.mem (base+2) := by
    rw [memA]; simp (disch := omega) [loadParameterOps,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne]
  have preserved (i : ℕ) (h1 : i ≠ 1) (h5 : i ≠ 5) (h9 : i ≠ 9) : a.mem i=c.mem i := by
    rw [memA]; simp [loadParameterOps,regEval,Assignment.apply,Function.update_of_ne,h1,h5,h9]
  have init : ∀ j < setup.length,Q[a.pc+j]?=setup[j]? := by
    intro j hj
    change j < 5 at hj
    rw [show a.pc=c.pc+3 from pcA,Nat.add_assoc,site _ (by omega)]
    interval_cases j <;> rfl
  let d := run Q ω a 5
  obtain ⟨pcD,view,curD,inD,outD,otherD,foot⟩ := setup_row_in_caller ω a init
    ((congrArg (fun z : BitVec w => z.toNat) pval).trans prime)
    ((congrArg (fun z : BitVec w => z.toNat) nval).trans count)
    ((congrArg (fun z : BitVec w => z.toNat) (preserved 6 (by decide) (by decide) (by decide))).trans keep)
    ((congrArg (fun z : BitVec w => z.toNat) (preserved 7 (by decide) (by decide) (by decide))).trans addr)
    ((congrArg (fun z : BitVec w => z.toNat) gval).trans group) cap
  have image : View d p g n k (initial heap c) := by
    refine ⟨view.modulus,view.unit,view.todo,view.save,view.addr,view.left,view.group,view.active,view.zero,view.radix,?_⟩
    intro i hi
    exact (view.heap i hi).trans (congrArg (fun z : BitVec w => z.toNat) (preserved i (by omega) (by omega) (by omega)))
  have low : Finset.range 18 ⊆ c.written∪Finset.range 18 := Finset.subset_union_right
  have small : regCells (loadParameterOps base) ⊆ Finset.range 18 := by
    change regCells (loadParameterOps 0) ⊆ Finset.range 18
    decide
  have subA : a.written ⊆ c.written∪Finset.range 18 := by
    change a.written=c.written∪regCells (loadParameterOps base) at wrA
    rw [wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans low)
  have finish : run Q ω c 8=d := run_add Q ω c 3 5
  dsimp only
  rw [finish]
  refine ⟨pcD.trans (congrArg (·+5) pcA),image,curD.trans curA,inD.trans inA,outD.trans outA,
    fun i hi => (otherD i hi).trans (preserved i (by omega) (by omega) (by omega)),?_⟩
  intro j hj
  exact (PackedRAM.run_written_mono Q ω c hj).trans (finish ▸ (foot 5 le_rfl).trans (Finset.union_subset subA low))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowResumption -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem resume_packed_row {Q : Program} {w p n k g cache paused : ℕ}
    (ω : ℕ → BitVec w) (c : Config w) (s : Packed) (cacheHigh : 18 ≤ cache)
    (pausedHigh : 18 ≤ paused) (site : ∀ j < 11,Q[c.pc+j]?=(resumeRowCode cache paused)[j]?)
    (prime : (c.mem cache).toNat=p) (count : (c.mem (cache+1)).toNat=n)
    (group : (c.mem (cache+2)).toNat=g) (keep : (c.mem 6).toNat=k) (cap : p*p < 2^w)
    (addr : (c.mem (paused+7)).toNat=s.addr) (left : (c.mem (paused+8)).toNat=g-s.used)
    (value : (c.mem (paused+10)).toNat=s.value) :
    let d := run Q ω c 11
    d.pc=c.pc+11 ∧ View d p g n k {s with mem:=fun a => (c.mem a).toNat} ∧
      d.coinPos=c.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ a,18 ≤ a → d.mem a=c.mem a) ∧
      ∀ j ≤ 11,(run Q ω c j).written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c 8
  have first : ∀ i < 8,Q[c.pc+i]?=(cachedSetupCode cache)[i]? := by
    intro i hi
    rw [site _ (by omega)]
    interval_cases i <;> rfl
  obtain ⟨pcA,view,curA,inA,outA,upperA,writesA⟩ :=
    cached_setup_row ω c cacheHigh first prime count group keep rfl cap
  have finish : ∀ i < (resumeRegisters paused).length,
      Q[a.pc+i]?=(resumeRegisters paused)[i]?.map Assignment.instr := by
    intro i hi
    change i < 3 at hi
    rw [show a.pc=c.pc+8 from pcA,Nat.add_assoc,site _ (by omega)]
    interval_cases i <;> rfl
  let d := run Q ω a 3
  obtain ⟨pcD,memD,inD,outD,curD,writesD⟩ := reg_circuit Q ω (resumeRegisters paused) a finish
  change d.mem=regEval (resumeRegisters paused) a.mem at memD
  have other (i : ℕ) (h7 : i ≠ 7) (h8 : i ≠ 8) (h10 : i ≠ 10) : d.mem i=a.mem i := by
    rw [memD]
    simp [resumeRegisters,regEval,Assignment.apply,Function.update_of_ne,h7,h8,h10]
  have back (i : ℕ) (hi : 18 ≤ i) : d.mem i=c.mem i :=
    (other i (by omega) (by omega) (by omega)).trans (upperA i hi)
  have pausedMem (j : ℕ) : a.mem (paused+j)=c.mem (paused+j) := upperA _ (by omega)
  have image : View d p g n k {s with mem:=fun i => (c.mem i).toNat} := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.modulus
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.unit
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.todo
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.save
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using addr
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using left
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.group
    · rw [memD]; simpa (disch := omega) [resumeRegisters,regEval,Assignment.apply,RegOp.eval,
        Function.update_of_ne,pausedMem] using value
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.zero
    · rw [other _ (by decide) (by decide) (by decide)]; exact view.radix
    · intro i hi; exact congrArg BitVec.toNat (back i hi)
  have same : run Q ω c 11=d := run_add Q ω c 8 3
  have endWrites : d.written ⊆ c.written∪Finset.range 18 := by
    change d.written=a.written∪regCells (resumeRegisters paused) at writesD
    rw [writesD]
    refine Finset.union_subset (writesA 8 le_rfl) (Finset.Subset.trans ?_ Finset.subset_union_right)
    change regCells (resumeRegisters 0) ⊆ Finset.range 18
    decide
  dsimp only
  rw [same]
  exact ⟨pcD.trans (congrArg (·+3) pcA),image,curD.trans curA,inD.trans inA,outD.trans outA,
    back,fun j hj => (PackedRAM.run_written_mono Q ω c hj).trans (same ▸ endWrites)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedCode -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem counted_row_append (pre post : Program) (bank cache paused : ℕ) :
    CountedRowAt (pre++countedRowCode pre.length bank cache paused++post)
      pre.length bank cache paused := by
  let s := (copyBank 0 bank 18).map Assignment.instr
  have sl : s.length=18 := by simp [s]
  let o := groupCountOps.map Assignment.instr
  have ol : o.length=5 := rfl
  let h := (hashRoundCountCode.take 21).map (offsetInstr (pre.length+23))
  have hl : h.length=21 := rfl
  let r := resumeRowCode cache paused
  have rl : r.length=11 := rfl
  let loop := (code.take 31).map (offsetInstr (pre.length+55))
  have loopl : loop.length=31 := rfl
  let a := (copyBank 0 paused 18).map Assignment.instr
  have al : a.length=18 := by simp [a]
  let z := (copyBank bank 0 18).map Assignment.instr
  have zl : z.length=18 := by simp [z]
  have end_s : (pre++s).length=pre.length+18 := by simp only [List.length_append,sl] <;> omega
  have end_o : (pre++s++o).length=pre.length+23 := by simp only [List.length_append,sl,ol] <;> omega
  have end_h : (pre++s++o++h).length=pre.length+44 := by simp only [List.length_append,sl,ol,hl] <;> omega
  have end_r : (pre++s++o++h++r).length=pre.length+55 := by simp only [List.length_append,sl,ol,hl,rl] <;> omega
  have end_loop : (pre++s++o++h++r++loop).length=pre.length+86 := by simp only [List.length_append,sl,ol,hl,rl,loopl] <;> omega
  have end_a : (pre++s++o++h++r++loop++a).length=pre.length+104 := by simp only [List.length_append,sl,ol,hl,rl,loopl,al] <;> omega
  have end_z : (pre++s++o++h++r++loop++a++z).length=pre.length+122 := by simp only [List.length_append,sl,ol,hl,rl,loopl,al,zl] <;> omega
  let Q := pre++countedRowCode pre.length bank cache paused++post
  have cut : Q=pre++s++o++h++r++loop++a++z++post := by simp only [Q,countedRowCode,s,o,h,r,loop,a,z,List.append_assoc]
  constructor
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre) s (o++h++r++loop++a++z++post) j (sl ▸ hj)
    simpa only [List.append_assoc,s,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s) o (h++r++loop++a++z++post) j (ol ▸ hj)
    rw [end_s] at found
    simpa only [List.append_assoc,o,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o) h (r++loop++a++z++post) j (hl ▸ hj)
    rw [end_o] at found
    simpa only [List.append_assoc,h,List.getElem?_map,List.getElem?_take_of_lt hj] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h) r (loop++a++z++post) j (rl ▸ hj)
    rw [end_h] at found
    simpa only [List.append_assoc,r] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r) loop (a++z++post) j (loopl ▸ hj)
    rw [end_r] at found
    simpa only [List.append_assoc,loop,List.getElem?_map,List.getElem?_take_of_lt hj] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r++loop) a (z++post) j (al ▸ hj)
    rw [end_loop] at found
    simpa only [List.append_assoc,a,List.getElem?_map] using found
  · intro j hj
    change Q[_]?=_
    rw [cut]
    have found := inline_append (pre++s++o++h++r++loop++a) z (post) j (zl ▸ hj)
    rw [end_a] at found
    simpa only [List.append_assoc,z,List.getElem?_map] using found

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedEntry -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem enter_counted_row {Q : Program} {w p n g bank cache paused entry arity u b : ℕ}
    (site : CountedRowAt Q entry bank cache paused) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (s : Packed) (low : 46 < bank) (cacheHigh : bank+18 ≤ cache)
    (pausedHigh : bank+18 ≤ paused) (prime : (c.mem cache).toNat=p)
    (count : (c.mem (cache+1)).toNat=n) (group : (c.mem (cache+2)).toNat=g)
    (arityReg : (c.mem 2).toNat=arity) (child : (c.mem 46).toNat=u)
    (width : (c.mem 45).toNat=b) (room : 2*((arity+2)*u+b+4) < 2^w) (cap : p*p < 2^w)
    (addr : (c.mem (paused+7)).toNat=s.addr) (left : (c.mem (paused+8)).toNat=g-s.used)
    (value : (c.mem (paused+10)).toNat=s.value) :
    let a := run Q ω c 18
    let R := c.written∪Finset.Ico bank (bank+18)∪Finset.range 18
    ∃ t, let d := run Q ω c t
      d.pc=entry+55 ∧ View d p g n (hashRounds ((arity+2)*u) b) {s with mem:=fun j => (a.mem j).toNat} ∧
      (∀ j < 18,d.mem (bank+j)=c.mem j) ∧ (∀ j,bank+18 ≤ j → d.mem j=c.mem j) ∧
      d.coinPos=c.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      ∀ j ≤ t,(run Q ω c j).written ⊆ R := by
  intro a R
  obtain ⟨pcA,saved,other,inA,outA,coinA,writesA⟩ :=
    copy_register_bank (src:=0) (dst:=bank) (n:=18) ω c (Or.inl (by omega))
      (by simpa only [pc] using site.saveLearner)
  have aPC : a.pc=entry+18 := pcA.trans (congrArg (·+18) pc)
  have lowA (j : ℕ) (hj : j < bank) : (a.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (other j (Or.inl hj))
  let e := run Q ω a 5
  obtain ⟨pcE,lenE,bE,frameE,inE,outE,coinE,footE⟩ := install_group_count_operands ω a
    (by simpa only [aPC] using site.operands) ((lowA _ (by omega)).trans arityReg)
    ((lowA _ (by omega)).trans child) ((lowA _ (by omega)).trans width) (by omega)
  have ePC : e.pc=entry+23 := pcE.trans (congrArg (·+5) aPC)
  obtain ⟨h,pcH,retain,inH,outH,coinH,frameH,footH⟩ :=
    inline_hash_round_count site.rounds ω e ePC lenE bE room
  let z := run Q ω e h
  have highZ (j : ℕ) (hj : 7 ≤ j) : z.mem j=a.mem j := (frameH j hj).trans (frameE j hj)
  have val (j : ℕ) (hj : bank+18 ≤ j) : (z.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat ((highZ j (by omega)).trans (other j (Or.inr hj)))
  have zPC : z.pc=entry+44 := pcH
  obtain ⟨pcD,img,coinD,inD,outD,frameD,footD⟩ := resume_packed_row ω z s (by omega : 18 ≤ cache)
    (by omega : 18 ≤ paused) (by simpa only [zPC] using site.recover)
    ((val _ cacheHigh).trans prime) ((val _ (by omega)).trans count) ((val _ (by omega)).trans group)
    retain cap ((val _ (by omega)).trans addr) ((val _ (by omega)).trans left) ((val _ (by omega)).trans value)
  have image : View (run Q ω z 11) p g n (hashRounds ((arity+2)*u) b) {s with mem:=fun j => (a.mem j).toNat} :=
    { img with heap := fun j hj => (img.heap j hj).trans (congrArg BitVec.toNat (highZ j (by omega))) }
  have boundA : a.written ⊆ R := by
    intro j hj
    exact Finset.mem_union_left _ (Finset.mem_union.mpr (((writesA j).mp hj).imp_right Finset.mem_Ico.mpr))
  have lowR : Finset.range 7 ⊆ R := (Finset.range_mono (by decide : 7 ≤ 18)).trans Finset.subset_union_right
  have boundE : e.written ⊆ R := (footE 5 le_rfl).trans (Finset.union_subset boundA lowR)
  have boundZ : z.written ⊆ R := (footH h le_rfl).trans (Finset.union_subset boundE lowR)
  have finish : run Q ω c (18+5+h+11)=run Q ω z 11 := by
    rw [run_add Q ω c (18+5+h) 11,run_add Q ω c (18+5) h,run_add Q ω c 18 5]
  refine ⟨18+5+h+11,?_⟩
  dsimp only
  rw [finish]
  refine ⟨pcD.trans (congrArg (·+11) zPC),image,?_,?_,
    coinD.trans (coinH.trans (coinE.trans coinA)),inD.trans (inH.trans (inE.trans inA)),
    outD.trans (outH.trans (outE.trans outA)),?_⟩
  · intro j hj
    exact (frameD _ (by omega)).trans ((highZ _ (by omega)).trans (by simpa only [Nat.zero_add] using saved j hj))
  · intro j hj
    exact (frameD _ (by omega)).trans ((highZ _ (by omega)).trans (other j (Or.inr hj)))
  · intro j hj
    apply (PackedRAM.run_written_mono Q ω c hj).trans
    rw [finish]
    exact (footD 11 le_rfl).trans (Finset.union_subset boundZ Finset.subset_union_right)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.HashRoundCountBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open SoundProof ResidualProof

theorem row_count_condition {σ m g i : ℕ} (arity : g ≤ m+1) :
    g*levelBits σ m i + hashB σ m + 4 ≤ blockLen σ m := by
  let H := Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2
  have width : levelBits σ m i ≤ H := by unfold levelBits; dsimp [H]; split <;> omega
  have inside : g*levelBits σ m i ≤ (m+1)*H := Nat.mul_le_mul arity width
  have spare : hashB σ m+4 ≤ 2*H := by dsimp [H]; omega
  change _ ≤ (m+3)*H
  rw [show m+3=(m+1)+2 by omega,Nat.add_mul]
  omega

theorem promoted_count_room {σ k n w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ n) (hn : 3 ≤ n) (hs : 1 ≤ σ) (bound : σ ≤ n^k)
    (wide : (8*(64*(k+2)+2))*ell n ≤ w) {i : ℕ} (hi : i < topIndex (seededBuild P T s)) :
    let B := seededBuild P T s
    2*(hashInputWidth σ P.length B i+hashB σ P.length+4) < 2^w := by
  let L := lvl (seededBuild P T s) i
  have dim := dimensions (seededF s) (rawStr P) (rawStr T) i hi.le
  have hg := (adjacent (seededF s) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have groupSize : L.g ≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have cap := (width_from_headers hm hmn hn hs bound).1
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact (Nat.mul_le_mul_left 2 (row_count_condition (σ:=σ) (i:=i) groupSize)).trans_lt (cap.trans_le pow)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
end

/- Stage.UniformPhysicalWidths -/
section
namespace ExactPatternStream.ImplementationProof
open MachineProof

theorem uniform_physical_widths (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n P.length σ
      p*p ≤ 2^w ∧ 4*P.length < 2^w ∧
      ∀ j ≤ topIndex (seededBuild P T seed),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T seed) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T seed) i).c)) < 2^w := by
  obtain ⟨offsetWidth,offsets⟩ := count_records_offsets_fit k
  let arithmetic := 2*(64*(k+1)+33)
  let cw := max (max 4 arithmetic) offsetWidth
  refine ⟨cw,?_⟩
  intro σ P T seed hm lengths hn alpha
  let n := T.length
  have more (a : ℕ) (bound : a ≤ cw) : 2^(a*ell n) ≤ 2^(cw*ell n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ bound)
  have arithBound : arithmetic ≤ cw := le_trans (le_max_right 4 arithmetic) (le_max_left ..)
  have clockBound : 4 ≤ cw := le_trans (le_max_left 4 arithmetic) (le_max_left ..)
  have offsetBound : offsetWidth ≤ cw := le_max_right ..
  refine ⟨(residual_square_fits k n P.length σ lengths hn alpha).trans (more _ arithBound),
    ((Nat.mul_le_mul_left 4 lengths).trans_lt (OutputClock.width_cap n)).trans_le (more _ clockBound),?_⟩
  intro j hj
  exact (offsets P T seed hn hm lengths alpha j hj).trans_le (more _ offsetBound)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedNodeWidth -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof

theorem trained_width_product {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    let B := seededBuild P T ω
    (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g := by
  let B := seededBuild P T ω
  change i≤ topIndex B at hi
  change (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g
  induction i with
  | zero =>
    change (lvl (build (seededF ω) (rawStr P) (rawStr T)) 0).w=_
    unfold build; rw [buildFrom]; dsimp only
    split_ifs <;> simp [lvl,lastLevel]
  | succ i ih =>
    have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i (by omega : i< topIndex B)
    have next : (lvl B (i+1)).w=(lvl B i).w*(lvl B i).g := (parent_facts _ _ _ adj).width
    rw [Finset.prod_range_succ,next,ih (by omega)]

theorem trained_width_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) i).w<2^(4*ell T.length) := by
  let B := seededBuild P T ω
  let n := T.length
  change i≤ topIndex B at hi
  change (lvl B i).w<2^(4*ell n)
  have entire : (∏ j ∈ Finset.range (topIndex B),(lvl B j).g)≤(P.length+1)^3 := by
    simpa [B,seededBuild,rawStr,Level.g] using group_sizes_product (seededF ω) (rawStr P) (rawStr T)
  have prefix_bound : (Finset.range i).prod (fun j=>(lvl B j).g) ≤
      (Finset.range (topIndex B)).prod (fun j=>(lvl B j).g) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hi) (fun j _ _ => by simp [Level.g])
  have word : n+1 ≤ 2^ell n :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have high : ell n>0 := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  calc
    _ = ∏ j ∈ Finset.range i,(lvl B j).g := trained_width_product P T ω i hi
    _ ≤ (P.length+1)^3 := prefix_bound.trans entire
    _ ≤ (2^ell n)^3 := Nat.pow_le_pow_left ((Nat.add_le_add_right hmn 1).trans word) _
    _ < 2^(4*ell n) := by
      rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide : 1<2); omega

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPromotionFit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks SoundProof

theorem promotion_word_fit {σ w : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length ≤ T.length) (word : 4 * ell T.length ≤ w)
    (i : ℕ) (hi : i < topIndex (seededBuild P T ω)) :
    let L := lvl (seededBuild P T ω) i
    L.c + 2 < 2^w ∧ L.w * (L.c + 2) < 2^w ∧
      (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl (seededBuild P T ω) (i+1)).w := by
  let B := seededBuild P T ω
  let L := lvl B i
  have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i hi
  have next : (lvl B (i+1)).w = L.w * (L.c+2) := (parent_facts _ _ _ adj).width
  have small := (trained_width_fits P T ω hmn (i+1) hi).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) word)
  change (lvl B (i+1)).w < 2^w at small
  rw [next] at small
  have pos : 0 < L.w := by
    change 0 < (lvl B i).w
    rw [trained_width_product P T ω i hi.le]
    exact Finset.prod_pos fun j _ => by simp [Level.g]
  refine ⟨(Nat.le_mul_of_pos_left _ pos).trans_lt small, small, ?_⟩
  change (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl B (i+1)).w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact next.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.RecordArenaArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem arena_address_margin (old registerWidth L registers reserve bits : ℕ)
    (lpos : 1≤ L) (regs : registers<2^registerWidth)
    (seed : reserve<17*(old*L)) (data : bits<2^(old*L)) :
    let w := arenaWordFactor old registerWidth*L
    4*L≤ w ∧ 0< w ∧ 2<2^w ∧ 2^(old*L)≤2^w ∧
      registers+reserve+1+(bits+w-1)/w+1<2^w := by
  let D := max (old+5) (max registerWidth 4)
  let w := (D+3)*L
  let cap := 2^(D*L)
  have reserved : old+5≤ D := le_max_left _ _
  have fourth : 4≤ D := (le_max_right registerWidth 4).trans (le_max_right (old+5) _)
  have minReg : registerWidth≤ D := (le_max_left registerWidth 4).trans (le_max_right (old+5) _)
  have four : 4*L≤ w := Nat.mul_le_mul_right _ (fourth.trans (Nat.le_add_right D 3))
  have positive : 0< w := Nat.mul_pos (by omega) lpos
  have capPos : 0< cap := Nat.pow_pos (by decide)
  have grow : old*L+5≤ D*L := by
    have hw := Nat.mul_le_mul_right L reserved
    rw [Nat.add_mul] at hw
    omega
  have capLarge : 8*cap≤2^w := by
    have exponents : D*L+3≤ w := by
      dsimp [w]
      rw [Nat.add_mul]
      omega
    calc
      8*cap = 2^(D*L+3) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) exponents
  have oldCap : 2^(old*L)≤ cap := Nat.pow_le_pow_right (by decide) (by omega)
  have capFit : cap≤2^w := (Nat.le_mul_of_pos_left cap (by decide)).trans capLarge
  have big : 2<2^w := by
    have lower : 4≤ w := (Nat.le_mul_of_pos_right 4 lpos).trans four
    exact (show 2<2^4 by decide).trans_le (Nat.pow_le_pow_right (by decide) lower)
  have room : reserve< cap := calc
    reserve < 17*(old*L) := seed
    _ ≤ 17*2^(old*L) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 32*2^(old*L) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(old*L+5) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
    _ ≤ cap := Nat.pow_le_pow_right (by decide) grow
  have regsFit : registers< cap := regs.trans_le (Nat.pow_le_pow_right (by decide)
    (minReg.trans (Nat.le_mul_of_pos_right _ lpos)))
  have bitsFit : bits< cap := data.trans_le oldCap
  have round : (bits+w-1)/w≤ bits := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [Nat.succ_mul]
    have help := Nat.le_mul_of_pos_right bits positive
    omega
  refine ⟨four,positive,big,oldCap.trans capFit,?_⟩
  change registers+reserve+1+(bits+w-1)/w+1<2^w
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.RecordArenaWidth -/
section
namespace ExactPatternStream.PackedRAM
open ImplementationProof

theorem uniform_record_arena_width (k registers : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let m := P.length
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n m σ
      let B := seededBuild P T seed
      let bits := fun j => ∑ i ∈ Finset.range j,
        ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
      p*p ≤ 2^w ∧ 4*m<2^w ∧ 0< w ∧ 2<2^w ∧
      (∀ j ≤ topIndex B, bits j<2^w ∧ ∀ group : ℕ,
        let base := recordsBaseAfterSeeds registers (68*bigL σ m) group
        base+(bits j+w-1)/w+1<2^w) ∧
      ∀ i< topIndex B,
        2*i<2^w ∧ (lvl B i).c<2^w ∧ (countHeader (lvl B i).c).length ≤ w := by
  obtain ⟨C,old⟩ := uniform_physical_widths k
  let cw := arenaWordFactor C (ell registers)
  refine ⟨cw,?_⟩
  intro σ P T seed hm hmn hn hσ
  let m := P.length
  let n := T.length
  let L := ell n
  let w := cw*L
  let p : ℕ := residualPrime n m σ
  let B := seededBuild P T seed
  let bits := fun j => ∑ i ∈ Finset.range j,
    ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
  change m ≤ n at hmn
  change 3 ≤ n at hn
  have lpos : 1 ≤ L := MainProof.ell_pos n
  obtain ⟨prime,clock,offset⟩ := old P T seed hm hmn hn hσ
  change p*p ≤ 2^(C*L) at prime
  have ppos : 0< p := (residualPrime n m σ).property.pos
  have logCap : 4*bigL σ m< C*L := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (residualPrime_bounds k n m σ hmn hn hσ).1.trans_le
      ((Nat.le_mul_of_pos_left p ppos).trans prime)
  have seedCap : 68*bigL σ m<17*(C*L) := by omega
  have regs := MainProof.lt_pow_ell registers
  have widths (j : ℕ) (hj : j ≤ topIndex B) :=
    arena_address_margin C (ell registers) L registers (68*bigL σ m) (bits j)
      lpos regs seedCap (offset j hj)
  obtain ⟨four,pos,big,extend,_⟩ := widths 0 (Nat.zero_le _)
  change 4*L ≤ w at four
  refine ⟨prime.trans extend,clock.trans_le extend,pos,big,?_,?_⟩
  · intro j hj
    refine ⟨(offset j hj).trans_le extend,?_⟩
    intro group
    have cap := (widths j hj).2.2.2.2
    change registers+68*bigL σ m+1+(bits j+w-1)/w+1 < 2^w at cap
    have frac : (68*bigL σ m)/group ≤ 68*bigL σ m := Nat.div_le_self (68*bigL σ m) group
    change registers+(68*bigL σ m)/group+1+(bits j+w-1)/w+1<2^w
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left frac registers) 1) _) 1).trans_lt cap
  · intro i hi
    change i < topIndex B at hi
    have dimensions := SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i hi.le
    have depth : topIndex B ≤ m+2 := by simpa [B,m,seededBuild,rawStr] using dimensions.2.1
    have loop_bound (j h m₀ n₀ : ℕ) (h₁ : j < h) (h₂ : h ≤ m₀+2)
        (h₃ : m₀ ≤ n₀) (h₄ : 3 ≤ n₀) : 2*j ≤ 4*n₀ := by omega
    have loops := loop_bound i (topIndex B) m n hi depth hmn hn
    have count := (promotion_word_fit P T seed hmn four i hi).1
    change (lvl B i).c+2 < 2^w at count
    refine ⟨(loops.trans_lt (OutputClock.width_cap n)).trans_le
      (Nat.pow_le_pow_right (by decide) four),(Nat.le_add_right _ 2).trans_lt count,?_⟩
    have span := (SoundProof.adjacent (seededF seed) (rawStr P) (rawStr T) i hi).span
    have limit : (lvl B i).c+2 ≤ n+1 := by
      have level : (lvl B i).P.length ≤ m+1 := by
        simpa [B,m,seededBuild,rawStr] using dimensions.2.2
      exact span.trans (level.trans (Nat.succ_le_succ hmn))
    have field : Nat.clog 2 ((lvl B i).c+2) ≤ L :=
      (Nat.clog_mono_right 2 limit).trans (le_max_right _ _)
    change (countHeader (lvl B i).c).length ≤ w
    rw [countHeader_len]
    have header_fits (a l u : ℕ) (h₁ : a ≤ l) (h₂ : 4*l ≤ u) (h₃ : 1 ≤ l) : 2*a+1 ≤ u := by omega
    exact header_fits _ _ _ field four lpos

end ExactPatternStream.PackedRAM
end

/- Stage.SeedSamplerWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_sampler_width (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      ∀ w, C*ell T.length ≤ w →
      let q := hashQ (hashB σ P.length)
      let p := hashPrime (hashB σ P.length)
      let group := w/(2*q)
      0 < w ∧ 2*blockLen σ P.length < 2^w ∧ p ≤ 2^w ∧ p*p < 2^w ∧
      0 < group ∧ 2*group < 2^w ∧ (p*p)^group ≤ 2^w ∧
      recordsBaseAfterSeeds registers (68*bigL σ P.length) group < 2^w := by
  obtain ⟨D,arena⟩ := uniform_record_arena_width k registers
  let A := 8*(64*(k+2)+2)
  refine ⟨max D A,?_⟩
  intro σ P T seed hm lengths hn alpha w wide q p group
  let n := T.length
  have fromA : A*ell n ≤ w := (Nat.mul_le_mul_right _ (le_max_right D A)).trans wide
  have fromD : D*ell n ≤ w := (Nat.mul_le_mul_right _ (le_max_left D A)).trans wide
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) fromA
  have sym : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  obtain ⟨count,pos,bits,prime,square⟩ := width_from_headers hm lengths hn sym alpha
  change 2*q < A*ell n at bits
  have field := bits.trans_le fromA
  obtain ⟨gp,signed,digits,_⟩ := word_groups p q w 0 pos field.le prime
  have address := ((arena P T seed hm lengths hn alpha).2.2.2.2.1 0 (Nat.zero_le _)).2 group
  let base := recordsBaseAfterSeeds registers (68*bigL σ P.length) group
  have baseFits : base < 2^(D*ell n) := ((Nat.le_add_right base _).trans (Nat.le_succ _)).trans_lt address
  exact ⟨(Nat.zero_le _).trans_lt field,count.trans_le grow,
    prime.trans (Nat.pow_le_pow_right (by decide) (by omega : q ≤ w)),by
      simpa only [pow_two] using square.trans_le grow,gp,signed,digits,
    baseFits.trans_le (Nat.pow_le_pow_right (by decide) fromD)⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.RealizedSeedCall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem realized_seed_call (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
    ∀ w, C*ell T.length ≤ w →
    let B := seededBuild P T seed
    let p := hashPrime (hashB σ P.length)
    let total := blockLen σ P.length
    let g := w/(2*hashQ (hashB σ P.length))
    let D := fun j => hashRounds (hashInputWidth σ P.length B j) (hashB σ P.length)
    let pairs := 68*bigL σ P.length
    let bits := (pairs/g+1)*w
    let base := recordsBaseAfterSeeds registers pairs g
    ∀ i < topIndex B, ∀ s : Packed, registers ≤ s.addr →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i,D j →
      D i ≤ total ∧ 2*total < 2^w ∧ 0 < g ∧ 2*g < 2^w ∧ (p*p)^g ≤ 2^w ∧
      (∀ a, s.addr ≤ a → g*a ≤ g*s.addr+s.used+D i →
        a ∈ packedArea registers bits w ∧ a+1 < 2^w ∧
        ∀ recordBits, a ∉ guardedRecordArea base recordBits w) ∧
      ∀ xs : List (ZMod p×ZMod p), xs.length=D i → s.used < g → s.value < (p*p)^s.used →
        let t := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
        registers ≤ t.addr ∧ t.used < g ∧ t.value < (p*p)^t.used ∧
          g*t.addr+t.used=g*registers+∑ j ∈ Finset.range (i+1),D j := by
  obtain ⟨C,limits⟩ := seed_sampler_width k registers
  refine ⟨C,?_⟩
  intro σ P T seed hm lengths hn alphabet w wide B p total g D pairs bits base i live s low pos
  obtain ⟨hw,ct,_,_,gp,sg,digits,endFit⟩ := limits P T seed hm lengths hn alphabet w wide
  have index : (lvl B i).i=i := (SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i live.le).1
  have keep := (SoundProof.seed_fits P T seed live).2
  change hashRounds ((lvl B i).g*levelBits σ P.length (lvl B i).i) (hashB σ P.length) ≤ total at keep
  rw [index] at keep
  refine ⟨keep,ct,gp,sg,digits,seed_sampler_room P T seed hm i live s hw gp low pos endFit,?_⟩
  intro xs count used value t
  obtain ⟨offset,mono,u,v⟩ := s.fold_position g (p*p) (xs.map digit) used value (by
    intro z hz
    obtain ⟨xy,_,rfl⟩ := List.mem_map.mp hz
    exact digit_lt xy)
  simp only [List.foldl_map,List.length_map] at offset mono u v
  refine ⟨low.trans mono,u,v,?_⟩
  rw [Finset.sum_range_succ,←Nat.add_assoc,←pos,←count]
  exact offset

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedLevelInvocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem run_realized_row (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ w pR entry bank paused : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k) (wide : C*ell T.length ≤ w)
    (hf : hashPrime (hashB σ P.length) ≤ 2^w) (rf : pR ≤ 2^w)
    (Q : Program) (contains : AtBoundary Q code entry 31)
    (save : ∀ j < 18, Q[entry+31+j]?=(copyBank 0 paused 18)[j]?.map Assignment.instr)
    (restore : ∀ j < 18, Q[entry+31+18+j]?=(copyBank bank 0 18)[j]?.map Assignment.instr),
    let p := hashPrime (hashB σ P.length)
    let n := blockLen σ P.length
    let g := w/(2*hashQ (hashB σ P.length))
    let pairs := 68*bigL σ P.length
    let arena := packedArea registers ((pairs/g+1)*w) w
    let record := recordsBaseAfterSeeds registers pairs g
    let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := one.prod one
    let row := pair.vector n
    let full := filledSeedDraw σ P.length pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    let seed := (full.run ω).1.1
    let B := seededBuild P T seed
    let L := hashInputWidth σ P.length B
    let D := fun j => hashRounds (L j) (hashB σ P.length)
    ∀ (caller c : Config w) (s : Packed) (i : Fin (P.length+2)) (x : ZMod pR)
      (kR : ℕ) (v : Fin i.val → _) (kRows : ℕ),
    let R := c.written ∪ Finset.range 18 ∪ Finset.Ico paused (paused+18) ∪ arena
    let xs := List.ofFn (levelSeed seed i.val (L i.val))
    let next := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
    i.val < topIndex B → c.pc=entry → View c p g n (D i.val) s →
    (∀ j < 18, c.mem (bank+j)=caller.mem j) →
    18 ≤ bank → bank+18 ≤ paused → paused+18 ≤ registers →
    registers ≤ s.addr → s.used < g → s.value < (p*p)^s.used →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i.val,D j →
    c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
    (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
    ∃ t kNew vNew, let d := run Q ω c t
      d.pc=entry+67 ∧ (full.run ω).1.2=x ∧
      (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧ d.coinPos=kR+kNew ∧
      (∀ j < 18, d.mem j=caller.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
      (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
      (∀ a, paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
      registers ≤ next.addr ∧ next.used < g ∧ next.value < (p*p)^next.used ∧
      g*next.addr+next.used=g*registers+∑ j ∈ Finset.range (i.val+1),D j ∧
      (∀ bits a, a ∈ guardedRecordArea record bits w → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ ∀ j ≤ t, (run Q ω c j).written ⊆ R := by
  obtain ⟨C,limits⟩ := realized_seed_call k registers
  refine ⟨C,?_⟩
  intro σ w pR entry bank paused inst P T hm lengths hn alphabet wide hf rf Q contains save restore
    p n g pairs arena record one residual pair row full ω ready seed B L D caller c s i x
    kR v kRows R xs next live pc image regs low split bankEnd start used value offset cursor drawn prev
  obtain ⟨keep,count,_,group,cap,room,advance⟩ :=
    limits P T seed hm lengths hn alphabet w wide i.val live s start offset
  have num : xs.length=D i.val := List.length_ofFn
  obtain ⟨lo,us,val,pos⟩ := advance xs num used value
  have fixed (a : ℕ) (ha : a < 18) : a ∈ R := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr ha)))
  have localBank (a : ℕ) (ha : a < 18) : paused+a ∈ R := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  have scan (a : ℕ) (ha : s.addr ≤ a) (hb : g*a ≤ g*s.addr+s.used+D i.val) :
      a ∈ R ∧ a+1 < 2^w := by
    obtain ⟨mem,fit,_⟩ := room a ha hb
    exact ⟨Finset.mem_union_right _ mem,fit⟩
  obtain ⟨t,kNew,vNew,exit,rx,progress,newCursor,back,addr,left,active,heap,inp,out,foot⟩ :=
    pause_canonical_level contains save restore hf rf ω ready caller c s i (L i.val) x kR v kRows R
      pc image regs low split (bankEnd.trans start) keep count group cap used value fixed localBank scan
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_left)
      cursor drawn prev
  refine ⟨t,kNew,vNew,exit,rx,progress,newCursor,back,addr,left,active,heap,lo,us,val,pos,?_,inp,out,foot⟩
  intro bits a inside
  have ge : record ≤ a := (packed_area_interval.mp inside).1
  have ar : registers ≤ record := (Nat.le_add_right registers _).trans (Nat.le_succ _)
  have above := bankEnd.trans (ar.trans ge)
  have outside : a < s.addr ∨ g*s.addr+s.used+D i.val < g*a := by
    by_contra! h
    exact (room a h.1 h.2).2.2 bits inside
  have stable : next.mem a=s.mem a := by
    have unchanged := s.fold_frame g (p*p) a (xs.map digit) used
      (by simpa only [List.length_map,num] using outside)
    simpa only [List.foldl_map] using unchanged
  apply BitVec.eq_of_toNat_eq
  exact (heap a above).trans (stable.trans (image.heap a (by omega)).symm)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedCountedPromotion -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM

theorem counted_realized_level_next (k registers : ℕ) :
    ∃ C : ℕ, ∀ {σ w pR bank cache paused : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (hm : 1 ≤ P.length) (lengths : P.length ≤ T.length)
    (hn : 3 ≤ T.length) (alphabet : σ ≤ T.length^k) (wide : C*ell T.length ≤ w)
    (hf : hashPrime (hashB σ P.length) ≤ 2^w) (rf : pR ≤ 2^w) (pre post : Program),
    let p := hashPrime (hashB σ P.length)
    let g := w/(2*hashQ (hashB σ P.length))
    let pairs := 68*bigL σ P.length
    let n := blockLen σ P.length
    let Q := pre++countedRowCode pre.length bank cache paused++post
    let one := FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let residual := FilledDraw.fill (TapeDraw.word (fieldWord pR w rf))
    let pair := one.prod one
    let row := pair.vector n
    let full := filledSeedDraw σ P.length pR w hf rf
    ∀ (ω : Tape w), ω ∈ pair.base.ready →
    let seed := (full.run ω).1.1
    let B := seededBuild P T seed
    let L := hashInputWidth σ P.length B
    let D := fun j => hashRounds (L j) (hashB σ P.length)
    ∀ (c : Config w) (i : Fin (P.length+2)) (x : ZMod pR) (kR : ℕ)
      (v : Fin i.val → _) (kRows : ℕ),
    let free := (c.mem (paused+8)).toNat
    let s : Packed := ⟨(c.mem (paused+7)).toNat,g-free,(c.mem (paused+10)).toNat,
      fun u => ((run Q ω c 18).mem u).toNat⟩
    let xs := List.ofFn (levelSeed seed i.val (L i.val))
    let next := xs.foldl (fun st xy => st.push g (p*p) (digit xy)) s
    let arena := packedArea registers ((pairs/g+1)*w) w
    let record := recordsBaseAfterSeeds registers pairs g
    let R := c.written∪Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena
    i.val < topIndex B → c.pc=pre.length → 46 < bank → bank+18 ≤ cache →
    bank+18 ≤ paused → paused+18 ≤ registers →
    (c.mem cache).toNat=p → (c.mem (cache+1)).toNat=n → (c.mem (cache+2)).toNat=g →
    (c.mem 2).toNat=(lvl B i.val).c → (c.mem 46).toNat=levelBits σ P.length i.val →
    (c.mem 45).toNat=hashB σ P.length → 0 < free → free ≤ g →
    registers ≤ s.addr → s.value < (p*p)^s.used →
    g*s.addr+s.used=g*registers+∑ j ∈ Finset.range i.val,D j →
    c.coinPos=kR+kRows → residual.base.read ω=some (x,kR) →
    (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
    ∃ t kNew vNew, let d := run Q ω c t
      d.pc=pre.length+122 ∧ (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧
      d.coinPos=kR+kNew ∧ (∀ j < 18,d.mem j=c.mem j) ∧ (d.mem (paused+7)).toNat=next.addr ∧
      (d.mem (paused+8)).toNat=g-next.used ∧ (d.mem (paused+10)).toNat=next.value ∧
      (∀ a,paused+18 ≤ a → (d.mem a).toNat=next.mem a) ∧
      registers ≤ next.addr ∧ next.used < g ∧ next.value < (p*p)^next.used ∧
      g*next.addr+next.used=g*registers+∑ j ∈ Finset.range (i.val+1),D j ∧
      (∀ bits a,a ∈ guardedRecordArea record bits w → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ (∀ j ≤ t,(run Q ω c j).written ⊆ R) ∧
      ∀ j ≤ t, ∀ a ∉ Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena,
        (run Q ω c j).mem a=c.mem a := by
  obtain ⟨C,runRow⟩ := run_realized_row k registers
  obtain ⟨A,width⟩ := seed_sampler_width k registers
  let K := 8*(64*(k+2)+2)
  refine ⟨max (max C A) K,?_⟩
  intro σ w pR bank cache paused inst P T hm lengths hn alphabet wide hf rf pre post
    p g pairs n Q one residual pair row full ω ready seed B L D c i x kR v kRows free s xs next
    arena record R live pc low cacheHigh pausedHigh reserved prime count group arity child widthReg freePos freeMax
    start value offset cursor residualRead previousRows
  have both : (max C A)*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_left _ K)).trans wide
  have countWide : K*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_right (max C A) K)).trans wide
  have oldWide : C*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_left C A)).trans both
  have newWide : A*ell T.length ≤ w := (Nat.mul_le_mul_right _ (le_max_right C A)).trans both
  obtain ⟨_,_,_,square,_⟩ := width P T seed hm lengths hn alphabet w newWide
  have hs : 1 ≤ σ := by
    have h := (P[0]' (by omega)).isLt
    omega
  have room := promoted_count_room P T seed hm lengths hn hs alphabet countWide live
  have site := counted_row_append pre post bank cache paused
  have vacant : free=g-s.used := by change free=g-(g-free); omega
  let clean : Config w := {c with written:=∅}
  have restore : withPriorWrites c.written clean=c := by simp [clean,withPriorWrites]
  have replay (u : ℕ) : run Q ω c u=withPriorWrites c.written (run Q ω clean u) := by
    conv_lhs => rw [←restore]
    exact run_prior Q ω _ _ u
  have initialHeap : (run Q ω clean 18).mem=(run Q ω c 18).mem := by rw [replay 18]; rfl
  obtain ⟨setup,loc,image,saved,above,coins,ins,outs,early⟩ := enter_counted_row site ω clean pc s low cacheHigh pausedHigh
    prime count group arity child widthReg room square rfl vacant rfl
  rw [initialHeap] at image
  let entry := run Q ω clean setup
  have inv : View entry p g n (D i.val) s := image
  obtain ⟨t,kNew,vNew,exit,_,newRows,newCur,back,addr,left,active,heap,nextAddr,nextUsed,nextVal,pos,recordKeep,inD,outD,foot⟩ :=
    runRow P T hm lengths hn alphabet oldWide hf rf Q site.scan site.suspend site.returnLearner ω ready
      clean entry s i x kR v kRows live loc inv saved (by omega) pausedHigh reserved start
      (show g-free < g by omega) value offset (coins.trans cursor) residualRead previousRows
  let localR := entry.written ∪ Finset.range 18 ∪ Finset.Ico paused (paused+18) ∪ arena
  let region := Finset.Ico bank (bank+18)∪Finset.range 18∪Finset.Ico paused (paused+18)∪arena
  have savedArea : entry.written ⊆ Finset.Ico bank (bank+18)∪Finset.range 18 := by
    simpa only [clean,Finset.empty_union] using early setup le_rfl
  have mid : entry.written∪Finset.range 18 ⊆ Finset.Ico bank (bank+18)∪Finset.range 18 :=
    Finset.union_subset savedArea Finset.subset_union_right
  have area : localR ⊆ region := Finset.union_subset_union_left (Finset.union_subset_union_left mid)
  have own (j : ℕ) (hj : j ≤ setup+t) : (run Q ω clean j).written ⊆ region := by
    apply (PackedRAM.run_written_mono Q ω clean hj).trans
    rw [run_add]
    exact (foot t le_rfl).trans area
  have regionIn : region ⊆ R :=
    Finset.union_subset_union_left (Finset.union_subset_union_left
      (Finset.union_subset_union_left Finset.subset_union_right))
  have prevIn : c.written ⊆ R :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  refine ⟨setup+t,kNew,vNew,?_⟩
  dsimp only
  rw [replay (setup+t),run_add]
  refine ⟨exit.trans (by omega),newRows,newCur,back,addr,left,active,heap,nextAddr,nextUsed,nextVal,pos,?_,inD.trans ins,outD.trans outs,?_,?_⟩
  · intro bits a mem
    have ge : record ≤ a := (packed_area_interval.mp mem).1
    have startRec : registers ≤ record := (Nat.le_add_right registers _).trans (Nat.le_succ _)
    exact (recordKeep bits a mem).trans (above a (by omega))
  · intro j hj
    rw [replay]
    exact Finset.union_subset ((own j hj).trans regionIn) prevIn
  · intro j hj a away
    rw [replay]
    exact run_mem_of_unwritten Q ω clean j a (fun h => away (own j hj h))

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.TrainedScannedParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem scanned_parent_append (pre post : Program) :
    ScannedParentAt (pre++scannedParentCode pre.length++post) pre.length := by
  let A:=keepScanProbe.map Assignment.instr
  let S:=scannedLearnedCode (pre.length+4)
  let R:=restoreScanProbe.map Assignment.instr
  let F:=trainedFullParentCode (pre.length+2147)
  have al : A.length=4:=rfl
  have sl : S.length=2138:=rfl
  have rl : R.length=5:=rfl
  have fl : F.length=134:=rfl
  constructor
  · intro j hj
    have eq:=inline_append pre A (S++R++F++post) j (al.symm ▸ hj)
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · have eq:=scanned_learned_append (pre++A) (R++F++post)
    rw [List.length_append,al] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S) R (F++post) j (rl.symm ▸ hj)
    rw [List.length_append,List.length_append,al,sl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S++R) F post j (fl.symm ▸ hj)
    rw [List.length_append,List.length_append,List.length_append,al,sl,rl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem trained_parent_address_bounds (k : ℕ) : ∃ C : ℕ,2048*(k+1)≤ C ∧ ∀ {σ w : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length →
    σ≤ T.length^k → C*ell T.length≤ w → ∀ j,j< topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let off:=trainedPayloadStart σ m n B j
    let cap:=countHashBits σ m j (lvl B j).c
    off+2*cap<2^w ∧ ∀ g,recordsBaseAfterSeeds 512 (68*bigL σ m) g+(off+2*cap)/w+1<2^w := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let M:=max A (2048*(k+1))
  have enough : 2048*(k+1)≤ M:=le_max_right A _
  refine ⟨M+2,by omega,?_⟩
  intro σ w P T seed hm mn hn alphabet wide j live m n B off cap
  let u:=M*ell n
  have epos:=MainProof.ell_pos n
  have uWide : u+2≤ w:=by change (M+2)*ell n≤ w at wide;rw [Nat.add_mul] at wide;dsimp [u];omega
  have spare : 4*(2^u)≤2^w:=by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at p;omega
  have bound : trainedHeapBits σ m n B (j+1)<2^u:=
    (offsets P T seed hn hm mn alphabet (j+1) live).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left ..)))
  have data : off+2*cap<2^u:=(trained_parent_area_cover σ m n B j).trans_lt bound
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have first:=(first_record_address_bounds (j:=0) hm mn hn σpos alphabet (Nat.zero_le _)
    (Nat.mul_le_mul_right (ell n) (le_max_right A (2048*(k+1))))).2.2.2.2.2.1
  change 512+68*bigL σ m+1<2^u at first
  refine ⟨by omega,?_⟩
  intro g
  have a:=Nat.div_le_self (68*bigL σ m) g
  have b:=Nat.div_le_self (off+2*cap) w
  unfold recordsBaseAfterSeeds
  omega

theorem trained_parent_space (k cw : ℕ) : ∃ K : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ height,height≤ topIndex (seededBuild P T seed) → ∀ c : Config (cw*ell T.length),
      c.written⊆trainedParentArena (cw*ell T.length) σ P.length T.length (seededBuild P T seed) height →
      (spaceBits (cw*ell T.length) c:ℝ)≤ K*Real.logb 2 T.length*Real.logb 2 (Real.logb 2 T.length) := by
  obtain ⟨S,reserve⟩:=seed_reservation_rate k cw
  obtain ⟨E,records⟩:=count_records_rate k
  obtain ⟨H,word⟩:=MainProof.one_word_cost
  refine ⟨S+E+516*cw*H,?_⟩
  intro σ P T seed hm mn hn alphabet height live c inside
  let n:=T.length
  let m:=P.length
  let w:=cw*ell n
  let pairs:=68*bigL σ m
  let g:=w/(2*hashQ (hashB σ m))
  let bits:=trainedHeapBits σ m n (seededBuild P T seed) height
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hs:=reserve n m σ hn hm mn σpos alphabet
  have hr:=records P T seed hn hm mn alphabet height live
  change (bits:ℝ)≤ _ at hr
  have hw:=mul_le_mul_of_nonneg_left (word n hn) (Nat.cast_nonneg (516*cw))
  have charge:=guarded_arena_charge (c:=c) inside
  change spaceBits w c≤(pairs/g+1)*w+bits+516*w at charge
  calc
    _ ≤ (((pairs/g+1)*w+bits+516*w:ℕ):ℝ) := by exact_mod_cast charge
    _ ≤ _ := by
      change (((pairs/g+1)*w:ℕ):ℝ)≤ _ at hs
      dsimp only [w,n] at hs hr hw ⊢
      push_cast at hs hr hw ⊢
      linarith only [hs,hr,hw]

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeaderFromCountRAM -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

theorem inline_count_width {Q : Program} {entry w count : ℕ}
    (save : ∀ i< saveHeaderArgs.length,Q[entry+i]?=saveHeaderArgs[i]?.map Assignment.instr)
    (logCode : AtBoundary Q clogCode (entry+6) 9)
    (restore : ∀ i< restoreHeaderArgs.length,Q[entry+15+i]?=restoreHeaderArgs[i]?.map Assignment.instr)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (input : (c.mem 12).toNat=count) (room : 4*(count+2)<2^w) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+19 ∧ (d.mem 10).toNat=Nat.clog 2 (count+2) ∧
      d.mem 1=c.mem 1 ∧ d.mem 2=c.mem 2 ∧ d.mem 3=c.mem 3 ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i∉widthPrepCells,d.mem i=c.mem i) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪widthPrepCells := by
  have hw : 0< w := by by_contra! h; simp [show w=0 by omega] at room
  let a := run Q ω c 6
  obtain ⟨pa,ma,ia,oa,ca,wa⟩ := reg_circuit Q ω saveHeaderArgs c (by simpa [loc] using save)
  change a.pc=c.pc+6 at pa
  change a.mem=regEval saveHeaderArgs c.mem at ma
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have sum : (c.mem 12+1+1).toNat=count+2 := by
    rw [BitVec.toNat_add,BitVec.toNat_add,input,one,
      Nat.mod_eq_of_lt (by omega : count+1<2^w),Nat.mod_eq_of_lt (by omega : count+1+1<2^w)]
  have nAt : (a.mem 0).toNat=count+2 := by
    rw [ma]
    simpa [regEval,saveHeaderArgs,Assignment.apply,RegOp.eval] using sum
  obtain ⟨b,⟨u,reach⟩,pb,_,exp,ib,ob,cb,wb,keepb⟩ :=
    inline_clog logCode ω a (pa.trans (by rw [loc])) nAt (by omega) room
  let d := run Q ω b 4
  have pcB : b.pc=entry+15 := pb
  obtain ⟨pd,md,id,od,cd,wd⟩ := reg_circuit Q ω restoreHeaderArgs b (by simpa [pcB] using restore)
  change d.mem=regEval restoreHeaderArgs b.mem at md
  have exponent : Nat.clog 2 (count+2)<2^w :=
    ((Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self (n:=count+2)).le).trans_lt (by omega)
  have restored : d.mem 1=c.mem 1 ∧ d.mem 2=c.mem 2 ∧ d.mem 3=c.mem 3 := by
    simp [md,regEval,restoreHeaderArgs,Assignment.apply,RegOp.eval,
      keepb 43 (by decide),keepb 44 (by decide),keepb 45 (by decide),ma,saveHeaderArgs]
  have full : run Q ω c (6+u+4)=d := by rw [run_add,run_add]; change run Q ω (run Q ω a u) 4=d; rw [reach]
  have frame {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w) (i : ℕ) (hi : i∉regCells ops) :
      regEval ops mem i=mem i := by
    induction ops generalizing mem with
    | nil => rfl
    | cons op ops ih =>
      have apart : i≠op.dst ∧ i∉regCells ops := by simpa [regCells] using hi
      change regEval ops (op.apply mem) i=mem i
      rw [ih _ apart.2]
      exact Function.update_of_ne apart.1 _ _
  have footprint : d.written⊆c.written∪widthPrepCells := by
    change d.written=b.written∪regCells restoreHeaderArgs at wd
    change a.written=c.written∪regCells saveHeaderArgs at wa
    rw [wd]
    rw [wa] at wb
    simpa only [widthPrepCells,←Finset.union_assoc] using Finset.union_subset_union wb (Finset.Subset.refl (regCells restoreHeaderArgs))
  refine ⟨6+u+4,?_⟩
  dsimp only
  rw [full]
  refine ⟨pd.trans (by rw [pcB]; rfl),?_,restored.1,restored.2.1,restored.2.2,
    id.trans (ib.trans ia),od.trans (ob.trans oa),cd.trans (cb.trans ca),?_,?_⟩
  · simp [md,regEval,restoreHeaderArgs,Assignment.apply,RegOp.eval,exp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt exponent]
  · intro i away
    simp only [widthPrepCells,Finset.mem_union,not_or,Finset.mem_range] at away
    rw [md,frame _ _ _ away.2,keepb i (by omega),ma,frame _ _ _ away.1.1]
  · intro s hs
    exact (run_written_mono Q ω c hs).trans (by rw [full]; exact footprint)

theorem count_width_margin {count w : ℕ} (hw : 4≤ w)
    (fits : (countHeader count).length≤ w) : 4*(count+2)<2^w := by
  let d := Nat.clog 2 (count+2)
  have cover : count+2≤2^d := Nat.le_pow_clog (by decide) _
  have h : 2*d+1≤ w := by simpa only [d,countHeader_len] using fits
  have more : d+2< w := by omega
  calc 4*(count+2) ≤ 4*2^d := Nat.mul_le_mul_left _ cover
       _ = 2^(d+2) := by rw [Nat.pow_add,Nat.mul_comm]
       _ < 2^w := Nat.pow_lt_pow_right (by decide) more

end ExactPatternStream.PackedRAM
end

/- Stage.TrainRecordAllocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92TrainRecordAllocation_alloc_prefix_length (pre : Program) : (lemma92TrainRecordAllocation_allocPrefix pre).length=pre.length+55 := by
  simp only [lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocSave,lemma92TrainRecordAllocation_allocArgs,List.length_append,List.length_map,copyBank_length]
  rfl

private theorem lemma92TrainRecordAllocation_header_end_len (pre : Program) : (appendHeaderFromCount pre []).length=pre.length+63 := by
  simp only [appendHeaderFromCount, List.length_append,List.length_nil,List.length_map]
  rfl

private theorem lemma92TrainRecordAllocation_header_concat (pre post : Program) :
    appendHeaderFromCount pre post=appendHeaderFromCount pre []++post := by
  simp only [appendHeaderFromCount,List.append_nil]

theorem alloc_append (pre post : Program) :
    allocateTrainedProgram pre post=allocateTrainedProgram pre []++post := by
  simp only [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post),
    lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) lemma92TrainRecordAllocation_allocRestore,List.append_nil,List.append_assoc]

theorem alloc_end_pc (pre : Program) : (allocateTrainedProgram pre []).length=pre.length+166 := by
  rw [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat,List.length_append,lemma92TrainRecordAllocation_header_end_len,lemma92TrainRecordAllocation_alloc_prefix_length]
  simp only [List.append_nil,lemma92TrainRecordAllocation_allocRestore,List.length_map,copyBank_length]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_capture_length (pre : Program) : (promotionCapturePrefix pre).length=pre.length+10 := by
  rw [promotionCapturePrefix,List.length_append];rfl

theorem promotion_installed_length (pre : Program) : (promotionInstalledPrefix pre).length=pre.length+309 := by
  rw [promotionInstalledPrefix,List.length_append,alloc_end_pc,promotion_capture_length]
  rfl

theorem promotion_scanner_length (pre : Program) : (promotionScannerPrefix pre).length=pre.length+330 := by
  rw [promotionScannerPrefix,List.length_append,promotion_installed_length];rfl

private theorem lemma92PromotionInstallFrame_allocation_starts (pre post : Program) : ∃ tail,allocateTrainedProgram pre post=pre++tail := by
  let front:=pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front ((copyBank 80 0 48).map Assignment.instr++post)=pre++tail
  simp only [appendHeaderFromCount,front,List.append_assoc]
  exact ⟨_,rfl⟩

theorem promote_packed_layout (pre post : Program) :
    let Q:=promotePackedProgram pre post
    let capPre:=promotionCapturePrefix pre
    let init:=allocateTrainedProgram capPre []
    let front:=promotionScannerPrefix pre
    let rest:=enterPromotionScanOps.map Assignment.instr++scannedParentCode front.length++post
    (∀ a<10,Q[pre.length+a]?=capturePromotionOps[a]?.map Assignment.instr) ∧
    Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest) ∧
    (∀ a<21,Q[(promotionInstalledPrefix pre).length+a]?=enterPromotionScanOps[a]?.map Assignment.instr) ∧
    ScannedParentAt Q front.length := by
  intro Q capPre init front rest
  have eq : Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest):=by
    rw [alloc_append]
    simp only [Q,promotePackedProgram,promotionScannerPrefix,promotionInstalledPrefix,rest,front,capPre,init,
      List.append_assoc]
  refine ⟨?_,eq,?_,scanned_parent_append front post⟩
  · intro a ha
    have begins : ∃ tail,Q=pre++capturePromotionOps.map Assignment.instr++tail:=by
      obtain ⟨tail,h⟩ :=lemma92PromotionInstallFrame_allocation_starts capPre (initializeTrainedCode init.length++rest)
      exact ⟨tail,eq.trans h⟩
    obtain ⟨tail,h⟩:=begins
    rw [h]
    simpa only [List.getElem?_map] using inline_append pre (capturePromotionOps.map Assignment.instr) tail a (by exact ha)
  · intro a ha
    have site:=inline_append (promotionInstalledPrefix pre) (enterPromotionScanOps.map Assignment.instr)
      (scannedParentCode front.length++post) a (by exact ha)
    simpa only [Q,front,promotePackedProgram,promotionScannerPrefix,List.append_assoc,List.getElem?_map] using site

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSeedSource -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_seed_pairs_length {σ m : ℕ} (seed : Seeds σ m) (B : List Level) (j : ℕ) :
    (promotionSeedPairs seed B j).length=∑ i∈Finset.range j,hashRounds (hashInputWidth σ m B i) (hashB σ m) := by
  induction j with
  | zero => simp [promotionSeedPairs]
  | succ j ih => simp [promotionSeedPairs,Finset.sum_range_succ,ih]

theorem promotion_machine_width_at_least (k : ℕ) : ∃ cw : ℕ,2048*(k+1)≤ cw ∧ ∀ {σ w : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k → cw*ell T.length≤ w → ∀ j,j< topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let c:=(lvl B j).c
    let off:=trainedPayloadStart σ m n B j
    let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) (w/(2*hashQ (hashB σ m)))
    PromotionMachineLimits w σ m j c off base := by
  obtain ⟨cw,wide,addresses⟩:=trained_parent_address_bounds k
  refine ⟨cw,wide,?_⟩
  intro σ w P T seed hm mn hn alphabet enough j live m n B c off base
  let b:=hashB σ m
  let q:=hashQ b
  let cap:=countHashBits σ m j c
  let D:=hashRounds ((c+2)*levelBits σ m j) b
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have large : 2048*(k+1)*ell n≤ w:=(Nat.mul_le_mul_right _ wide).trans enough
  have aux : (8*(64*(k+2)+2))*ell n≤ w:=(Nat.mul_le_mul_right _ (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans large
  have ep : 1≤ ell n:=MainProof.ell_pos _
  have word4 : 4≤ w:=by
    have a : 0<(k+1)*ell n:=Nat.mul_pos (by omega) ep
    rw [Nat.mul_assoc] at large;omega
  obtain ⟨nfit,_,_,_,_,_,_,_,qpos,qwidth,gpos,gfit,square,_⟩:=parameter_bounds hm mn hn σpos alphabet aux
  have span : c+2≤(lvl B j).P.length:=(adjacent (seededF seed) (rawStr P) (rawStr T) j live).span
  have dim : (lvl B j).P.length≤ m+1:=by
    simpa only [B,m,seededBuild,rawStr,List.length_map] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have cm : c≤ m+1:=by omega
  have cfit : c<2^w:=by change m≤ n at mn;change n<2^w at nfit;omega
  have metadata:=train_record_width (k:=k) (w:=w) j mn alphabet cm
    ((Nat.mul_le_mul_right _ (by omega : 1024*(k+1)≤2048*(k+1))).trans large)
  have hL:=Nat.clog_pos (by decide : 1<2) (show 1< m+σ by dsimp [m];omega)
  have ordinary : 4≤ b:=by have t:=Nat.clog_pos (by decide : 1<2) (show 1< bigL σ m by unfold bigL;omega);dsimp [b,hashB];omega
  have seedBound : q*(2*D)≤ cap:=counted_seed_bits_fit σpos hm B j
  have rd : 2*D≤ q*(2*D):=Nat.le_mul_of_pos_left _ qpos
  obtain ⟨endB,addrAll⟩:=addresses P T seed hm mn hn alphabet enough j live
  change off+2*cap<2^w at endB
  have endA : base+(off+2*cap)/w+1<2^w:=addrAll _
  have div := Nat.div_le_div_right (c:=w) (show off+q*(2*D)≤ off+2*cap by omega)
  refine ⟨word4,metadata,cfit,endB,endA,gpos,gfit,square,?_,?_,qwidth.le,(prime_interval b ordinary).2,seedBound,?_⟩
  · change 2*D<2^w;omega
  · change off+q*(2*D)<2^w;omega
  · change base+(off+q*(2*D))/w+1<2^w;omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionCopyCursors -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem save_promotion_cursor {w : ℕ} {Q : Program} (coins : ℕ→BitVec w) (c : Config w)
    (site : ∀ j<4,Q[c.pc+j]?=savePromotionCursorOps[j]?.map Assignment.instr) :
    let z:=run Q coins c 4
    z.pc=c.pc+4 ∧ z.mem 315=c.mem 202 ∧ z.mem 316=c.mem 203 ∧
      z.mem 45=c.mem 141 ∧ z.mem 46=c.mem 23 ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      z.written=c.written∪regCells savePromotionCursorOps ∧
      ∀ a,a∉regCells savePromotionCursorOps → z.mem a=c.mem a := by
  intro z
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q coins savePromotionCursorOps c site
  change z.mem=regEval savePromotionCursorOps c.mem at mem
  refine ⟨pc,?_,?_,?_,?_,ins,outs,co,wr,?_⟩
  all_goals rw [mem]
  all_goals first | (intro a ha; exact regEval_preserves _ _ _ ha) | simp [savePromotionCursorOps,regEval,Assignment.apply,RegOp.eval]

private theorem lemma92PromotionCopyCursors_cursor_pair_index {w g k : ℕ} (grp addr free origin : BitVec w)
    (group : grp.toNat=g) (start : origin.toNat=512) (lower : 512≤ addr.toNat)
    (slots : free.toNat≤ g) (pos : g*addr.toNat+(g-free.toNat)=g*512+k) (room : k<2^w) :
    (grp*(addr-origin)+(grp-free)).toNat=k := by
  have len:=retained_length_from_cursor lower slots pos
  have diff : (addr-origin).toNat=addr.toNat-512:=by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,start];exact lower),start]
  have rest : (grp-free).toNat=g-free.toNat:=by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,group];exact slots),group]
  rw [BitVec.toNat_add,BitVec.toNat_mul,group,diff,rest,Nat.mod_eq_of_lt (show g*(addr.toNat-512)<2^w by omega),
    len,Nat.mod_eq_of_lt room]

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

theorem promotion_copy_from_cursors {w p g b base off k D : ℕ} {Q : Program}
    (coins : ℕ→BitVec w) (c : Config w)
    (site : ∀ j<24,Q[c.pc+j]?=promotionCopyCursorOps[j]?.map Assignment.instr)
    (ph : (c.mem 192).toNat=p) (group : (c.mem 194).toNat=g) (hash : (c.mem 141).toNat=b)
    (measured : (c.mem 20).toNat=w) (record : (c.mem 21).toNat=base) (offset : (c.mem 22).toNat=off)
    (prev : 512≤(c.mem 315).toNat) (prevFree : (c.mem 316).toNat≤ g)
    (prevPos : g*(c.mem 315).toNat+(g-(c.mem 316).toNat)=g*512+k)
    (curr : 512≤(c.mem 202).toNat) (currFree : (c.mem 203).toNat≤ g)
    (currPos : g*(c.mem 202).toNat+(g-(c.mem 203).toNat)=g*512+(k+D))
    (room : k+D<2^w) :
    let z:=run Q coins c 24
    z.pc=c.pc+24 ∧ CopyRegs z.mem 0 D p (k+D) 512 g base off (b/2) k ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      z.written=c.written∪regCells promotionCopyCursorOps ∧
      ∀ a,a<60 ∨ 70< a → z.mem a=c.mem a := by
  intro z
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q coins promotionCopyCursorOps c site
  change z.mem=regEval promotionCopyCursorOps c.mem at mem
  have space : 512<2^w:=prev.trans_lt (BitVec.toNat_lt_twoPow_of_le (by rfl))
  have one : (1:BitVec w).toNat=1:=Nat.mod_eq_of_lt (show 1<2^w by omega)
  have two : ((1:BitVec w)+1).toNat=2:=by
    rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  let origin:=promotionOriginWord w
  have ow : origin=BitVec.ofNat w 512:=by
    simp only [origin,promotionOriginWord,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have oval : origin.toNat=512:=by rw [ow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt space]
  let first:=c.mem 194*(c.mem 315-origin)+(c.mem 194-c.mem 316)
  let last:=c.mem 194*(c.mem 202-origin)+(c.mem 194-c.mem 203)
  have f : first.toNat=k:=lemma92PromotionCopyCursors_cursor_pair_index _ _ _ _ group oval prev prevFree prevPos (by omega)
  have l : last.toNat=k+D:=lemma92PromotionCopyCursors_cursor_pair_index _ _ _ _ group oval curr currFree currPos room
  have sub : (last-first).toNat=D:=by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,f,l];omega),l,f];omega
  have q : (c.mem 141/((1:BitVec w)+1)).toNat=b/2:=by rw [BitVec.toNat_udiv,hash,two]
  have cells : regCells promotionCopyCursorOps⊆Finset.Icc 60 70:=by decide
  refine ⟨pc,?_,ins,outs,co,wr,?_⟩
  · rw [mem]
    constructor <;> simp (disch := decide) only [promotionCopyCursorOps,regEval,List.foldl_cons,List.foldl_nil,
      Assignment.apply,RegOp.eval,Function.update_self,Function.update_of_ne,BitVec.or_self,BitVec.xor_self,BitVec.toNat_zero]
    all_goals first
      | exact sub
      | exact ph
      | exact l
      | exact oval
      | exact group
      | exact measured
      | exact record
      | exact offset
      | exact q
      | exact f
  · intro a ha
    rw [mem]
    apply regEval_preserves
    intro hit
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp (cells hit)
    omega

theorem promotion_prefix_fits {w σ k : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (large : 2048*(k+1)*ell T.length≤ w) (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let B:=seededBuild P T seed
    (promotionSeedPairs seed B j).length+hashRounds (hashInputWidth σ P.length B j) (hashB σ P.length)<2^w := by
  intro B
  have count:=retained_rounds_le P T seed hm (j:=j+1) live
  dsimp only at count
  rw [Finset.sum_range_succ] at count
  rw [promotion_seed_pairs_length]
  have wide : (8*(64*(k+2)+2))*ell T.length≤ w:=(Nat.mul_le_mul_right _ (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans large
  have sigmaPos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have cap:=(parameter_bounds hm mn hn sigmaPos alphabet wide).2.1
  have prime:=(residualPrime_bounds k T.length P.length σ mn hn alphabet).1
  let L:=bigL σ P.length
  have logarithm:=Nat.clog_pos (by decide : 1<2) (show 1< P.length+σ by omega)
  have eight : 8≤ L:=by dsimp [L,bigL];omega
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show L+7≤4*L by omega)
  rw [pow_add] at pow
  have mag:=Nat.lt_two_pow_self (n:=L)
  change 2^(4*L)< _ at prime
  change 2*(residualPrime T.length P.length σ : ℕ)<2^w at cap
  apply count.trans_lt
  change 68*L<2^w
  norm_num at pow
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampledState -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem promotion_source_position {σ m : ℕ} (seed : Seeds σ m) (B : List Level) (j g : ℕ)
    (initial : ℕ→ℕ) (gp : 0< g) :
    let p:=hashPrime (hashB σ m)
    let s:=promotionPackedState seed B j g initial
    g*s.addr+s.used=g*512+(promotionSeedPairs seed B j).length ∧
      512≤ s.addr ∧ s.used< g ∧ s.value<(p*p)^s.used := by
  intro p s
  letI : NeZero p:=⟨(hashPrime_prime _).ne_zero⟩
  let start : Packed:=⟨512,0,0,initial⟩
  let xs:=promotionSeedPairs seed B j
  have pos:=start.fold_position g (p*p) (xs.map digit) gp (by simp [start]) (by
    intro z hz
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hz
    exact digit_lt pair)
  dsimp only [start] at pos
  simpa only [s,promotionPackedState,xs,List.foldl_map,List.length_map,Nat.add_zero,Function.comp_def] using pos

theorem PromotionPackedAgreement.push {a b : Packed} {base : ℕ} (h : PromotionPackedAgreement a b base)
    (g R z : ℕ) : PromotionPackedAgreement (a.push g R z) (b.push g R z) base := by
  constructor
  · simp [Packed.push,h.used,h.addr]; split <;> rfl
  · simp [Packed.push,h.used]; split <;> rfl
  · simp [Packed.push,h.used,h.value]; split <;> rfl
  · intro r lo hi
    rw [Packed.push_mem,Packed.push_mem,h.addr,h.value,h.memory r lo hi]

theorem PromotionPackedAgreement.row {a b : Packed} {base p : ℕ} (h : PromotionPackedAgreement a b base)
    (g : ℕ) (xs : List (ZMod p×ZMod p)) :
    PromotionPackedAgreement (xs.foldl (fun s z=> s.push g (p*p) (digit z)) a)
      (xs.foldl (fun s z=> s.push g (p*p) (digit z)) b) base := by
  induction xs generalizing a b with
  | nil => exact h
  | cons z xs ih => exact ih (h.push g (p*p) (digit z))

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

theorem sample_promotion_row (k : ℕ) : ∃ C : ℕ,∀ {σ w pR : ℕ} [NeZero pR]
    (P T : List (Fin σ)) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (hf : hashPrime (hashB σ P.length)≤2^w) (rf : pR≤2^w) (pre post : Program),
    let m:=P.length
    let p:=hashPrime (hashB σ m)
    let g:=w/(2*hashQ (hashB σ m))
    let pairs:=68*bigL σ m
    let base:=recordsBaseAfterSeeds 512 pairs g
    let arena:=packedArea 512 ((pairs/g+1)*w) w
    let Q:=pre++countedRowCode pre.length 174 192 195++post
    let one:=FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
    let pair:=one.prod one
    let row:=pair.vector (blockLen σ m)
    ∀ (ω : Tape w),ω∈pair.base.ready →
    let seed:=((filledSeedDraw σ m pR w hf rf).run ω).1.1
    let B:=seededBuild P T seed
    ∀ (c : Config w) (i : Fin (m+2)) (x : ZMod pR) (kR : ℕ)
      (v : Fin i.val→_) (kRows : ℕ) (initial : ℕ→ℕ),
    i.val< topIndex B → c.pc=pre.length → 0< g →
    (c.mem 192).toNat=p → (c.mem 193).toNat=blockLen σ m → (c.mem 194).toNat=g →
    (c.mem 2).toNat=(lvl B i.val).c → (c.mem 46).toNat=levelBits σ m i.val → (c.mem 45).toNat=hashB σ m →
    PausedPromotionSource c g base (promotionPackedState seed B i.val g initial) →
    c.coinPos=kR+kRows → (TapeDraw.word (fieldWord pR w rf)).read ω=some (x,kR) →
    (row.base.vector i.val).read (afterWords kR ω)=some (v,kRows) →
    ∃ t kNew vNew,let d:=run Q ω c t
      d.pc=pre.length+122 ∧ (row.base.vector (i.val+1)).read (afterWords kR ω)=some (vNew,kNew) ∧
      d.coinPos=kR+kNew ∧ PausedPromotionSource d g base (promotionPackedState seed B (i.val+1) g initial) ∧
      (∀ r,r<174 ∨ 192≤ r ∧ r<195 ∨ 213≤ r ∧ r<512 → d.mem r=c.mem r) ∧
      (∀ bits a,a∈guardedRecordArea base bits w → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧
      ∀ h≤ t,(run Q ω c h).written⊆c.written∪(Finset.range 512∪arena) := by
  obtain ⟨C,sample⟩:=counted_realized_level_next k 512
  refine ⟨C,?_⟩
  intro σ w pR nz P T hm mn hn alpha wide hf rf pre post m p g pairs base arena Q one pair row ω ready seed B
    c i x kR v kRows initial live pc gp ph nRow group arity child width old cursor residual previous
  let state:=promotionPackedState seed B i.val g initial
  obtain ⟨volume,lower,used,value⟩:=promotion_source_position seed B i.val g initial gp
  change g*state.addr+state.used=_ at volume
  change 512≤ state.addr at lower
  change state.used< g at used
  change state.value<(p*p)^state.used at value
  change PausedPromotionSource c g base state at old
  have u : g-(c.mem 203).toNat=state.used:=by rw [old.free];omega
  have potential : g*(c.mem 202).toNat+(g-(c.mem 203).toNat)=g*512+
      ∑ j∈Finset.range i.val,hashRounds (hashInputWidth σ m B j) (hashB σ m):=by
    rw [old.addr,u,volume,promotion_seed_pairs_length]
  let s : Packed:=⟨(c.mem 202).toNat,g-(c.mem 203).toNat,(c.mem 205).toNat,fun a=>((run Q ω c 18).mem a).toNat⟩
  have site:=counted_row_append pre post 174 192 195
  obtain ⟨_,_,holds,_,_,_,_⟩:=copy_register_bank (Q:=Q) (src:=0) (dst:=174) (n:=18) ω c (Or.inl (by decide))
    (by simpa only [pc] using site.saveLearner)
  have agree : PromotionPackedAgreement s state base:=by
    refine ⟨old.addr,u,old.active,?_⟩
    intro a lo hi
    exact (congrArg BitVec.toNat (holds a (Or.inr (by omega)))).trans (old.memory a lo hi)
  have res:=sample (bank:=174) (cache:=192) (paused:=195) P T hm mn hn alpha wide hf rf pre post
    ω ready c i x kR v kRows live pc (by decide) (by decide) (by decide) (by decide) ph nRow group arity child width
    (by change 0<(c.mem 203).toNat;rw [old.free];omega) (by change (c.mem 203).toNat≤ g;rw [old.free];exact Nat.sub_le ..)
    (old.addr.symm ▸ lower) (by change (c.mem 205).toNat<(p*p)^(g-(c.mem 203).toNat);rw [u,old.active];exact value)
    potential cursor residual previous
  obtain ⟨t,kn,vn,loc,newread,coin,low,atA,atF,atV,atMem,_,_,_,_,guards,ins,outs,foot,frame⟩:=res
  let d:=run Q ω c t
  let xs:=List.ofFn (levelSeed seed i.val (hashInputWidth σ m B i.val))
  let next:=xs.foldl (fun a z=> a.push g (p*p) (digit z)) s
  have ag : PromotionPackedAgreement next (promotionPackedState seed B (i.val+1) g initial) base:=by
    simpa only [next,promotionPackedState,promotionSeedPairs,List.foldl_append,state,xs] using agree.row g xs
  refine ⟨t,kn,vn,loc,newread,coin,?_,?_,guards,ins,outs,?_⟩
  · exact ⟨atA.trans ag.addr,atF.trans (congrArg (fun a=> g-a) ag.used),atV.trans ag.value,
      fun a lo hi=>(atMem a (by omega)).trans (ag.memory a lo hi)⟩
  · intro r hr
    by_cases h : r<18
    · exact low r h
    · apply frame t le_rfl r
      simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_range]
      rintro (((bad|bad)|bad)|bad)
      all_goals first | omega | have a:=(packed_area_interval.mp bad).1;omega
  · intro h ht
    apply (foot h ht).trans
    intro a ha
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at ha ⊢
    rcases ha with (((old|bank)|lo)|paused)|source
    · exact Or.inl old
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr source)

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleSite -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem promotion_sample_lengths (pre : Program) :
    (promotionSampleEntry pre).length=pre.length+4 ∧ (promotionSampleReturn pre).length=pre.length+126 ∧
      (promotionSampleExit pre).length=pre.length+150 := by
  have four : (promotionSampleEntry pre).length=pre.length+4:=by rw [promotionSampleEntry,List.length_append];rfl
  have sampler (e : ℕ) : (countedRowCode e 174 192 195).length=122:=by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  have ret : (promotionSampleReturn pre).length=pre.length+126:=by rw [promotionSampleReturn,List.length_append,four,sampler]
  refine ⟨four,ret,?_⟩
  rw [promotionSampleExit,List.length_append,ret];rfl

theorem promote_packed_starts (pre post : Program) : ∃ tail,promotePackedProgram pre post=pre++tail := by
  obtain ⟨_,code,_,_⟩:=promote_packed_layout pre post
  rw [code]
  let front:=promotionCapturePrefix pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front _=pre++tail
  simp only [appendHeaderFromCount,front,promotionCapturePrefix,List.append_assoc]
  exact ⟨_,rfl⟩

theorem promotion_sample_sites (pre post : Program) :
    let Q:=sampledPromotionProgram pre post
    let A:=promotionSampleEntry pre
    (∀ j<4,Q[pre.length+j]?=savePromotionCursorOps[j]?.map Assignment.instr) ∧
      (∃ tail,Q=A++countedRowCode A.length 174 192 195++tail) ∧
      (∀ j<24,Q[(promotionSampleReturn pre).length+j]?=promotionCopyCursorOps[j]?.map Assignment.instr) := by
  intro Q A
  obtain ⟨tail,ext⟩:=promote_packed_starts (promotionSampleExit pre) post
  change Q=promotionSampleExit pre++tail at ext
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [ext]
    simpa only [A,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,List.append_assoc,List.getElem?_map] using
      inline_append pre (savePromotionCursorOps.map Assignment.instr)
        (countedRowCode A.length 174 192 195++promotionCopyCursorOps.map Assignment.instr++tail) j hj
  · refine ⟨promotionCopyCursorOps.map Assignment.instr++tail,?_⟩
    simpa only [promotionSampleExit,promotionSampleReturn,A,List.append_assoc] using ext
  · intro j hj
    rw [ext]
    simpa only [promotionSampleExit,List.getElem?_map] using
      inline_append (promotionSampleReturn pre) (promotionCopyCursorOps.map Assignment.instr) tail j hj

theorem PromotionRegisterInput.frame {w σ m j count base off : ℕ} {head u v : Label} {a b : Config w}
    (r : PromotionRegisterInput σ m j count base off head u v a)
    (same : ∀ x,x∈promotionLiveRegisters → b.mem x=a.mem x) : PromotionRegisterInput σ m j count base off head u v b := by
  have probe:=training_probe_frame (packedLabelWord w σ m j) (.fixed head u count v) (c:=a) (d:=b)
    (fun x hx=> same x ((by decide : ({0,1,2,3,6}:Finset ℕ)⊆promotionLiveRegisters) hx)) r.probe
  exact ⟨probe,(congrArg BitVec.toNat (same 20 (by decide))).trans r.word,(congrArg BitVec.toNat (same 21 (by decide))).trans r.heap,
    (congrArg BitVec.toNat (same 22 (by decide))).trans r.offset,(congrArg BitVec.toNat (same 23 (by decide))).trans r.labelWidth,
    (congrArg BitVec.toNat (same 24 (by decide))).trans r.depth,(congrArg BitVec.toNat (same 26 (by decide))).trans r.hashCap,
    (congrArg BitVec.toNat (same 14 (by decide))).trans r.level,(congrArg BitVec.toNat (same 171 (by decide))).trans r.alphabet⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6400
set_option maxHeartbeats 1800000

theorem sampled_lock_parent_for_widths (k : ℕ) :
    ∃ W : ℕ, 2048*(k+1)≤ W ∧ ∀ cw, W≤ cw → ∃ K, SampledLockParentAt k cw K := by
  obtain ⟨C,draw⟩:=sample_promotion_row k
  obtain ⟨W,wideW,each⟩:=packed_promotion_for_widths k
  refine ⟨max C W,wideW.trans (le_max_right ..),?_⟩
  intro cw enough
  have samplerWide : C≤ cw := (le_max_left ..).trans enough
  have high : W≤ cw := (le_max_right ..).trans enough
  have wide:=wideW.trans high
  obtain ⟨_,parent⟩:=each cw high
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ pR nz P T pre post hm mn twice hn alpha m n w p g base hf rf one pair row Q ω ready seed B i j live
    c x kR v kRows payload initial pc entry inside cursor residual prevRead
  obtain ⟨regs,sizes,stack,blank,source,prime,rowN,grp,hash,size⟩:=entry
  have word : 2048*(k+1)*ell n≤ w:=Nat.mul_le_mul_right _ wide
  have enough : (8*(64*(k+2)+2))*ell n≤ w:=(Nat.mul_le_mul_right _ (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans word
  have sigmaPos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨nFit,_,_,_,_,_,hw,_,_,_,gp,_,_,_⟩:=parameter_bounds hm mn hn sigmaPos alpha enough
  have span:=(adjacent (seededF seed) (rawStr P) (rawStr T) j live).span
  obtain ⟨_,height,levels⟩:=dimensions (seededF seed) (rawStr P) (rawStr T) j live.le
  have top : topIndex B≤ m+2:=by simpa only [B,m,seededBuild,rawStr,List.length_map] using height
  have Lsmall : (lvl B j).P.length≤ m+1:=by simpa only [B,m,seededBuild,rawStr,List.length_map] using levels
  change (lvl B j).c+2≤(lvl B j).P.length at span
  have countFit : (lvl B j).c<2^w:=by change m≤ n at mn; change n<2^w at nFit;omega
  let idx : Fin (m+2):=⟨j,live.trans_le top⟩
  have baseHi : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  let A:=promotionSampleEntry pre
  let E:=promotionSampleExit pre
  let h:=promotionSampleReturn pre
  obtain ⟨lensA,lensH,lensE⟩:=promotion_sample_lengths pre
  obtain ⟨siteA,⟨tail,siteB⟩,siteD⟩:=promotion_sample_sites pre post
  let a:=run Q ω c 4
  obtain ⟨locA,saveAddr,saveFree,acHash,acWidth,ai,ao,ac,aw,af⟩:=save_promotion_cursor (Q:=Q) ω c
    (by simpa only [pc] using siteA)
  have aPC : a.pc=A.length:=locA.trans ((congrArg (·+4) pc).trans lensA.symm)
  have regSet : Disjoint promotionLiveRegisters (regCells savePromotionCursorOps):=by decide
  have ra:=regs.frame (b:=a) (fun r hit=> af r (Finset.disjoint_left.mp regSet hit))
  have aSampler:=source.frame (b:=a) (by
    intro r hr
    apply af
    simp [regCells,savePromotionCursorOps]
    omega)
  have countA : (a.mem 2).toNat=(lvl B j).c:=by
    rw [ra.probe.2.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFit]
  have sample:=draw P T hm mn hn alpha (Nat.mul_le_mul_right _ samplerWide) hf rf A tail ω ready
    a idx x kR v kRows initial live aPC gp
    ((congrArg BitVec.toNat (af 192 (by decide))).trans prime)
    ((congrArg BitVec.toNat (af 193 (by decide))).trans rowN)
    ((congrArg BitVec.toNat (af 194 (by decide))).trans grp)
    countA ((congrArg BitVec.toNat acWidth).trans regs.labelWidth) ((congrArg BitVec.toNat acHash).trans hash)
    aSampler (ac.trans cursor) residual prevRead
  dsimp only at sample
  change Q=A++countedRowCode A.length 174 192 195++tail at siteB
  rw [←siteB] at sample
  obtain ⟨s,kn,vn,locB,rowRead,coinB,sampled,heldRow,guards,bi,bo,bfoot⟩:=sample
  let b:=run Q ω a s
  have bPC : b.pc=h.length:=locB.trans (by rw [show A.length=pre.length+4 from lensA,lensH])
  have smallSet : promotionLiveRegisters⊆Finset.range 174:=by decide
  have rb:=ra.frame (b:=b) (fun r hit=> heldRow r (Or.inl (Finset.mem_range.mp (smallSet hit))))
  have bcache (r : ℕ) (hr : r<174 ∨ 192≤ r ∧ r<195) (away : r∉regCells savePromotionCursorOps) :
      b.mem r=c.mem r:=(heldRow r (by omega)).trans (af r away)
  let first:=promotionPackedState seed B j g initial
  let last:=promotionPackedState seed B (j+1) g initial
  let k0:=(promotionSeedPairs seed B j).length
  let D:=hashRounds (hashInputWidth σ m B j) (hashB σ m)
  change PausedPromotionSource c g base first at source
  change PausedPromotionSource b g base last at sampled
  have a0:=promotion_source_position seed B j g initial gp
  have a1:=promotion_source_position seed B (j+1) g initial gp
  change g*first.addr+first.used=g*512+k0 ∧ 512≤ first.addr ∧ first.used< g ∧ _ at a0
  change g*last.addr+last.used=g*512+(promotionSeedPairs seed B (j+1)).length ∧ 512≤ last.addr ∧ last.used< g ∧ _ at a1
  have plus : (promotionSeedPairs seed B (j+1)).length=k0+D:=by simp [promotionSeedPairs,k0,D]
  rw [plus] at a1
  have oldA : (b.mem 315).toNat=first.addr:=(congrArg BitVec.toNat ((heldRow 315 (by omega)).trans saveAddr)).trans source.addr
  have oldF : (b.mem 316).toNat=g-first.used:=(congrArg BitVec.toNat ((heldRow 316 (by omega)).trans saveFree)).trans source.free
  let d:=run Q ω b 24
  obtain ⟨locD,copy,di,do_,dc,dw,df⟩:=promotion_copy_from_cursors (Q:=Q) ω b
    (by simpa only [bPC] using siteD)
    ((congrArg BitVec.toNat (bcache 192 (by decide) (by decide))).trans prime)
    ((congrArg BitVec.toNat (bcache 194 (by decide) (by decide))).trans grp)
    ((congrArg BitVec.toNat (bcache 141 (by decide) (by decide))).trans hash)
    rb.word rb.heap rb.offset (oldA.symm ▸ a0.2.1) (oldF.symm ▸ Nat.sub_le ..)
    (by rw [oldA,oldF,show g-(g-first.used)=first.used by have :=a0.2.2.1;omega];exact a0.1)
    (sampled.addr.symm ▸ a1.2.1) (sampled.free.symm ▸ Nat.sub_le ..)
    (by rw [sampled.addr,sampled.free,show g-(g-last.used)=last.used by have :=a1.2.2.1;omega];exact a1.1)
    (promotion_prefix_fits P T seed hm mn hn alpha word j live)
  have dPC : d.pc=E.length:=locD.trans (by rw [bPC,lensH,lensE])
  have apart : ∀ z,z∈promotionLiveRegisters → z<60 ∨ 70< z:=by
    intro z hz
    simp [promotionLiveRegisters] at hz
    omega
  have rd:=rb.frame (b:=d) (fun r hr=> df r (apart r hr))
  have dsrc (r : ℕ) (lo : 512≤ r) (hi : r< base) :
      (d.mem r).toNat=promotionSourceMemory seed B (j+1) g initial r:=
    (congrArg BitVec.toNat (df r (Or.inr (by omega)))).trans (sampled.memory r lo hi)
  have bits (u : ℕ) : readBit d.mem base u=readBit c.mem base u:=by
    let r:=base+u/w
    have lower : 512≤ r:=baseHi.trans (Nat.le_add_right ..)
    have same : d.mem r=c.mem r:=(df r (Or.inr (by omega))).trans
      ((guards u r (record_guard_write hw (le_refl u)).1).trans
        (af r (by have small : regCells savePromotionCursorOps⊆Finset.range 512:=by decide
                  exact fun hit=> Nat.not_lt_of_ge lower (Finset.mem_range.mp (small hit)))))
    exact congrArg (fun word : BitVec w=> word.getLsbD (u%w)) same
  have dcache (r : ℕ) (lo : 70< r) (hi : r<174) (away : r∉regCells savePromotionCursorOps) :
      d.mem r=c.mem r:=(df r (Or.inr lo)).trans (bcache r (Or.inl hi) away)
  have dready : PromotionReady P T seed j d payload initial:=
    ⟨rd,copy,sizes,fun u hu=>(bits (0+u)).trans (stack u hu),fun u hu=>(bits u).trans (blank u hu),
     dsrc,(congrArg BitVec.toNat (dcache 141 (by decide) (by decide) (by decide))).trans hash,
     (congrArg BitVec.toNat (dcache 75 (by decide) (by decide) (by decide))).trans size⟩
  let arena:=trainedParentArena w σ m n B j
  have regsInside : Finset.range 512⊆arena:=Finset.subset_union_left.trans Finset.subset_union_left
  have saveInside : a.written⊆arena:=by
    rw [show a.written=c.written∪regCells savePromotionCursorOps from aw]
    exact Finset.union_subset inside ((by decide : regCells savePromotionCursorOps⊆Finset.range 512).trans regsInside)
  have sampledInside : b.written⊆arena:=(bfoot s le_rfl).trans (Finset.union_subset saveInside Finset.subset_union_left)
  have dinside : d.written⊆arena:=by
    rw [show d.written=b.written∪regCells promotionCopyCursorOps from dw]
    exact Finset.union_subset sampledInside ((by decide : regCells promotionCopyCursorOps⊆Finset.range 512).trans regsInside)
  obtain ⟨t,pz,head,zi,zo,zc,parentKeep,heapImage,parentFoot⟩:=parent P T seed E post hm mn twice hn alpha i live ω d payload initial dPC dready dinside
  have whole : run Q ω c (4+s+24+t)=run Q ω d t:=by rw [run_add,run_add,run_add]
  refine ⟨4+s+24+t,kn,vn,?_⟩
  dsimp only
  rw [whole]
  refine ⟨pz.trans (by rw [show E.length=pre.length+150 from lensE]),head,zi.trans (di.trans (bi.trans ai)),
    zo.trans (do_.trans (bo.trans ao)),zc.trans (dc.trans coinB),rowRead,?_,?_,heapImage,?_⟩
  · have mid (r : ℕ) (lo : 202≤ r) (hi : r≤205) : (run Q ω d t).mem r=b.mem r:=
      (parentKeep r ⟨Or.inr (by omega),Or.inl (by omega),show r< base by omega⟩).trans (df r (Or.inr (by omega)))
    refine ⟨(congrArg BitVec.toNat (mid 202 (by decide) (by decide))).trans sampled.addr,
      (congrArg BitVec.toNat (mid 203 (by decide) (by decide))).trans sampled.free,
      (congrArg BitVec.toNat (mid 205 (by decide) (by decide))).trans sampled.active,?_⟩
    intro r lo hi
    exact (congrArg BitVec.toNat ((parentFoot t le_rfl).2.2 r lo hi)).trans (dsrc r lo hi)
  · intro r lower band saved
    have small : r<512:=by omega
    have stop : r∉regCells savePromotionCursorOps:=by simp [regCells,savePromotionCursorOps];omega
    exact (parentKeep r ⟨lower,by omega,show r< base by omega⟩).trans ((df r (Or.inr (by omega))).trans
      ((heldRow r band).trans (af r stop)))
  · intro v hv
    have incl:=((run_written_mono Q ω c hv).trans (whole.symm ▸ (parentFoot t le_rfl).1))
    exact ⟨incl,charge P T seed hm mn hn alpha (j+1) live _ incl⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTopReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem save_promotion_top {w count width j fuel : ℕ} {Q : Program} (ω : Tape w) (c : Config w)
    (site : ∀ r<7,Q[c.pc+r]?=savePromotionTop[r]?.map Assignment.instr)
    (countReg : c.mem 2=BitVec.ofNat w count) (widthReg : c.mem 13=BitVec.ofNat w width)
    (level : (c.mem 14).toNat=j) (budget : c.mem 15=BitVec.ofNat w (fuel+1)) :
    let z:=run Q ω c 7
    z.pc=c.pc+7 ∧ PromotionTopSaved z count width j fuel (c.mem 16) (c.mem 17) (c.mem 32) ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ z.written=c.written∪regCells savePromotionTop ∧
      ∀ r,r<320 ∨ 326< r → z.mem r=c.mem r := by
  intro z
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q ω savePromotionTop c site
  change z.mem=regEval savePromotionTop c.mem at mem
  have idx : c.mem 14=BitVec.ofNat w j:=by rw [←level,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨pc,?_,ins,outs,co,wr,?_⟩
  · constructor <;> rw [mem] <;> simp [savePromotionTop,regEval,Assignment.apply,RegOp.eval,countReg,widthReg,idx,budget]
  · intro r hr
    rw [mem];apply regEval_preserves
    simp [regCells,savePromotionTop]
    omega

theorem PromotionTopSaved.frame {w count width j fuel : ℕ} {c z : Config w} {res prime deadline : BitVec w}
    (h : PromotionTopSaved c count width j fuel res prime deadline) (same : ∀ r,320≤ r → r≤326 → z.mem r=c.mem r) :
    PromotionTopSaved z count width j fuel res prime deadline := by
  obtain ⟨run,wide,idx,bud,base,modul,clk⟩:=h
  constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

set_option maxRecDepth 5400
set_option maxHeartbeats 1000000

theorem advance_promotion_top {w σ j fuel : ℕ} {Q : Program} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (mn : P.length≤ T.length) (word : 4*ell T.length≤ w) (live : j< topIndex (seededBuild P T seed))
    (ω : Tape w) (c : Config w) (site : ∀ r<20,Q[c.pc+r]?=advancePromotionTop[r]?.map Assignment.instr)
    (res prime deadline : BitVec w) :
    let m:=P.length
    let B:=seededBuild P T seed
    let L:=lvl B j
    let D:=lvl B (j+1)
    PromotionTopSaved c L.c L.w j fuel res prime deadline →
    c.mem 37=packedLabelWord w σ m (j+1) (patternHead D) →
    let z:=run Q ω c 20
    z.pc=c.pc+20 ∧ PromotionTopAt z σ m (j+1) D.w fuel (patternHead D) res prime deadline ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ z.written=c.written∪regCells advancePromotionTop ∧
      ∀ r,33≤ r → z.mem r=c.mem r := by
  intro m B L D h head z
  obtain ⟨pc,mem,ins,outs,co,wr⟩:=reg_circuit Q ω advancePromotionTop c site
  change z.mem=regEval advancePromotionTop c.mem at mem
  have fit:=promotion_word_fit P T seed mn word j live
  have mul : (BitVec.ofNat w L.w*(BitVec.ofNat w L.c+1+1)).toNat=D.w:=by
    simp only [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
    exact fit.2.2
  have idx : BitVec.ofNat w j+1=BitVec.ofNat w (j+1):=(BitVec.ofNat_add j 1).symm
  have bud : BitVec.ofNat w (fuel+1)-1=BitVec.ofNat w fuel:=by rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ 1
  have cells : regCells advancePromotionTop⊆Finset.range 33:=by decide
  refine ⟨pc,?_,ins,outs,co,wr,?_⟩
  · constructor <;> simp only [trainingProbeRep,mem] <;>
      simp (disch := decide) only [advancePromotionTop,reloadPromotionTop,trainingPromoteOps,List.cons_append,List.nil_append,
        regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval,Function.update_self,Function.update_of_ne,
        BitVec.or_self,BitVec.xor_self,h.runCount,h.oldWidth,h.oldIndex,h.oldFuel,h.residual,h.modulus,h.deadlineWord,
        head,mul,idx,bud,and_self] <;> simp
  · intro r hr
    rw [mem]
    exact regEval_preserves _ _ r (fun hit=> Nat.not_lt_of_ge hr (Finset.mem_range.mp (cells hit)))

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

theorem sampled_training_sites (pre post : Program) :
    let Q:=sampledTrainingProgram pre post
    let A:=savedPromotionPrefix pre
    A.length=pre.length+7 ∧ (∀ r<7,Q[pre.length+r]?=savePromotionTop[r]?.map Assignment.instr) ∧
    (∀ r<20,Q[A.length+2761+r]?=advancePromotionTop[r]?.map Assignment.instr) := by
  intro Q A
  have len : A.length=pre.length+7:=by rw [show A=savedPromotionPrefix pre from rfl,savedPromotionPrefix,List.length_append];rfl
  have start : ∃ tail,Q=pre++savePromotionTop.map Assignment.instr++tail:=by
    obtain ⟨tail,h⟩:=promote_packed_starts (promotionSampleExit A) (advancePromotionTop.map Assignment.instr++post)
    simp only [promotionSampleExit,promotionSampleReturn,promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] at h
    refine ⟨savePromotionCursorOps.map Assignment.instr++countedRowCode (promotionSampleEntry A).length 174 192 195++
      promotionCopyCursorOps.map Assignment.instr++tail,?_⟩
    simpa only [Q,sampledTrainingProgram,sampledPromotionProgram,promotionSampleExit,promotionSampleReturn,
      promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] using h
  obtain ⟨more,first⟩:=start
  let front:=sampledPromotionProgram A []
  have full : Q=front++advancePromotionTop.map Assignment.instr++post:=by
    simp only [Q,sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have endPos : front.length=A.length+2761:=by
    let E:=promotionSampleExit A
    have packLen (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,packLen,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  refine ⟨len,?_,?_⟩
  · intro r hr
    rw [first]
    simpa only [List.getElem?_map] using inline_append pre (savePromotionTop.map Assignment.instr) more r hr
  · intro r hr
    rw [←endPos,full]
    simpa only [List.getElem?_map] using inline_append front (advancePromotionTop.map Assignment.instr) post r hr

theorem promotion_entry_after_save {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (a b : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ)
    (source : PromotionSamplingReady P T seed j a payload initial)
    (same : ∀ r,r<320 ∨ 326< r → b.mem r=a.mem r) : PromotionSamplingReady P T seed j b payload initial := by
  let m:=P.length
  let g:=w/(2*hashQ (hashB σ m))
  let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) g
  have large : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  have read (r : ℕ) : readBit b.mem base r=readBit a.mem base r:=by
    have hr : 512≤ base+r/w:=large.trans (Nat.le_add_right ..)
    rw [readBit,same (base+r/w) (Or.inr (by omega))];rfl
  obtain ⟨regs,sizes,stack,blank,paused,prime,count,group,hash,width⟩:=source
  have rr:=regs.frame (b:=b) (fun r hit=> same r (Or.inl (by
    have small : promotionLiveRegisters⊆Finset.range 320:=by decide
    exact Finset.mem_range.mp (small hit))))
  exact ⟨rr,sizes,fun r hr=>(read (0+r)).trans (stack r hr),fun r hr=>(read r).trans (blank r hr),
    paused.frame (fun r h=> same r (by omega)),(congrArg BitVec.toNat (same 192 (by decide))).trans prime,
    (congrArg BitVec.toNat (same 193 (by decide))).trans count,(congrArg BitVec.toNat (same 194 (by decide))).trans group,
    (congrArg BitVec.toNat (same 141 (by decide))).trans hash,(congrArg BitVec.toNat (same 75 (by decide))).trans width⟩

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem sampled_training_advance_for_widths (k : ℕ) :
    ∃ W : ℕ, 2048*(k+1)≤ W ∧ ∀ cw, W≤ cw → ∃ K, SampledTrainingAdvanceAt k cw K := by
  obtain ⟨W,wideW,each⟩:=sampled_lock_parent_for_widths k
  refine ⟨W,wideW,?_⟩
  intro cw enough
  have wide:=wideW.trans enough
  obtain ⟨_,transition⟩:=each cw enough
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ pR nz P T pre post hm mn twice hn alpha m n w p g base hf rf one pair row Q ω ready seed B i j D live
    c fuel x kR v kRows payload initial pc entry width budget inside cursor residual prevRead
  let A:=savedPromotionPrefix pre
  obtain ⟨len,save,advance⟩:=sampled_training_sites pre post
  let a:=run Q ω c 7
  have locked:=entry.1
  obtain ⟨locA,saved,ai,ao,ac,aw,af⟩:=save_promotion_top (Q:=Q) ω c (by simpa only [pc] using save)
    locked.probe.2.2.2.1 width locked.level budget
  have aPC : a.pc=A.length:=locA.trans ((congrArg (·+7) pc).trans len.symm)
  have aready:=promotion_entry_after_save P T seed j c a payload initial entry af
  have small : Finset.range 512⊆trainedParentArena w σ m n B j:=Finset.subset_union_left.trans Finset.subset_union_left
  have aSafe : a.written⊆trainedParentArena w σ m n B j:=by
    rw [show a.written=c.written∪regCells savePromotionTop from aw]
    exact Finset.union_subset inside ((by decide : regCells savePromotionTop⊆Finset.range 512).trans small)
  obtain ⟨s,kn,vn,locB,head,bi,bo,coin,rowRead,source,kept,heapImage,foot⟩:=transition P T A
    (advancePromotionTop.map Assignment.instr++post) hm mn twice hn alpha hf rf ω ready i live
    a x kR v kRows payload initial aPC aready aSafe (ac.trans cursor) residual prevRead
  let b:=run Q ω a s
  have bPC : b.pc=A.length+2761:=locB
  have nextSaved:=saved.frame (z:=b) (fun r lo hi=> kept r (Or.inr (by omega)) (Or.inr (Or.inr ⟨by omega,by omega⟩)) (Or.inr (by omega)))
  have word : 4*ell n≤ w:=Nat.mul_le_mul_right _ ((by omega : 4≤2048*(k+1)).trans wide)
  obtain ⟨locZ,top,zi,zo,zc,zw,zf⟩:=advance_promotion_top P T seed mn word live ω b (by simpa only [bPC] using advance)
    (c.mem 16) (c.mem 17) (c.mem 32) nextSaved head
  let z:=run Q ω b 20
  have whole : run Q ω c (7+s+20)=z:=by rw [run_add,run_add]
  have high : Finset.range 512⊆trainedParentArena w σ m n B (j+1):=Finset.subset_union_left.trans Finset.subset_union_left
  have safe : z.written⊆trainedParentArena w σ m n B (j+1):=by
    rw [show z.written=b.written∪regCells advancePromotionTop from zw]
    exact Finset.union_subset (foot s le_rfl).1 ((by decide : regCells advancePromotionTop⊆Finset.range 512).trans high)
  refine ⟨7+s+20,kn,vn,?_⟩
  dsimp only
  rw [whole]
  refine ⟨locZ.trans (by rw [bPC,show A.length=pre.length+7 from len]),top,(zf 37 (by decide)).trans head,
    zi.trans (bi.trans ai),zo.trans (bo.trans ao),zc.trans coin,rowRead,source.frame (fun r hr=> zf r (by omega)),?_,
    heapImage.frame512 (fun r hr=> zf r (by omega)),?_⟩
  · intro r lo bnd bank
    exact (zf r (by omega)).trans ((kept r lo (by omega) bank).trans (af r (by omega)))
  · intro u hu
    have bound:=(run_written_mono Q ω c hu).trans (whole.symm ▸ safe)
    exact ⟨bound,charge P T seed hm mn hn alpha (j+1) live _ bound⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassLayout -/
section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem lock_allocator_placed (pre post : Program) :
    LockAllocatorAt (pre++lockAllocatorCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++lockAllocatorCode e++post
  have get (i : ℕ) (hi : i<51) : Q[e+i]?=(lockAllocatorCode e)[i]? :=
    inline_append pre _ post i (by exact hi)
  change LockAllocatorAt Q e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<6 at hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [show e+2+6+i=e+(8+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<4 at hi
    rw [show e+2+15+i=e+(17+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl

private theorem lemma92PatternPassLayout_payload_from_fields (σ m n j c : ℕ) :
    let d:=Nat.clog 2 (c+2)
    let cap:=countHashBits σ m j c
    let label:=levelBits σ m j
    let slot:=slotBits (kCnt σ m) n
    cap+cap+label+label+(d+d+d)+(d+1)*slot+6=countPayloadBits σ m n j c := by
  dsimp only
  rw [count_payload_arithmetic]
  unfold countHashBits
  ring

theorem lock_record_words {w σ m n j c off : ℕ} (a : ℕ→BitVec w)
    (pos : 0< j)
    (depth : a 10=BitVec.ofNat w (Nat.clog 2 (c+2))) (cursor : a 329=BitVec.ofNat w off)
    (hash : a 141=BitVec.ofNat w (hashB σ m)) (lab : a 330=BitVec.ofNat w (levelBits σ m j))
    (slot : a 331=BitVec.ofNat w (slotBits (kCnt σ m) n)) :
    let z:=regEval lockRecordArgs a
    let start:=off+(countHeader c).length
    z 0=a 334 ∧ z 20=a 327 ∧ z 21=a 328 ∧ z 23=a 330 ∧ z 24=a 10 ∧
      z 22=BitVec.ofNat w start ∧ z 26=BitVec.ofNat w (countHashBits σ m j c) ∧
      z 329=BitVec.ofNat w (start+countPayloadBits σ m n j c) := by
  intro z start
  let d:=Nat.clog 2 (c+2)
  let one:BitVec w:=1
  let two:=one+one
  let four:=two*two
  let cap:=(four*four+one)*(four+one)*two*a 141*(a 10+a 10+a 10)
  let adr:=(a 329+(a 10+a 10))+one
  have header : adr=BitVec.ofNat w start := by
    dsimp only [adr,start]
    rw [depth,cursor,countHeader_len]
    change (BitVec.ofNat w off+(BitVec.ofNat w d+BitVec.ofNat w d))+BitVec.ofNat w 1=_
    simp only [BitVec.ofNat_add_ofNat]
    congr 1
    dsimp only [d];omega
  have capacity : cap=BitVec.ofNat w (countHashBits σ m j c) := by
    dsimp only [cap,four,two]
    rw [hash,depth]
    change ((BitVec.ofNat w 1+BitVec.ofNat w 1)*(BitVec.ofNat w 1+BitVec.ofNat w 1)*
      ((BitVec.ofNat w 1+BitVec.ofNat w 1)*(BitVec.ofNat w 1+BitVec.ofNat w 1))+BitVec.ofNat w 1)*
      ((BitVec.ofNat w 1+BitVec.ofNat w 1)*(BitVec.ofNat w 1+BitVec.ofNat w 1)+BitVec.ofNat w 1)*
      (BitVec.ofNat w 1+BitVec.ofNat w 1)*BitVec.ofNat w (hashB σ m)*
      (BitVec.ofNat w d+BitVec.ofNat w d+BitVec.ofNat w d)=_
    simp only [BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,countHashBits,if_neg (Nat.ne_of_gt pos),Nat.add_zero]
    congr 1
    dsimp only [d];ring
  have first : z 22=adr ∧ z 26=cap := by
    simp [z,lockRecordArgs,regEval,Assignment.apply,RegOp.eval,adr,cap,four,two,one]
  have last : z 329=adr+cap+cap+a 330+a 330+(a 10+a 10+a 10)+(a 10+one)*a 331+
      ((one+one+one)+(one+one+one)) := by
    simp [z,lockRecordArgs,regEval,Assignment.apply,RegOp.eval,adr,cap,four,two,one]
  refine ⟨?_,?_,?_,?_,?_,first.1.trans header,first.2.trans capacity,?_⟩
  all_goals try { solve | simp [z,lockRecordArgs,regEval,Assignment.apply,RegOp.eval] }
  rw [last,header,capacity,lab,depth,slot]
  change _ + ((BitVec.ofNat w 1+BitVec.ofNat w 1+BitVec.ofNat w 1)+
    (BitVec.ofNat w 1+BitVec.ofNat w 1+BitVec.ofNat w 1))=_
  simp only [show one=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat]
  congr 1
  rw [←lemma92PatternPassLayout_payload_from_fields σ m n j c]
  ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem pattern_promotion_sites (pre post : Program) (stay : ℕ) :
    let Q:=patternPromotionProgram pre post stay
    let e:=pre.length
    (∀ i< trainingDoneOps.length,Q[e+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[e+trainingDoneOps.length+i]?=(trainingLockCode stay (e+19))[i]?) ∧
    LockAllocatorAt Q (e+19) ∧ (lockSamplerPrefix pre stay).length=e+70 := by
  intro Q e
  let S:=lockSamplerPrefix pre stay
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨suffix,eqn⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++suffix at eqn
  have ext : ∃ more,Q=S++more:=by
    rw [eqn];simp only [H,A,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨more,ext⟩:=ext
  let F:=lockCallbackPrefix pre stay
  have flen : F.length=e+19:=by
    simp only [F,lockCallbackPrefix,List.length_append,List.length_map];rfl
  have slen : S.length=e+70:=by
    rw [show S=F++lockAllocatorCode (e+19) from rfl,List.length_append,flen];rfl
  have inc : Q=F++lockAllocatorCode (e+19)++more:=ext
  have one := lock_allocator_placed F more
  rw [flen,←inc] at one
  refine ⟨?_,?_,one,slen⟩
  · intro i hi
    rw [inc]
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.getElem?_map] using
      (inline_append pre (trainingDoneOps.map Assignment.instr)
        (trainingLockCode stay (e+19)++lockAllocatorCode (e+19)++more) i (by simpa only [List.length_map] using hi))
  · intro i hi
    rw [inc]
    have h:=inline_append (pre++trainingDoneOps.map Assignment.instr) (trainingLockCode stay (e+19))
      (lockAllocatorCode (e+19)++more) i (by exact hi)
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.length_append,List.length_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassAllocator -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof OnlineReport

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem lock_allocator_run {w σ m n j c base start entry : ℕ} {Q : Program} (ω : ℕ→BitVec w) (a : Config w)
    (site : LockAllocatorAt Q entry) (pc : a.pc=entry) (pos : 0< j) (head u v : Label)
    (probe : trainingProbeRep (packedLabelWord w σ m j) a (.fixed head u c v))
    (hw : (a.mem 327).toNat=w) (heap : (a.mem 328).toNat=base)
    (cursor : (a.mem 329).toNat=start) (label : (a.mem 330).toNat=levelBits σ m j)
    (slot : (a.mem 331).toNat=slotBits (kCnt σ m) n) (hash : (a.mem 141).toNat=hashB σ m)
    (level : (a.mem 14).toNat=j) (alpha : (a.mem 171).toNat=σ)
    (room : 4*(c+2)<2^w) (fit : start+(countHeader c).length+countPayloadBits σ m n j c<2^w) :
    ∃ t,let z:=run Q ω a t
      z.pc=entry+51 ∧ (trainingProbeRep (packedLabelWord w σ m j) z (.fixed head u c v) ∧
        (z.mem 20).toNat=w ∧ (z.mem 21).toNat=base ∧ (z.mem 22).toNat=start+(countHeader c).length ∧
        (z.mem 23).toNat=levelBits σ m j ∧ (z.mem 24).toNat=Nat.clog 2 (c+2) ∧
        (z.mem 26).toNat=countHashBits σ m j c ∧ (z.mem 14).toNat=j ∧ (z.mem 171).toNat=σ) ∧
      (z.mem 329).toNat=start+(countHeader c).length+countPayloadBits σ m n j c ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ r,r=13 ∨ 15≤ r ∧ r<20 ∨ r=32 ∨ 45< r ∧ r<329 ∨ r=330 ∨ r=331 ∨ 336< r → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪Finset.range 337 := by
  let b:=run Q ω a 2
  obtain ⟨bp,bm,bi,bo,bc,bw⟩:=reg_circuit Q ω lockCountArgs a (by intro i hi;rw [pc];exact site.args i hi)
  change b.mem=regEval lockCountArgs a.mem at bm
  have sameB (r : ℕ) (h : r≠12 ∧ r≠334) : b.mem r=a.mem r:=by
    rw [bm];apply regEval_preserves;simp [regCells,lockCountArgs];omega
  have witness : b.mem 334=a.mem 0 := by rw [bm];simp [lockCountArgs,regEval,Assignment.apply,RegOp.eval]
  have cnt : (b.mem 12).toNat=c := by rw [bm];simp [lockCountArgs,regEval,Assignment.apply,RegOp.eval,probe.2.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : c<2^w)]
  obtain ⟨s,cp,cd,c1,c2,c3,ci,co,cc,cf,cw⟩:=inline_count_width site.save site.log site.restore ω b
    (show b.pc=entry+2 from bp.trans (congrArg (·+2) pc)) cnt room
  let d:=run Q ω b s
  have dPC : d.pc=entry+21:=cp
  have sameD (r : ℕ) (h : 12< r ∧ (r<43 ∨ 45< r) ∧ r≠334) : d.mem r=a.mem r:=by
    refine (cf r ?_).trans (sameB r (by omega));simp [widthPrepCells,saveHeaderArgs,restoreHeaderArgs,regCells];omega
  have wd (r : ℕ) : d.mem r=BitVec.ofNat w (d.mem r).toNat:=by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have val {r x : ℕ} (h : (a.mem r).toNat=x) (loc : 12< r ∧ (r<43 ∨ 45< r) ∧ r≠334) :
      d.mem r=BitVec.ofNat w x:=by rw [wd r, sameD r loc,h]
  have keep334 : d.mem 334=a.mem 0:=(cf 334 (by decide)).trans witness
  let z:=run Q ω d 30
  obtain ⟨zp,zm,zi,zo,zc,zw⟩:=reg_circuit Q ω lockRecordArgs d (by intro i hi;rw [dPC];exact site.record i hi)
  change z.mem=regEval lockRecordArgs d.mem at zm
  have r:=lock_record_words (σ:=σ) (m:=m) (n:=n) (j:=j) (c:=c) d.mem pos
    ((wd 10).trans (congrArg (BitVec.ofNat w) cd)) (val cursor (by decide)) (val hash (by decide))
    (val label (by decide)) (val slot (by decide))
  obtain ⟨wit,hardware,baseWord,labelWord,depth,offset,cap,endHeap⟩:=r
  have preserved (r : ℕ) (h : r∉regCells lockRecordArgs) : z.mem r=d.mem r:=by rw [zm];exact regEval_preserves _ _ _ h
  have nextProbe : trainingProbeRep (packedLabelWord w σ m j) z (.fixed head u c v):=by
    refine training_probe_frame _ _ (c:=a) (d:=z) ?_ probe
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · rw [zm,wit,keep334]
    · exact (preserved 1 (by decide)).trans (c1.trans (sameB 1 (by decide)))
    · exact (preserved 2 (by decide)).trans (c2.trans (sameB 2 (by decide)))
    · exact (preserved 3 (by decide)).trans (c3.trans (sameB 3 (by decide)))
    · exact (preserved 6 (by decide)).trans ((cf 6 (by decide)).trans (sameB 6 (by decide)))
  have outside (r : ℕ) (h : r=13 ∨ 15≤ r ∧ r<20 ∨ r=32 ∨ 45< r ∧ r<329 ∨ r=330 ∨ r=331 ∨ 336< r) : z.mem r=a.mem r:=by
    apply (preserved r ?_).trans (sameD r (by omega));simp [lockRecordArgs,regCells];omega
  have curfit : start+(countHeader c).length<2^w:=by omega
  have capfit : countHashBits σ m j c<2^w:=by dsimp only [countPayloadBits] at fit;omega
  have full : run Q ω a (2+s+30)=z:=by rw [run_add,run_add]
  refine ⟨2+s+30,?_⟩
  dsimp only
  rw [full]
  refine ⟨zp.trans (by rw [dPC];rfl),⟨nextProbe,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,
    zi.trans (ci.trans bi),zo.trans (co.trans bo),zc.trans (cc.trans bc),fun r hr=> outside r (by omega),?_⟩
  · rw [zm,hardware,sameD 327 (by decide),hw]
  · rw [zm,baseWord,sameD 328 (by decide),heap]
  · rw [zm,offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt curfit]
  · rw [zm,labelWord,sameD 330 (by decide),label]
  · rw [zm,depth,cd]
  · rw [zm,cap,BitVec.toNat_ofNat,Nat.mod_eq_of_lt capfit]
  · rw [preserved 14 (by decide),sameD 14 (by decide),level]
  · rw [outside 171 (by decide),alpha]
  · rw [zm,endHeap,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro h ht
    have included : z.written⊆a.written∪Finset.range 337:=by
      rw [show z.written=d.written∪regCells lockRecordArgs from zw]
      apply Finset.union_subset _ ((by decide : regCells lockRecordArgs⊆Finset.range 337).trans Finset.subset_union_right)
      apply (cw s le_rfl).trans
      apply Finset.union_subset _ ((by decide : widthPrepCells⊆Finset.range 337).trans Finset.subset_union_right)
      rw [show b.written=a.written∪regCells lockCountArgs from bw]
      exact Finset.union_subset_union_right (by decide)
    exact (run_written_mono Q ω a ht).trans (full.symm ▸ included)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePatternPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof

private theorem lemma92OnlinePatternPromotion_tail_probe (L : Level) (t : ParseTree) (ts : List ParseTree) (e : L.P=t::ts) :
    discoverEvents .first (levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems))=
      discoverEvents (.symbol (patternHead L)) (patternTail L) := by
  have join : levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems) =
      (nodeItems t).map LevelEvent.leaf ++ .done t.label :: patternTail L := by
    simp [levelTrace,patternTail,e,nodeEvents,lemma92OnlinePatternPromotion_pf,List.append_assoc] <;> rfl
  rw [join,skip_items]
  simp [discoverEvents,probeRead,Probe.locked,patternHead,labels,e,List.getD_eq_getElem?_getD]

theorem learn_probe {σ p : ℕ} (a : ZMod p) (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let B:=seededBuild P T ω; let L:=lvl B j
    discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L) =
      ((.fixed (patternHead L) L.u L.c L.v,(0,0)),some (unreadAfter L)) := by
  let B:=seededBuild P T ω; let L:=lvl B j
  have adj : Adjacent (seededF ω) L (lvl B (j+1)):=adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  have span : L.c+2≤ L.P.length:=adj.span
  obtain ⟨t,ts,e⟩:=List.exists_cons_of_length_pos (show 0< L.P.length by omega)
  have full:=discover_reachable (seededF ω) (rawStr P) (rawStr T) j hj
  change discoverEvents .first (levelTrace (L.P.map lemma92OnlinePatternPromotion_pf) (L.stackP.flatMap nodeItems)) =
    (.fixed (patternHead L) L.u L.c L.v,some (unreadAfter L)) at full
  rw [lemma92OnlinePatternPromotion_tail_probe L t ts e] at full
  have probe:=(discoverDigest_probe a (.symbol (patternHead L)) (0,0) (patternTail L)).trans full
  have rest:=congrArg Prod.snd probe
  have dig:=discoverDigest_cleared a (.symbol (patternHead L)) (0,0) (patternTail L) (unreadAfter L) rest
  generalize hz : discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)=out at probe rest dig ⊢
  rcases out with ⟨⟨q,d⟩,r⟩
  simp only at probe rest dig ⊢
  cases probe
  cases dig
  simpa [B,L] using hz

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeArrival -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof OnlineReport ImplementationProof

private theorem lemma92TrainingProbeArrival_scan_coded {σ m i : ℕ} (q : Probe) (xs : List Label)
    (initial : lemma92TrainingProbeArrival_codedRun σ m i q) (valid : ∀ x∈xs,Coded σ m i x) :
    lemma92TrainingProbeArrival_codedRun σ m i (xs.foldl probeRead q) := by
  induction xs generalizing q with
  | nil => exact initial
  | cons x xs ih =>
    apply ih _ _ (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    have legal := valid x List.mem_cons_self
    cases q with
    | first => trivial
    | symbol h => exact legal
    | counting h u n =>
      by_cases eq : x=u <;> simp [probeRead,lemma92TrainingProbeArrival_codedRun,eq] at initial ⊢
      exact initial
    | fixed => trivial

private theorem lemma92TrainingProbeArrival_unlocked_start (q : Probe) (xs : List Label)
    (final : (xs.foldl probeRead q).locked=false) : q.locked=false := by
  cases q with
  | first | symbol _ | counting _ _ _ => rfl
  | fixed h u c v =>
    have stays : xs.foldl probeRead (.fixed h u c v)=.fixed h u c v := by
      clear final
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    rwa [stays] at final

theorem terminal_probe_prefix_unlocked {σ p : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod p) (pre rest : List (LevelEvent LeafItem Label)) :
    let B := seededBuild P T seed
    let L := lvl B (topIndex B)
    patternTail L=pre++rest →
      ((pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))).locked=false := by
  intro B L split
  let es := patternTail L
  let head := Probe.symbol (patternHead L)
  obtain ⟨no,_,mode⟩ := discover_terminal a (seededF seed) (rawStr P) (rawStr T)
  have result := congrArg Prod.fst (discoverDigest_end a head (0,0) es no)
  change (discoverDigest a head (0,0) es).1.1=(es.filterMap LevelEvent.done?).foldl probeRead head at result
  change (discoverDigest a head (0,0) es).1.1=(if L.c=0 then .symbol (patternHead L)
    else .counting (patternHead L) (terminalSymbol L) L.c) at mode
  have active : ((es.filterMap LevelEvent.done?).foldl probeRead head).locked=false := by
    rw [←result,mode]
    split <;> rfl
  change ((patternTail L).filterMap LevelEvent.done? |>.foldl probeRead head).locked=false at active
  rw [split,List.filterMap_append,List.foldl_append] at active
  exact lemma92TrainingProbeArrival_unlocked_start _ _ active

theorem training_level_compare {w σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (reachable : j≤ topIndex (seededBuild P T seed))
    (pre rest : List (LevelEvent LeafItem Label)) (incoming : Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    let enc := packedLabelWord w σ P.length j
    let q := (pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))
    patternTail L=pre++(.done incoming::rest) → levelBits σ P.length j≤ w →
      trainingProbeComparison enc incoming q := by
  intro B L enc q split fit
  let prior := pre.filterMap LevelEvent.done?
  let later := rest.filterMap LevelEvent.done?
  have all : (patternTail L).filterMap LevelEvent.done?=prior++incoming::later := by
    rw [split,List.filterMap_append]; rfl
  have tree : (patternTail L).filterMap LevelEvent.done?=(L.P.drop 1).map ParseTree.label := by
    simp only [patternTail,trace_completions,List.map_map,Function.comp_def]
  have coded := (levels_coded P T seed hm j reachable).1
  have valid : ∀ x∈prior++incoming::later,Coded σ P.length j x := by
    intro x hx
    rw [←all,tree] at hx
    obtain ⟨node,found,rfl⟩ := List.mem_map.mp hx
    exact coded node (List.mem_of_mem_drop found)
  have earlier := lemma92TrainingProbeArrival_scan_coded (σ:=σ) (m:=P.length) (i:=j) (.symbol (patternHead L)) prior trivial
    (fun x hx => valid x (List.mem_append_left _ hx))
  have received := valid incoming (List.mem_append_right _ List.mem_cons_self)
  have compare : trainingProbeComparison enc incoming q := by
    change lemma92TrainingProbeArrival_codedRun σ P.length j q at earlier
    generalize eqn : q=candidate at earlier ⊢
    cases candidate with
    | counting g u n => exact packed_label_eq_iff received earlier fit
    | first | symbol _ | fixed _ _ _ _ => trivial
  exact compare

end ExactPatternStream.MachineProof
end

/- Stage.TrainingTerminalSink -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport SoundProof ImplementationProof

private theorem lemma92TrainingTerminalSink_unlocked_before_discovery {I : Type} (pre rest unread : List (LevelEvent I Label))
    (q : Probe) (start : q.locked=false) (stops : (discoverEvents q (pre++rest)).2=some unread)
    (after : unread.length < rest.length) : ((pre.filterMap LevelEvent.done?).foldl probeRead q).locked=false := by
  induction pre generalizing q with
  | nil => exact start
  | cons e pre ih =>
    cases e with
    | leaf _ => exact ih q start stops
    | done x =>
      let next := probeRead q x
      by_cases lock : next.locked=true
      · have same : pre++rest=unread := Option.some.inj (by
          simpa only [List.cons_append,discoverEvents,show (probeRead q x).locked=true from lock,
            if_true] using stops)
        have len := congrArg List.length same
        simp only [List.length_append] at len
        omega
      · have active : next.locked=false := Bool.eq_false_iff.mpr lock
        apply ih next active
        simpa only [List.cons_append,discoverEvents,show (probeRead q x).locked=false from active,
          Bool.false_eq_true,if_false] using stops

theorem training_stage_event_domain {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (reach : j≤ topIndex (seededBuild P T seed))
    (pre rest : List (LevelEvent LeafItem Label)) (e : LevelEvent LeafItem Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    trainingStageTrace B j=pre++e::rest →
      (∃ remaining,patternTail L=pre++e::remaining) ∧
      ((pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))).locked=false := by
  intro B L split
  by_cases top : j=topIndex B
  · subst j
    have same : patternTail L=pre++e::rest := by simpa [trainingStageTrace] using split
    exact ⟨⟨rest,same⟩,terminal_probe_prefix_unlocked P T seed a pre (e::rest) same⟩
  · let es := patternTail L
    let unread := unreadAfter L
    let extra := es.drop (es.length-unread.length)
    have short : es.take (es.length-unread.length)=pre++e::rest := by
      simpa only [trainingStageTrace,if_neg top] using split
    have full : es=pre++e::(rest++extra) := by
      calc
        es = es.take (es.length-unread.length) ++ extra := (List.take_append_drop ..).symm
        _ = _ := by rw [short]; simp only [List.append_assoc,List.cons_append]
    have length := congrArg List.length short
    simp only [List.length_take,List.length_append,List.length_cons] at length
    have later : unread.length<(e::(rest++extra)).length := by
      simp only [extra,List.length_append,List.length_cons,List.length_drop]
      omega
    let head := Probe.symbol (patternHead L)
    have active : j< topIndex B := lt_of_le_of_ne reach top
    have correct := learn_probe a P T seed j active
    have proj := discoverDigest_probe a head (0,0) es
    have stops : (discoverEvents head es).2=some unread := by
      rw [←proj]
      exact congrArg Prod.snd correct
    rw [full] at stops
    exact ⟨⟨rest++extra,full⟩,lemma92TrainingTerminalSink_unlocked_before_discovery pre _ unread head rfl stops later⟩

private theorem lemma92TrainingTerminalSink_stopping_completion {I : Type} (es unread : List (LevelEvent I Label)) (q : Probe)
    (stops : (discoverEvents q es).2=some unread) :
    ∃ before x, es=before++(.done x::unread) ∧
      probeRead ((before.filterMap LevelEvent.done?).foldl probeRead q) x=(discoverEvents q es).1 := by
  induction es generalizing q with
  | nil => cases stops
  | cons event es ih =>
    cases event with
    | leaf item =>
      obtain ⟨before,x,shape,state⟩ := ih q stops
      exact ⟨.leaf item::before,x,congrArg (List.cons _) shape,state⟩
    | done x =>
      by_cases lock : (probeRead q x).locked=true
      · have endAt : es=unread := Option.some.inj (by simpa only [discoverEvents,lock,if_true] using stops)
        exact ⟨[],x,congrArg (List.cons _) endAt,by simp [discoverEvents,lock]⟩
      · have next : (discoverEvents (probeRead q x) es).2=some unread := by
          simpa only [discoverEvents,if_neg lock] using stops
        obtain ⟨before,y,shape,state⟩ := ih _ next
        exact ⟨.done x::before,y,congrArg (List.cons _) shape,
          by simpa only [LevelEvent.done_cons_done,List.foldl_cons,discoverEvents,if_neg lock] using state⟩

theorem promoting_stage_last {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let B := seededBuild P T seed
    let L := lvl B j
    ∃ before incoming, trainingStageTrace B j=before++[.done incoming] ∧
      patternTail L=before++(.done incoming::unreadAfter L) ∧
      probeRead ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) incoming=
        .fixed (patternHead L) L.u L.c L.v := by
  intro B L
  let head := Probe.symbol (patternHead L)
  have hash := learn_probe a P T seed j live
  have report : discoverEvents head (patternTail L)=(.fixed (patternHead L) L.u L.c L.v,some (unreadAfter L)) := by
    rw [←discoverDigest_probe a head (0,0) (patternTail L)]
    change discoverDigest a head (0,0) (patternTail L)=_ at hash
    rw [hash]
  obtain ⟨before,x,shape,state⟩ := lemma92TrainingTerminalSink_stopping_completion (patternTail L) (unreadAfter L) head (congrArg Prod.snd report)
  refine ⟨before,x,?_,shape,state.trans (congrArg Prod.fst report)⟩
  change (if j=topIndex B then patternTail L else (patternTail L).take ((patternTail L).length-(unreadAfter L).length))=_
  rw [if_neg live.ne,shape]
  have join : before++(.done x::unreadAfter L)=(before++[.done x])++unreadAfter L := by simp
  rw [join,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem promoting_training_return {w σ p stay promote : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (fit : levelBits σ P.length j≤ w)
    (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ n< trainingDoneOps.length,Q[c.pc+n]?=trainingDoneOps[n]?.map Assignment.instr)
    (route : ∀ n<3,Q[c.pc+trainingDoneOps.length+n]?=(trainingLockCode stay promote)[n]?) (hw : 0< w) :
    let B := seededBuild P T seed
    let L := lvl B j
    let enc := packedLabelWord w σ P.length j
    let t := trainingDoneOps.length+3
    let d := run Q ω c t
    ∃ before incoming, trainingStageTrace B j=before++[.done incoming] ∧
      (c.mem 0=enc incoming → c.mem 8=1 →
      trainingProbeRep enc c ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) →
      d.pc=promote ∧ trainingProbeRep enc d (.fixed (patternHead L) L.u L.c L.v) ∧
      d.mem 4=0 ∧ d.mem 5=0 ∧ d.mem 10=1 ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ (∀ n∉insert 24 (regCells trainingDoneOps),d.mem n=c.mem n) ∧
      ∀ n≤ t,(run Q ω c n).written⊆c.written∪insert 24 (regCells trainingDoneOps)) := by
  intro B L enc t d
  obtain ⟨before,x,phase,full,discovered⟩ := promoting_stage_last P T seed a j live
  refine ⟨before,x,phase,?_⟩
  intro symbol unit rep
  let q := (before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))
  have active := (training_stage_event_domain P T seed a j live.le before [] (.done x) phase).2
  have compare := training_level_compare P T seed hm j live.le before (unreadAfter L) x full fit
  let acc : ProbeAcc p := (q,(0,0),false)
  let mid := run Q ω c trainingDoneOps.length
  obtain ⟨loc,ins,outs,coins,written,frame,model,dl,dv,flag⟩ :=
    training_probe_transition Q ω c a acc enc x code symbol unit active rep compare
  change trainingProbeRep enc mid (probeRead q x) at model
  change probeRead q x=.fixed (patternHead L) L.u L.c L.v at discovered
  rw [discovered] at model
  have locked : mid.mem 10=1 := by
    change mid.mem 10=bitWord w (probeRead q x).locked at flag
    simpa only [discovered,Probe.locked,bitWord,if_true] using flag
  have one : mid.mem 8=1 := (frame 8 (by rw [training_done_charge]; decide)).trans unit
  obtain ⟨atInstall,ins2,outs2,coins2,w2,rest⟩ :=
    training_lock_dispatch route ω mid true hw loc locked one
  have endAt : d=run Q ω mid 3 := run_add Q ω c trainingDoneOps.length 3
  have keep (n : ℕ) (hn : n≠24) : d.mem n=mid.mem n := endAt ▸ rest n hn
  have post := training_probe_frame enc (.fixed (patternHead L) L.u L.c L.v) (c:=mid) (d:=d)
    (fun n hn => keep n (by simp only [Finset.mem_insert,Finset.mem_singleton] at hn; omega)) model
  refine ⟨endAt ▸ atInstall,post,(keep 4 (by decide)).trans dl,(keep 5 (by decide)).trans ?_,
    (keep 10 (by decide)).trans locked,endAt ▸ ins2.trans ins,endAt ▸ outs2.trans outs,
    endAt ▸ coins2.trans coins,?_,?_⟩
  · change mid.mem 5=BitVec.ofNat w (0:ZMod p).val at dv
    simpa using dv
  · intro n hn
    simp only [Finset.mem_insert,not_or] at hn
    exact (keep n hn.1).trans (frame n hn.2)
  · intro n hn
    apply (PackedRAM.run_written_mono Q ω c hn).trans
    change d.written⊆_
    rw [endAt]
    change (run Q ω mid 3).written=insert 24 mid.written at w2
    rw [w2,written]
    exact (Finset.union_insert ..).symm.le

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem PatternPassStorage.frame_exact {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r ∧ r≤339 ∨ 512≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := by
  have wide : 512≤(a.mem 328).toNat:=by rw [h.base];exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have bits (x : ℕ) : readBit c.mem (a.mem 328).toNat x=readBit a.mem (a.mem 328).toNat x:=by
    have hi : 512≤(a.mem 328).toNat+x/w:=wide.trans (Nat.le_add_right ..)
    rw [readBit,eq _ (by omega)];rfl
  refine ⟨(congrArg BitVec.toNat (eq 327 (by decide))).trans h.word,
    (congrArg BitVec.toNat (eq 328 (by decide))).trans h.base,
    (congrArg BitVec.toNat (eq 329 (by decide))).trans h.firstFree,
    (congrArg BitVec.toNat (eq 330 (by decide))).trans h.label,
    (congrArg BitVec.toNat (eq 331 (by decide))).trans h.slot,
    (congrArg BitVec.toNat (eq 14 (by decide))).trans h.level,
    (congrArg BitVec.toNat (eq 171 (by decide))).trans h.alphabet,
    (congrArg BitVec.toNat (eq 141 (by decide))).trans h.hash,
    (congrArg BitVec.toNat (eq 75 (by decide))).trans h.size,
    (congrArg BitVec.toNat (eq 192 (by decide))).trans h.prime,
    (congrArg BitVec.toNat (eq 193 (by decide))).trans h.block,
    (congrArg BitVec.toNat (eq 194 (by decide))).trans h.pack,(eq 337 (by decide)).trans h.rootBits,
    (eq 338 (by decide)).trans h.precision,(eq 339 (by decide)).trans h.rootTerm,h.lengths,?_,?_,?_⟩
  · rw [eq 328 (by decide)]
    intro r hr
    exact (bits (0+r)).trans (h.image r hr)
  · rw [eq 329 (by decide),eq 328 (by decide)]
    intro r hr;exact (bits r).trans (h.fresh r hr)
  · rw [eq 194 (by decide),eq 328 (by decide)]
    exact h.sampler.frame (fun r hr=> eq r (by omega))

theorem PatternPassStorage.frame {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := h.frame_exact (fun r hr=> eq r (by omega))

theorem trained_heap_next (σ m n : ℕ) (B : List Level) (j : ℕ) :
    trainedHeapBits σ m n B (j+1)=trainedPayloadStart σ m n B j+countPayloadBits σ m n j (lvl B j).c := by
  simp only [trainedHeapBits,trainedPayloadStart,startBit,Finset.sum_range_succ,countRecordBits,trainedCounts,Nat.add_assoc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in

theorem pattern_lock_enters_sampler (k : ℕ) : ∃ C : ℕ,∀ {σ w : ℕ}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod (residualPrime T.length P.length σ : ℕ))
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k)
    (wide : C*ell T.length≤ w) (j : ℕ) (pos : 0< j) (live : j< topIndex (seededBuild P T seed))
    {entry stay : ℕ} {Q : Program} (site : LockAllocatorAt Q entry) (ω : Tape w) (c : Config w)
    (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let L:=lvl B j
    let enc:=packedLabelWord w σ m j
    (∀ i< trainingDoneOps.length,Q[c.pc+i]?=trainingDoneOps[i]?.map Assignment.instr) →
    (∀ i<3,Q[c.pc+trainingDoneOps.length+i]?=(trainingLockCode stay entry)[i]?) →
    PatternPassStorage P T seed j c payload initial →
    ∃ before incoming,trainingStageTrace B j=before++[.done incoming] ∧
      (c.mem 0=enc incoming → c.mem 8=1 →
      trainingProbeRep enc c ((before.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))) →
      ∃ t,let z:=run Q ω c t
        z.pc=entry+51 ∧ PromotionSamplingReady P T seed j z payload initial ∧
        (z.mem 329).toNat=trainedHeapBits σ m n B (j+1) ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        (∀ r,r=13 ∨ 15≤ r ∧ r<20 ∨ r=32 ∨ r=170 ∨ r=172 ∨ r=327 ∨ r=328 ∨ r=330 ∨ r=331 ∨ 337≤ r → z.mem r=c.mem r) ∧
        ∀ s≤ t,(run Q ω c s).written⊆c.written∪Finset.range 337) := by
  obtain ⟨A,_,limits⟩:=promotion_machine_width_at_least k
  obtain ⟨D,offsets⟩:=count_records_offsets_fit k
  refine ⟨max A D,?_⟩
  intro σ w P T seed a hm mn hn alpha wide j pos live entry stay Q site ω c payload initial m n B L enc done route data
  have lim:=limits P T seed hm mn hn alpha ((Nat.mul_le_mul_right _ (le_max_left ..)).trans wide) j live
  let base:=recordsBaseAfterSeeds 512 (68*bigL σ m) (w/(2*hashQ (hashB σ m)))
  have baseHigh : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  let start:=trainedHeapBits σ m n B j
  let off:=trainedPayloadStart σ m n B j
  have next : start+(countHeader L.c).length+countPayloadBits σ m n j L.c=trainedHeapBits σ m n B (j+1):=
    (trained_heap_next σ m n B j).symm
  have limit : start+(countHeader L.c).length+countPayloadBits σ m n j L.c<2^w := by
    rw [next]
    exact (offsets P T seed hn hm mn alpha (j+1) live).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (le_max_right ..)).trans wide))
  have labelFit : levelBits σ m j≤ w:=by have h:=lim.metadata;change 2*levelBits σ m j+3*Nat.clog 2 (L.c+2)+1≤ w at h;omega
  have headerFit : (countHeader L.c).length≤ w:=by
    rw [countHeader_len];have boundW:=lim.metadata;change 2*levelBits σ m j+3*Nat.clog 2 (L.c+2)+1≤ w at boundW;omega
  obtain ⟨before,incoming,trace,runDone⟩:=promoting_training_return P T seed a hm j live labelFit Q ω c done route (by have h:=lim.word;omega)
  refine ⟨before,incoming,trace,?_⟩
  intro symbol unit probe
  obtain ⟨loc,locked,_,_,_,di,do',dc,frame,charge⟩:=runDone symbol unit probe
  let t0:=trainingDoneOps.length+3
  let d:=run Q ω c t0
  have after (r : ℕ) (h : 12< r ∧ r≠24) : d.mem r=c.mem r:=by
    apply frame
    rw [training_done_charge]
    simp only [Finset.mem_insert,Finset.mem_singleton];omega
  have store : PatternPassStorage P T seed j d payload initial:=data.frame (fun r hr=> after r (by omega))
  obtain ⟨s,atZ,regs,newFree,zi,zo,zc,preserve,charged⟩:=lock_allocator_run ω d site loc pos
    (patternHead L) L.u L.v locked store.word store.base store.firstFree store.label store.slot store.hash store.level store.alphabet
    (count_width_margin lim.word headerFit) limit
  let z:=run Q ω d s
  have same (r : ℕ) (h : 75≤ r ∧ r<329 ∨ 336< r) : z.mem r=d.mem r:=preserve r (by omega)
  have copied (r : ℕ) : readBit z.mem base r=readBit d.mem base r:=by
    have hi : 336< base+r/w:=lt_of_lt_of_le (by omega : 336< base) (Nat.le_add_right ..)
    rw [readBit,same _ (Or.inr hi)];rfl
  obtain ⟨fixed,hardware,area,atPayload,bits,depth,cap,idx,alphabet⟩:=regs
  have rep : PromotionRegisterInput σ m j L.c base off (patternHead L) L.u L.v z:=
    ⟨fixed,hardware,area,atPayload,bits,depth,cap,idx,alphabet⟩
  have old := store.image
  rw [store.base] at old
  have fresh := store.fresh
  rw [store.base,store.firstFree] at fresh
  have ss := store.sampler
  rw [store.pack,store.base] at ss
  have ready : PromotionSamplingReady P T seed j z payload initial:=
    ⟨rep,store.lengths,fun r hr=>(copied (0+r)).trans (old r hr),fun r hr=>(copied r).trans (fresh r hr),
      ss.frame (fun r hr=> same r (by omega)),(congrArg BitVec.toNat (same 192 (by decide))).trans store.prime,
      (congrArg BitVec.toNat (same 193 (by decide))).trans store.block,(congrArg BitVec.toNat (same 194 (by decide))).trans store.pack,
      (congrArg BitVec.toNat (same 141 (by decide))).trans store.hash,(congrArg BitVec.toNat (same 75 (by decide))).trans store.size⟩
  have full : run Q ω c (t0+s)=z:=run_add ..
  refine ⟨t0+s,?_⟩
  dsimp only
  rw [full]
  refine ⟨atZ,ready,newFree.trans next,zi.trans di,zo.trans do',zc.trans dc,?_,?_⟩
  · intro r hr
    by_cases h : r=32
    · subst r
      
      exact (preserve 32 (by decide)).trans (after 32 (by decide))
    · exact (preserve r (by omega)).trans (after r (by omega))
  · have prior : d.written⊆c.written∪Finset.range 337:=(charge t0 le_rfl).trans (Finset.union_subset_union_right (by rw [training_done_charge];decide))
    have finalWrites : z.written⊆c.written∪Finset.range 337:=(charged s le_rfl).trans (Finset.union_subset prior Finset.subset_union_right)
    intro h ht
    exact (run_written_mono Q ω c ht).trans (full.symm ▸ finalWrites)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

theorem pattern_pass_lock_advance_for_widths (k : ℕ) :
    ∃ W : ℕ, ∀ cw, W≤ cw → ∃ K, PatternPassAdvanceAt k cw K := by
  obtain ⟨C,prepare⟩:=pattern_lock_enters_sampler k
  obtain ⟨W,large,each⟩:=sampled_training_advance_for_widths k
  refine ⟨max C W,?_⟩
  intro cw fits
  have large':=large.trans ((le_max_right C W).trans fits)
  obtain ⟨K,step⟩:=each cw ((le_max_right C W).trans fits)
  refine ⟨K,?_⟩
  intro σ P T pre post stay hm mn twice hn alpha m n w pr Q
  letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
  letI : IsProbabilityMeasure (coinMeasure w):=by unfold coinMeasure;infer_instance
  let p:=hashPrime (hashB σ m)
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have enough : (8*(64*(k+2)+2))*ell n≤ w:=
    Nat.mul_le_mul_right _ ((by omega : 8*(64*(k+2)+2)≤2048*(k+1)).trans large')
  have wide : C*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_left C W).trans fits)
  obtain ⟨_,prfit,pfit,_⟩:=parameter_bounds hm mn hn σpos alpha enough
  have hf : p≤2^w:=by change 2*p<2^w at pfit;omega
  have rf : pr≤2^w:=by change 2*pr<2^w at prfit;omega
  let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
  let one:=FilledDraw.fill (TapeDraw.word (fieldWord p w hf))
  let pair:=(one.prod one).base
  have good : ∀ᵐ ω ∂coinMeasure w,ω∈pair.ready:=(mem_ae_iff_prob_eq_one pair.ready_law.1).mpr pair.ready_law.2
  refine ⟨hf,rf,filled_seed_law σ m pr w hf rf,?_⟩
  filter_upwards [good] with ω regular
  intro seed B i j L D live c fuel payload initial pc data width budget inside cursor
  obtain ⟨done,route,site,length⟩:=pattern_promotion_sites pre post stay
  let S:=lockSamplerPrefix pre stay
  obtain ⟨before,v,trace,unlock⟩:=prepare P T seed (Φ ω).2 hm mn hn alpha wide j (by dsimp only [j];omega) live
    site ω c payload initial (by simpa only [pc] using done) (by simpa only [pc] using route) data
  refine ⟨before,v,trace,?_⟩
  intro symbol unit probe
  obtain ⟨s,loc,entry,free,ins,outs,coins,keep,foot⟩:=unlock symbol unit probe
  let d:=run Q ω c s
  have dPC : d.pc=S.length:=loc.trans (by rw [show S.length=pre.length+70 from length])
  have area : Finset.range 337⊆trainedParentArena w σ m n B j:=
    (Finset.range_mono (by decide : 337≤512)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have within:=(foot s le_rfl).trans (Finset.union_subset inside area)
  obtain ⟨_,_,kR,vRows,kRows,residual,rows,pos⟩:=cursor
  obtain ⟨t,kN,vN,atZ,top,head,zi,zo,coin,next,paused,bank,heap,charged⟩:=step P T S post hm mn twice hn alpha hf rf ω regular i live
    d fuel (Φ ω).2 kR vRows kRows payload initial dPC entry ((keep 13 (by decide)).trans width) ((keep 15 (by decide)).trans budget)
    within (coins.trans pos) residual rows
  let z:=run Q ω d t
  change PromotionTopAt z σ m (j+1) D.w fuel (patternHead D) (d.mem 16) (d.mem 17) (d.mem 32) at top
  have block (r : ℕ) (h : r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ 327≤ r ∧ r≤339) :
      z.mem r=d.mem r:=bank r (by omega) (by omega) (by omega)
  have cache (r : ℕ) (h : r=327 ∨ r=328 ∨ r=330 ∨ r=331 ∨ 337≤ r ∧ r≤339) : z.mem r=c.mem r:=
    (block r (by omega)).trans (keep r (by omega))
  have nextBase : (z.mem 328).toNat=promotionHeapBase w σ m:=(congrArg BitVec.toNat (cache 328 (by decide))).trans data.base
  have nextEnd : (z.mem 329).toNat=trainedHeapBits σ m n B (j+1):=(congrArg BitVec.toNat (block 329 (by decide))).trans free
  have pack : (z.mem 194).toNat=w/(2*hashQ (hashB σ m)):=(congrArg BitVec.toNat (block 194 (by decide))).trans entry.2.2.2.2.2.2.2.1
  obtain ⟨row,lens,img,blank,newBits⟩:=heap
  have height:=(dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.1
  have hmax : topIndex B≤ m+2:=by simpa only [B,m,seededBuild,rawStr,List.length_map] using height
  have word4 : 4*ell n≤ w:=Nat.mul_le_mul_right _ ((by omega : 4≤2048*(k+1)).trans large')
  have maxWord : 4*n<2^w:=(OutputClock.width_cap n).trans_le (Nat.pow_le_pow_right (by decide) word4)
  have hfin : j+1<2^w:=by change m≤ n at mn;change 3≤ n at hn;omega
  have nextStore : PatternPassStorage P T seed (j+1) z (Function.update payload j row) initial:=by
    refine ⟨(congrArg BitVec.toNat (cache 327 (by decide))).trans data.word,nextBase,nextEnd,?_,
      (congrArg BitVec.toNat (cache 331 (by decide))).trans data.slot,?_,?_,?_,?_,?_,?_,pack,(cache 337 (by decide)).trans data.rootBits,
      (cache 338 (by decide)).trans data.precision,(cache 339 (by decide)).trans data.rootTerm,lens,?_,?_,?_⟩
    · rw [cache 330 (by decide),data.label]
      simp only [j,levelBits,Nat.succ_ne_zero,if_false]
    · rw [top.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hfin]
    · exact (congrArg BitVec.toNat (block 171 (by decide))).trans entry.1.alphabet
    · exact (congrArg BitVec.toNat (block 141 (by decide))).trans entry.2.2.2.2.2.2.2.2.1
    · exact (congrArg BitVec.toNat (block 75 (by decide))).trans entry.2.2.2.2.2.2.2.2.2
    · exact (congrArg BitVec.toNat (block 192 (by decide))).trans entry.2.2.2.2.2.1
    · exact (congrArg BitVec.toNat (block 193 (by decide))).trans entry.2.2.2.2.2.2.1
    · rw [nextBase];exact img
    · rw [nextBase,nextEnd];exact blank
    · rw [nextBase,pack];exact paused
  have full : run Q ω c (s+t)=z:=run_add ..
  refine ⟨s+t,?_⟩
  dsimp only
  rw [full]
  refine ⟨atZ.trans (by rw [show S.length=pre.length+70 from length]),
    ?_,head,zi.trans ins,zo.trans outs,⟨hf,rf,kR,vN,kN,residual,next,coin⟩,⟨row,nextStore,newBits⟩,
    (bank 170 (by decide) (by decide) (by decide)).trans (keep 170 (by decide)),
    (bank 172 (by decide) (by decide) (by decide)).trans (keep 172 (by decide)),?_⟩
  · simpa only [show d.mem 16=c.mem 16 from keep 16 (by decide),show d.mem 17=c.mem 17 from keep 17 (by decide),
      show d.mem 32=c.mem 32 from keep 32 (by decide)] using top
  · intro h hh
    have tail:=charged t le_rfl
    have monotone : (run Q ω c h).written⊆z.written:=full ▸ (run_written_mono Q ω c hh)
    have bitCost : spaceBits w (run Q ω c h)≤ spaceBits w z:=Nat.mul_le_mul_left _ (Finset.card_le_card monotone)
    exact ⟨monotone.trans tail.1,(Nat.cast_le.mpr bitCost).trans tail.2⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem solution (k : ℕ) :
    ∃ W : ℕ, ∀ cw, W≤ cw → ∃ K, PatternPassAdvanceAt k cw K :=
  @ExactPatternStream.ImplementationProof.pattern_pass_lock_advance_for_widths k
