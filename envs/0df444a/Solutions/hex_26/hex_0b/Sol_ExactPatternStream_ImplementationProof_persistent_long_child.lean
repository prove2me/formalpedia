-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.persistent_long_child
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:38:32.000526+00:00
-- url     : https://prove2.me/submissions/43906833-cdac-4301-b171-6d669ea671e8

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
import Theorems.hex_07.hex_ce.Thm_ExactPatternStream_ImplementationProof_long_child_counter

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.CounterStackImage -/
section
namespace ExactPatternStream.CounterProof
open PackedRAM

theorem slot_read_exact {w : ℕ} {mem : ℕ→BitVec w} {base off width digit : ℕ}
    (xs : List ℕ) (image : SlotsAt mem base off width (digit::xs))
    (fit : digit < 2^width) (result : BitVec w)
    (bits : ∀ j,result.getLsbD j=if j < width then readBit mem base (off+j) else false) :
    result=BitVec.ofNat w digit := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bits,BitVec.getLsbD_ofNat]
  by_cases bound : j < width
  · simp [bound,h,image.1 j bound]
  · have above := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega : width ≤ j)))
    simp [bound,above]

end ExactPatternStream.CounterProof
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

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem decode_reversed_test_bits {c d : Nat} (fit : c<2^d) :
    (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).toNat=c := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).getLsbD j=c.testBit j
  rw [BitVec.getLsbD_ofBoolListBE,show ((List.range d).reverse.map fun j => c.testBit j).length=d by simp]
  by_cases h : j< d
  · have valid : d-1-j< d := by omega
    have rev : d-1-(d-1-j)=j := by omega
    simp [h,List.getD_eq_getElem?_getD,valid,List.getElem_reverse,rev]
  · have p : 2^d≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit p)]

end ExactPatternStream.PackedRAM
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

theorem counter_fields_length (width : ℕ) (ds : List ℕ) :
    (counterFields width ds).length = ds.length * width := by
  induction ds with
  | nil => simp [counterFields]
  | cons d ds ih =>
    change (counterField width d ++ counterFields width ds).length = _
    simp [ih,counterField,Nat.succ_mul,Nat.add_comm]

theorem header_image_append_iff {w base off : ℕ} (c : Config w) (x y : List Bool) :
    HeaderImage c base off (x++y) ↔
      HeaderImage c base off x ∧ HeaderImage c base (off+x.length) y := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [h j (by simp only [List.length_append]; omega),List.getElem?_append_left hj]
    · rw [Nat.add_assoc,h _ (by simp only [List.length_append]; omega),
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · rintro ⟨hx,hy⟩ j hj
    by_cases h : j < x.length
    · rw [List.getElem?_append_left h,hx _ h]
    · have q := Nat.le_of_not_gt h
      rw [List.getElem?_append_right q]
      have atBit := hy (j-x.length) (by simp only [List.length_append] at hj; omega)
      rwa [show off+x.length+(j-x.length)=off+j by omega] at atBit

theorem counter_fields_image {w base off width : ℕ} (c : Config w) (ds : List ℕ) :
    HeaderImage c base off (counterFields width ds) ↔ SlotsAt c.mem base off width ds := by
  induction ds generalizing off with
  | nil => simp [counterFields,HeaderImage,SlotsAt]
  | cons d ds ih =>
    change HeaderImage c base off (counterField width d ++ counterFields width ds) ↔ _ ∧ _
    rw [header_image_append_iff, ih]
    have sz : (counterField width d).length = width := by simp [counterField]
    rw [sz]
    apply and_congr_left
    intro _
    constructor
    · intro image j hj
      simpa [counterField,List.getElem?_ofFn,hj] using image j (by rw [sz]; exact hj)
    · intro image j hj
      have inside : j < width := sz ▸ hj
      simpa [counterField,List.getElem?_ofFn,inside] using image j inside

theorem counter_record_prefix_length (h u c : ℕ) (seed hash : Fin h → Bool)
    (x y : Fin u → Bool) (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) :
    (counterRecordPrefix h u c seed hash x y tr r q).length =
      2*h + 2*u + Nat.clog 2 (2*(c+2)) + 2*Nat.clog 2 (c+2) := by
  simp only [counterRecordPrefix,List.length_append,counterField,List.length_ofFn]
  omega

end ExactPatternStream.CounterProof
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

/- Stage.LabelWordBits -/
section
namespace ExactPatternStream.MachineProof

theorem label_word_read_bit {w : Nat} (bits : List Bool) (fit : bits.length ≤ w)
    (j : Nat) (index : j < bits.length) :
    (((BitVec.ofBoolListBE bits).setWidth w >>> (bits.length-1-j)) &&& 1).toNat =
      (bits.getD j false).toNat := by
  let v := (BitVec.ofBoolListBE bits).setWidth w
  have shift : bits.length-1-j < bits.length := by omega
  have back : bits.length-1-(bits.length-1-j) = j := by omega
  have hw : 0 < w := by omega
  have hwShift : bits.length-1-j < w := Nat.lt_of_lt_of_le shift fit
  have low : v.getLsbD (bits.length-1-j) = bits.getD j false := by
    simp only [v,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
      decide_eq_true hwShift,decide_eq_true shift,back,Bool.true_and]
  change ((v >>> (bits.length-1-j)) &&& (1#w)).toNat = _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.toNat_setWidth_of_le hw,
    BitVec.toNat_ofBool,BitVec.getLsbD_ushiftRight]
  simpa only [Nat.add_zero] using congrArg Bool.toNat low

end ExactPatternStream.MachineProof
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

theorem packed_label_shift_mask {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (((packedLabelWord w σ m i x) >>> (levelBits σ m i-1-j)) &&& 1).toNat =
      ((codeLabel σ m i x).getD j false).toNat := by
  simpa only [packedLabelWord,code_width legal] using
    label_word_read_bit (codeLabel σ m i x) ((code_width legal).trans_le fit) j
      (hj.trans_eq (code_width legal).symm)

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

theorem seeded_label_word_fits (k n m σ i : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (small : n ≤ 2*m) (nonempty : 1 ≤ σ) (alphabet : σ ≤ n^k) :
    levelBits σ m i ≤ (2*(64*(k+1)+33))*ell n := by
  let A := Nat.clog 2 (m+σ)
  let L := bigL σ m
  let w := (2*(64*(k+1)+33))*ell n
  let p : ℕ := residualPrime n m σ
  have A2 : 2 ≤ A := by
    by_contra! insufficient
    have b : m+σ ≤ 2^A := Nat.le_pow_clog (by decide) _
    have h : 2^A ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qBound : Nat.clog 2 L ≤ 2*A := by
    apply Nat.clog_le_of_le_pow
    change 8*A ≤ 2^(2*A)
    rcases Nat.eq_or_lt_of_le A2 with h | h
    · rw [← h]
      decide
    · calc
        8*A ≤ 8*2^A := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2^(3+A) := by rw [pow_add]; rfl
        _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) (by omega)
  have pAbove : 2^(4*L) < p := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have pSquare : p*p ≤ 2^w := residual_square_fits k n m σ hmn hn alphabet
  have squareBelow : 2^(8*L) < p*p := by
    rw [show 8*L=4*L+4*L by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pAbove pAbove
  have wLarge : 8*L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (squareBelow.trans_le pSquare)
  have LA : L=8*A := rfl
  obtain ⟨_,root,rest⟩ := packed_widths nonempty (by omega : 1 ≤ m)
  cases i with
  | zero =>
    apply root.trans
    change L ≤ w
    omega
  | succ j =>
    apply (rest (j+1) (by omega)).trans
    change 2*(16*Nat.clog 2 L) ≤ w
    omega

end ExactPatternStream.MachineProof
end

/- Stage.LinearEvaluation -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92LinearEvaluation_step_local {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) {P : Program} {I : Instr}
    (lookup : P[c.pc]?=some I) (ok : isStraight I=true) :
    step P ω c=localInstruction ω c I ∧ (step P ω c).pc=c.pc+1 := by
  cases I <;> simp [isStraight] at ok <;> simp [localInstruction,atBase,step,lookup,Config.assign]

theorem run_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (P body : Program) (c : Config w)
    (lookup : ∀ i, i < body.length → P[c.pc+i]?=body[i]?)
    (straight : body.all isStraight=true) :
    run P ω c body.length=body.foldl (localInstruction ω) c := by
  induction body generalizing c with
  | nil => rfl
  | cons op ops ih =>
    have li : P[c.pc]?=some op := by simpa using lookup 0 (by simp)
    simp only [List.all_cons,Bool.and_eq_true] at straight
    obtain ⟨act,pc⟩:=lemma92LinearEvaluation_step_local ω c li straight.1
    rw [List.length_cons,run_succ_first,List.foldl_cons,←act]
    apply ih _ _ straight.2
    intro i hi
    have l:=lookup (i+1) (by simpa using hi)
    simpa [pc,Nat.add_assoc,Nat.add_comm 1 i] using l

theorem own_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (body : Program) (c : Config w)
    (pc : c.pc=0) (straight : body.all isStraight=true) :
    run body ω c body.length=body.foldl (localInstruction ω) c :=
  run_instruction_fold ω body body c (by simp [pc]) straight

end ExactPatternStream.MachineProof
end

/- Stage.HashReaderPacked -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

theorem lowBits_bit {w q : ℕ} (hq : q ≤ w) (j : ℕ) : (lowBits w q).getLsbD j=decide (j < q) := by
  rw [lowBits,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
  rw [decide_eq_decide]
  omega

theorem windowBits_bit {w o q : ℕ} (lo hi : BitVec w) (ho : o < w) (hq : q ≤ w) (j : ℕ) :
    (windowBits lo hi o q).getLsbD j =
      if j < q then if o+j < w then lo.getLsbD (o+j) else hi.getLsbD (o+j-w) else false := by
  rw [windowBits,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,lowBits_bit hq]
  by_cases hj : j < q
  · have jw : j < w := by omega
    by_cases h : o+j < w
    · simp [hj,h,jw,show j < w-o by omega]
    · simp [hj,h,jw,show ¬j < w-o by omega,BitVec.getLsbD_of_ge lo _ (by omega : w ≤ o+j),
        show j-(w-o)=o+j-w by omega]
  · simp [hj]

theorem heap_window {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ) (hq : q ≤ w) (j : ℕ) :
    (windowBits (mem (base+i/w)) (mem (base+i/w+1)) (i%w) q).getLsbD j =
      (if j < q then readBit mem base (i+j) else false) := by
  have ho:=Nat.mod_lt i hw
  rw [windowBits_bit _ _ ho hq]
  by_cases hj : j < q
  · rw [if_pos hj,if_pos hj]
    have pos : i+j=i%w+j+(i/w)*w := by have e:=Nat.div_add_mod' i w; omega
    rw [readBit,pos,Nat.add_mul_div_right _ _ hw,Nat.add_mul_mod_self_right]
    by_cases small : i%w+j < w
    · simp [small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
    · have rem : (i%w+j-w) < w := by omega
      have mod : (i%w+j)%w=i%w+j-w := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt rem]
      have div : (i%w+j)/w=1 := by
        have upper : (i%w+j)/w<2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        have lower : 1≤(i%w+j)/w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        omega
      simp [small,mod,div]; congr 2 <;> omega
  · simp [hj]

theorem get_field_word {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) :
    (run getFieldCode ω c 16).mem 7=windowBits (c.mem (base+i/w)) (c.mem (base+i/w+1)) (i%w) q := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [field,sw]; exact hq),sw,field]
  have r0 (k : ℕ) (hk : k < 11) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 11) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 11) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 11) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 16=getFieldCode.length by rfl,own_instruction_fold ω getFieldCode c pc (by decide)]
  simp [getFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,windowBits,lowBits]

theorem packed_field_read {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    ((run getFieldCode ω c 16).mem 7).getLsbD j=if j < q then readBit c.mem base (i+j) else false := by
  rw [get_field_word hw hq ω c pc ix sw bs field safe cap,heap_window hw _ _ _ _ hq]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPackedWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92HashReaderPackedWrite_masked_bit {w : ℕ} (old mask src : BitVec w) (j : ℕ) :
    (maskedWord old mask src).getLsbD j=if mask.getLsbD j then src.getLsbD j else old.getLsbD j := by
  cases a : old.getLsbD j <;> cases b : mask.getLsbD j <;> cases d : src.getLsbD j <;>
    simp [maskedWord,a,b,d]

theorem write_window_lo {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) (hj : j < w) :
    ((writeWindow lo hi src o q).1).getLsbD j=
      if o ≤ j ∧ j < o+q then src.getLsbD (j-o) else lo.getLsbD j := by
  simp only [writeWindow,lemma92HashReaderPackedWrite_masked_bit,BitVec.getLsbD_shiftLeft,hj,decide_true,Bool.true_and,lowBits_bit hq]
  by_cases h : j < o
  · simp [h,(Nat.not_le.mpr h)]
  · by_cases hi : j < o+q
    · simp [h,hi,show o ≤ j by omega,show j-o < q by omega]
    · simp [h,hi,show ¬j-o < q by omega]

theorem write_window_hi {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) :
    ((writeWindow lo hi src o q).2).getLsbD j=
      if w-o+j < q then src.getLsbD (w-o+j) else hi.getLsbD j := by
  simp [writeWindow,lemma92HashReaderPackedWrite_masked_bit,lowBits_bit hq]

theorem write_field_bit {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ)
    (src : BitVec w) (hq : q ≤ w) (j : ℕ) :
    readBit (writeField mem base i q src) base j =
      if i ≤ j ∧ j < i+q then src.getLsbD (j-i) else readBit mem base j := by
  have hi:=Nat.mod_lt i hw
  have hj:=Nat.mod_lt j hw
  have di:=Nat.div_add_mod' i w
  have dj:=Nat.div_add_mod' j w
  by_cases same : j/w=i/w
  · have addr : base+j/w=base+i/w := by rw [same]
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).1 := by
      rw [addr]
      simp [writeField, Nat.ne_of_lt (Nat.lt_succ_self (base+i/w))]
    rw [same] at dj
    have eq : (i%w ≤ j%w ∧ j%w < i%w+q) ↔ (i ≤ j ∧ j < i+q) := by omega
    have diff : j%w-i%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_lo hq _ _ _ _ _ hj]
    simp only [eq]
    rw [diff,addr]
  by_cases next : j/w=i/w+1
  · have addr : base+j/w=base+i/w+1 := by omega
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).2 := by
      rw [addr]
      simp [writeField]
    rw [next,Nat.add_mul,one_mul] at dj
    have eq : w-i%w+j%w < q ↔ i ≤ j ∧ j < i+q := by omega
    have diff : w-i%w+j%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_hi hq]
    simp only [eq]
    rw [diff,addr]
  have ne0 : base+j/w≠base+i/w := by omega
  have ne1 : base+j/w≠base+i/w+1 := by omega
  have out : ¬(i ≤ j ∧ j < i+q) := by
    rintro ⟨hle,hrt⟩
    have jm : i/w ≤ j/w := Nat.div_le_div_right hle
    have upper : j/w ≤ i/w+1 := by
      have bound : j<(i/w+2)*w := by rw [Nat.add_mul]; omega
      have v: j/w < i/w+2 := (Nat.div_lt_iff_lt_mul hw).mpr bound
      omega
    omega
  simp [readBit,writeField,Function.update_of_ne ne1,Function.update_of_ne ne0,out]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem put_field_words {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (r : ℕ) (hr : 16 ≤ r) :
    (run putFieldCode ω c 26).mem r = writeField c.mem base i q (c.mem 15) r := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [fw,sw]; exact hq),sw,fw]
  have r0 (k : ℕ) (hk : k < 16) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 16) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 16) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 16) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  have reg (k : ℕ) (hk : k < 16) : r≠k := (hk.trans_le hr).ne.symm
  by_cases e : r=base+i/w <;> by_cases f : r=base+i/w+1
  · omega
  all_goals simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,writeField,
    writeWindow,maskedWord,lowBits,e,f,reg]

theorem packed_field_write {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    readBit (run putFieldCode ω c 26).mem base j =
      if i ≤ j ∧ j < i+q then (c.mem 15).getLsbD (j-i) else readBit c.mem base j := by
  rw [←write_field_bit hw c.mem base i q (c.mem 15) hq j]
  unfold readBit
  rw [put_field_words hw hq ω c pc ix sw bs fw safe cap _ (safe.trans (Nat.le_add_right _ _))]

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldStoreFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldStoreFrame_put_field_straight (I : Instr) (h : I ∈ putFieldCode) :
    FallThrough I := by
  simp only [putFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem lemma92PackedFieldStoreFrame_put_field_local_frame {w base i : ℕ} (hw : 0< w)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (index : (c.mem 1).toNat=i)
    (width : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=base) (safe : 16≤ base)
    (cap : base+i/w+1<2^w) :
    let d := run putFieldCode ω c 26
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written ⊆ c.written∪putFieldCells base i w := by
  have address : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w=base+i/w := by
    rw [index,width,area,Nat.mod_eq_of_lt (by omega)]
  have scratch (r : ℕ) (hr : r<16) : r≠base+i/w :=
    (hr.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have writer (r : ℕ) (hr : r<16) : r∈c.written∪putFieldCells base i w :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hr))
  have word0 : base+i/w ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  have word1 : base+i/w+1 ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,
    BitVec.udiv_eq,address,Nat.mod_eq_of_lt cap,BitVec.toNat_one hw,scratch,Finset.insert_subset_iff,word0,word1,writer,
    Finset.subset_union_left]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in

theorem inline_packed_field_store {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j<26,Q[entry+j]?=putFieldCode[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0< w) (hq : q≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 16≤ base) (cap : base+i/w+1<2^w) :
    let d := run Q ω c 26
    d.pc=entry+26 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if i ≤ j ∧ j < (i + q) then (c.mem 15).getLsbD (j-i) else readBit c.mem base j) ∧
    (∀ a∉putFieldCells base i w,d.mem a=c.mem a) ∧
    ∀ t≤26,(run Q ω c t).written ⊆ c.written∪putFieldCells base i w := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=putFieldCode)
    code lemma92PackedFieldStoreFrame_put_field_straight z rfl 26 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,writes⟩ := lemma92PackedFieldStoreFrame_put_field_local_frame hw ω z rfl index width area safe cap
  have bits (j : ℕ) :=
    packed_field_write hw hq ω z rfl index width area field safe cap j
  have keeps (a : ℕ) (away : a∉putFieldCells base i w) :
      (run putFieldCode ω z 26).mem a=z.mem a := by
    have outside : 16≤ a ∧ a≠base+i/w ∧ a≠base+i/w+1 := by
      simpa [putFieldCells,not_lt,and_assoc,and_comm,and_left_comm] using away
    rw [put_field_words hw hq ω z rfl index width area field safe cap a outside.1]
    simp [writeField,Function.update_of_ne outside.2.1,Function.update_of_ne outside.2.2]
  generalize hResult : run putFieldCode ω z 26 = result at loc halt input output coin writes bits keeps
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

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

/- Stage.PackedFieldReadFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldReadFrame_get_field_straight (I : Instr) (h : I∈getFieldCode) :
    FallThrough I := by
  simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PackedFieldReadFrame_get_field_local_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run getFieldCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪getFieldCells := by
  have once (z : Config w) :
      let d := step getFieldCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
    cases f : getFieldCode[z.pc]? with
    | none => simp [step,f,Finset.subset_union_left]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have changeReg (r : ℕ) (v : BitVec w) (dst : r∈getFieldCells) :
          let d := z.assign r v
          d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
          (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
        refine ⟨rfl,rfl,rfl,?_,?_⟩
        · intro a away
          have ne : a≠r := fun h=> away (h.symm ▸ dst)
          exact Function.update_of_ne ne _ _
        · change insert r z.written⊆z.written∪getFieldCells
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ dst,Finset.subset_union_left⟩
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 6 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 8 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,Finset.subset_union_left⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,writes⟩ := once (run getFieldCode ω c t)
    refine ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),?_⟩
    exact writes.trans (Finset.union_subset ih.2.2.2.2 Finset.subset_union_right)

theorem inline_packed_field_read {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0 < w) (hq : q ≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1 < 2^w) :
    let d := run Q ω c 16
    d.pc=entry+16 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,(d.mem 7).getLsbD j = if j < q then readBit c.mem base (i+j) else false) ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧
    ∀ t ≤ 16,(run Q ω c t).written⊆c.written∪getFieldCells := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=getFieldCode)
    code lemma92PackedFieldReadFrame_get_field_straight z rfl 16 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,keeps,writes⟩ := lemma92PackedFieldReadFrame_get_field_local_frame ω z 16
  have bits (j : ℕ) := packed_field_read hw hq ω z rfl index width area field safe cap j
  generalize state : run getFieldCode ω z 16 = d at loc halt input output coin keeps writes bits
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.CounterSlots -/
section
namespace ExactPatternStream.CounterProof

theorem decode_cell {k N : ℕ} (x : Cell k N) : decodeDigit k (cellDigit x)=unpack x := by
  obtain ⟨m,e⟩:=x
  simp [cellDigit,decodeDigit,unpack,Nat.add_mul_div_left,Nat.mod_eq_of_lt m.isLt,
    Nat.div_eq_of_lt m.isLt]

theorem digit_bounded {k N : ℕ} (x : Cell k N) : cellDigit x<2^slotBits k N := by
  let b:=2^(k+1)
  let h:=Nat.clog 2 (Nat.log 2 N+1)
  have cap : Nat.log 2 N+1≤2^h := Nat.le_pow_clog (by decide) _
  have e : x.2.val+1≤2^h := (Nat.succ_le_of_lt x.2.isLt).trans cap
  have m : x.1.val< b := x.1.isLt
  have large:=Nat.mul_le_mul_left b e
  rw [Nat.mul_succ] at large
  have factor : 2^slotBits k N=2*(b*2^h) := by
    change 2^(k+2+h)=_; rw [pow_add,pow_succ]; dsimp [b]; ring
  rw [factor]; change 1+(x.1.val+b*x.2.val)< _
  have : 0< b*2^h := by dsimp [b]; positivity
  omega

theorem slots_init {k N : ℕ} (d : Cell k N) (t : ℕ) :
    slotsOf t (pipeInit d t)=(List.replicate t 0,cellDigit d) := by
  induction t <;> simp_all [slotsOf,pipeInit,List.replicate_succ]

theorem push_slots_correct {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) (x : Cell k N) :
    pushSlots k N (slotsOf t s).1 (slotsOf t s).2 (cellDigit x)=
      slotsOf t (pipeStep (cellMerge k N) t s x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨new,q⟩:=s
    cases new with
    | none => rfl
    | some y =>
      have pos : cellDigit y≠0 := by simp [cellDigit]
      have merge : mergeDigit k N (cellDigit y) (cellDigit x)=cellDigit (cellMerge k N y x) := by
        simp [mergeDigit,decode_cell,cellMerge]
      simp [slotsOf,pushSlots,pos,pipeStep,merge,ih]

theorem slots_fold (k N t : ℕ) (xs : List (ℕ×ℕ)) (s : Pipe (Cell k N) t) :
    xs.foldl (slotsRead k N) (slotsOf t s)=
      slotsOf t ((xs.map (pack k N)).foldl (pipeStep (cellMerge k N) t) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons z zs ih => simp [slotsRead,push_slots_correct,ih]

end ExactPatternStream.CounterProof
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

end ExactPatternStream.SoundProof
end

/- Stage.CounterPackedAlphaFacts -/
section
namespace ExactPatternStream.MachineProof
open SoundProof

private theorem lemma92CounterPackedAlphaFacts_zero_tail_value (n : ℕ) :
    (BitVec.ofBoolListBE (List.replicate n false)).toNat=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,BitVec.ofBoolListBE,BitVec.toNat_cons',ih]

private theorem lemma92CounterPackedAlphaFacts_last_digit (pre : List Bool) (a : Bool) :
    (pre++[a]).getD ((pre++[a]).length-1) false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem packed_marker_word (w σ m i : ℕ) (fit : levelBits σ m i ≤ w) :
    packedLabelWord w σ m i (.marker i) =
      if i=0 then BitVec.ofNat w (σ+1) else (1:BitVec w) <<< (levelBits σ m i-1) := by
  have bound := (code_width (Coded.marker (σ:=σ) (m:=m) i)).trans_le fit
  apply BitVec.eq_of_toNat_eq
  cases i with
  | zero =>
    have small : σ+1 < 2^(levelBits σ m 0) := (Nat.lt_succ_self (σ+1)).trans_le (Nat.le_pow_clog (by decide) _)
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le bound]
    change (BitVec.ofBoolListBE (natBits (levelBits σ m 0) (σ+1))).toNat = (σ+1)%2^w
    unfold natBits
    rw [PackedRAM.decode_reversed_test_bits small,Nat.mod_eq_of_lt
      (small.trans_le (Nat.pow_le_pow_right (by decide) fit))]
  | succ i =>
    let tail := hashB σ m+bCnt σ m+1
    have size : levelBits σ m (i+1)=tail+1 := by simp [levelBits,tail]; omega
    have hw : 0 < w := by omega
    have power : 2^tail < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le bound]
    change (BitVec.ofBoolListBE (true::List.replicate tail false)).toNat =
      ((1:BitVec w) <<< (levelBits σ m (i+1)-1)).toNat
    have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    simp only [BitVec.ofBoolListBE,BitVec.toNat_cons',List.length_replicate,Bool.toNat_true,
      lemma92CounterPackedAlphaFacts_zero_tail_value,Nat.add_zero,size,Nat.add_sub_cancel,BitVec.toNat_shiftLeft,unit,
      Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt power]

theorem packed_alpha_source {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) :
    (if i=0 then bitWord w (!(decide (x=.marker i))) else packedLabelWord w σ m i x &&& 1) =
      bitWord w (alphaOf x) := by
  cases i with
  | zero => cases legal <;> simp [alphaOf]
  | succ i =>
    let size := levelBits σ m (i+1)
    have pos : 0 < size := by simp [size,levelBits] <;> omega
    have bit := packed_label_shift_mask legal fit (size-1) (by omega)
    change (((packedLabelWord w σ m (i+1) x) >>> (size-1-(size-1))) &&& 1).toNat = _ at bit
    rw [Nat.sub_self,BitVec.ushiftRight_zero] at bit
    have hlast : (codeLabel σ m (i+1) x).getD (size-1) false = alphaOf x := by
      rw [show size = (codeLabel σ m (i+1) x).length from (code_width legal).symm]
      cases legal with
      | marker =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,alphaOf,List.replicate_succ']
        exact lemma92CounterPackedAlphaFacts_last_digit (true::List.replicate (hashB σ m+bCnt σ m) false) false
      | @node _ y z a hw hm he =>
        have eqn : codeLabel σ m (i+1) (.node y z a)=(false::(y++codeCnt σ m z))++[a] := by
          simp [codeLabel,List.append_assoc]
        rw [eqn]
        exact lemma92CounterPackedAlphaFacts_last_digit _ _
    rw [hlast] at bit
    simp only [Nat.succ_ne_zero,if_false]
    apply BitVec.eq_of_toNat_eq
    rw [bit]
    have hw : 0 < w := pos.trans_le fit
    cases alphaOf x <;> simp [bitWord,BitVec.toNat_one hw]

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

end ExactPatternStream.MachineProof
end

/- Stage.CounterSlotWidth -/
section
namespace ExactPatternStream.CounterProof

theorem counter_slot_width_fit (k n m σ : ℕ) (hmn : m ≤ n) (hσ : σ ≤ n^k) :
    let w := (2*(64*(k+1)+33))*ell n
    slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w := by
  let e := ell n
  let w := (2*(64*(k+1)+33))*e
  have ePos : 1 ≤ e := le_max_left _ _
  have nFit : n+1 ≤ 2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let b := (k+1)*e
  have nBound : n ≤ 2^b := by
    exact (Nat.le_of_succ_le nFit).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have sBound : σ ≤ 2^b := by
    calc
      σ ≤ n^k := hσ
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_succ_le nFit) _
      _ ≤ 2^b := by
        rw [←pow_mul,Nat.mul_comm e k]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have total : m+σ ≤ 2^(b+1) := by rw [pow_succ]; omega
  have big : bigL σ m ≤ 8*(b+1) := by
    unfold bigL
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow total)
  have prec : kCnt σ m ≤ 4*bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1<2)).le
  have exponent : Nat.clog 2 (Nat.log 2 n+1) ≤ e :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.log_le_self 2 n) 1).trans nFit)
  have wf : w=128*b+66*e := by dsimp [w,b]; ring
  have extra : e+1 ≤ w := by omega
  change slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w
  constructor
  · unfold slotBits
    omega
  · have nBelow : n < 2^e := nFit
    calc
      2*n < 2*2^e := Nat.mul_lt_mul_of_pos_left nBelow (by decide)
      _ = 2^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) extra

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackGroupTrace -/
section
namespace ExactPatternStream.CounterProof

theorem slots_layout {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) :
    (slotsOf t s).1.length = t ∧
      (∀ d ∈ (slotsOf t s).1, d < 2 ^ slotBits k N) ∧
      (slotsOf t s).2 < 2 ^ slotBits k N := by
  induction t with
  | zero => exact ⟨rfl, by simp [slotsOf], digit_bounded _⟩
  | succ t ih =>
    obtain ⟨x,s⟩ := s
    obtain ⟨len,fields,root⟩ := ih s
    refine ⟨congrArg Nat.succ len, ?_, root⟩
    intro d hd
    rcases List.mem_cons.mp hd with head | tail
    · subst d
      cases x with
      | none => exact pow_pos (by decide) _
      | some a => exact digit_bounded a
    · exact fields d tail

end ExactPatternStream.CounterProof
end

/- Stage.CounterRecordAlphaField -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader

private theorem lemma92CounterRecordAlphaField_and_bit (w : ℕ) (a b : Bool) :
    bitWord w a &&& bitWord w b = bitWord w (a && b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92CounterRecordAlphaField_or_bit (w : ℕ) (a b : Bool) :
    bitWord w a ||| bitWord w b = bitWord w (a || b) := by
  cases a <;> cases b <;> simp [bitWord]

private theorem lemma92CounterRecordAlphaField_neg_bit (w : ℕ) (b : Bool) :
    1 ^^^ bitWord w b = bitWord w (!b) := by cases b <;> simp [bitWord]

theorem counter_alpha_registers {w : ℕ} (m : ℕ→BitVec w) (i : ℕ) (u v x : Label)
    (q : AlphaState) (done spare : Bool)
    (child : m 0=bitWord w (alphaOf x)) (eu : m 1=bitWord w (decide (x=u)))
    (ev : m 2=bitWord w (decide (x=v))) (mark : m 3=bitWord w (decide (x=Label.marker i)))
    (start : m 4=bitWord w (counterAlphaFlags q done spare 0))
    (good : m 5=bitWord w (counterAlphaFlags q done spare 1)) :
    let d := regEval counterAlphaOps m
    let next := alphaRead i u v q x
    d 4=bitWord w (counterAlphaFlags next done spare 0) ∧
    d 5=bitWord w (counterAlphaFlags next done spare 1) ∧
    d 6=bitWord w (counterAlphaFlags next done spare 2) := by
  have answer : regEval counterAlphaOps m 6 = m 4 &&& ((m 5 &&& m 2) ||| m 3) := rfl
  have middle : regEval counterAlphaOps m 5 = (m 4 &&& (m 5 &&& m 1)) ||| ((1 ^^^ m 4) &&& m 0) := rfl
  have present : regEval counterAlphaOps m 4 = 1 := rfl
  dsimp only
  rw [present,middle,answer,child,eu,ev,mark,start,good]
  simp only [lemma92CounterRecordAlphaField_and_bit,lemma92CounterRecordAlphaField_or_bit,lemma92CounterRecordAlphaField_neg_bit]
  cases q with
  | none => simp [counterAlphaFlags,alphaRead,alphaOut,bitWord]
  | some p => cases p; simp [counterAlphaFlags,alphaRead,alphaOut,bitWord,Bool.or_comm]

theorem counter_alpha_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< counterAlphaOps.length,Q[c.pc+j]?=counterAlphaOps[j]?.map Assignment.instr)
    (i : ℕ) (u v x : Label) (q : AlphaState) (done spare : Bool)
    (child : c.mem 0=bitWord w (alphaOf x)) (eu : c.mem 1=bitWord w (decide (x=u)))
    (ev : c.mem 2=bitWord w (decide (x=v))) (mark : c.mem 3=bitWord w (decide (x=Label.marker i)))
    (start : c.mem 4=bitWord w (counterAlphaFlags q done spare 0))
    (good : c.mem 5=bitWord w (counterAlphaFlags q done spare 1)) :
    let d := run Q ω c 10
    let next := alphaRead i u v q x
    d.pc=c.pc+10 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written=c.written∪regCells counterAlphaOps ∧
    d.mem 4=bitWord w (counterAlphaFlags next done spare 0) ∧
    d.mem 5=bitWord w (counterAlphaFlags next done spare 1) ∧
    d.mem 6=bitWord w (counterAlphaFlags next done spare 2) := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q ω counterAlphaOps c code
  refine ⟨pc,inp,out,coin,wr,?_⟩
  change (run Q ω c counterAlphaOps.length).mem 4 = _ ∧
    (run Q ω c counterAlphaOps.length).mem 5 = _ ∧ (run Q ω c counterAlphaOps.length).mem 6 = _
  rw [mem]
  exact counter_alpha_registers c.mem i u v x q done spare child eu ev mark start good

end ExactPatternStream.MachineProof
end

/- Stage.CounterPackedAlphaInput -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof PackedRAM GroupReader

private theorem lemma92CounterPackedAlphaInput_alphaSelect_bit {w : ℕ} (b : Bool) (x y : BitVec w) :
    lemma92CounterPackedAlphaInput_alphaSelect (MachineProof.bitWord w b) x y = if b then x else y := by
  cases b <;> simp [lemma92CounterPackedAlphaInput_alphaSelect,MachineProof.bitWord,BitVec.sub_add_cancel]

private theorem lemma92CounterPackedAlphaInput_minus_bit {w : ℕ} (b : Bool) :
    1-MachineProof.bitWord w b = MachineProof.bitWord w (!b) := by cases b <;> simp [MachineProof.bitWord]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem prepare_packed_alpha {w σ m i : ℕ} (mem : ℕ → BitVec w) (x u v : Label)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (fit : levelBits σ m i ≤ w)
    (arriving : mem 37=packedLabelWord w σ m i x)
    (first : mem 44=packedLabelWord w σ m i u) (second : mem 45=packedLabelWord w σ m i v)
    (level : (mem 40).toNat=i) (size : (mem 39).toNat=σ) (width : (mem 46).toNat=levelBits σ m i) :
    let d := regEval packedAlphaInputOps mem
    d 0=MachineProof.bitWord w (alphaOf x) ∧ d 1=MachineProof.bitWord w (decide (x=u)) ∧
    d 2=MachineProof.bitWord w (decide (x=v)) ∧ d 3=MachineProof.bitWord w (decide (x=.marker i)) ∧
    d 4=mem 4 ∧ d 5=mem 5 := by
  let d := regEval packedAlphaInputOps mem
  let rz := eqWord (mem 40) 0
  let shifted := (1:BitVec w) <<< (mem 46-1).toNat
  let marker := lemma92CounterPackedAlphaInput_alphaSelect rz (mem 39+1) shifted
  have positive : 0 < levelBits σ m i := by
    cases i with
    | zero => exact Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < σ+2)
    | succ => simp [levelBits]
  have hw := positive.trans_le fit
  have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have rzero : mem 40=0 ↔ i=0 := by rw [←BitVec.toNat_inj,level]; rfl
  have flag : rz=MachineProof.bitWord w (decide (i=0)) := by simp only [rz,eqWord_correct,rzero]
  have larg : (1 : BitVec w) ≤ mem 46 := by rw [BitVec.le_def,unit,width]; exact positive
  have shift : (mem 46-1).toNat=levelBits σ m i-1 := by rw [BitVec.toNat_sub_of_le larg,width,unit]
  have sig : mem 39+1=BitVec.ofNat w (σ+1) := by rw [←size,BitVec.ofNat_add]; simp
  have mark : marker = packedLabelWord w σ m i (.marker i) := by
    simp only [marker,flag,lemma92CounterPackedAlphaInput_alphaSelect_bit,sig,shifted,shift,packed_marker_word w σ m i fit,decide_eq_true_eq]
  have equal (p : Label) (hp : Coded σ m i p) :
      eqWord (packedLabelWord w σ m i x) (packedLabelWord w σ m i p)=MachineProof.bitWord w (decide (x=p)) := by
    simp only [eqWord_correct,packed_label_eq_iff xGood hp fit]
  have e3 : eqWord (mem 37) marker=MachineProof.bitWord w (decide (x=.marker i)) := by
    rw [arriving,mark]; exact equal _ (Coded.marker _)
  have h0 : d 0=lemma92CounterPackedAlphaInput_alphaSelect rz (1-eqWord (mem 37) marker) (mem 37 &&& 1) := by
    simp [d,packedAlphaInputOps,eqOps,regEval,Assignment.apply,RegOp.eval,lemma92CounterPackedAlphaInput_alphaSelect,eqWord,marker,rz,shifted]
  have h1 : d 1=eqWord (mem 37) (mem 44) := rfl
  have h2 : d 2=eqWord (mem 37) (mem 45) := rfl
  have h3 : d 3=eqWord (mem 37) marker := by
    simp [d,packedAlphaInputOps,eqOps,regEval,Assignment.apply,RegOp.eval,lemma92CounterPackedAlphaInput_alphaSelect,eqWord,marker,rz,shifted]
  refine ⟨?_,h1.trans (by rw [arriving,first]; exact equal _ uGood),
    h2.trans (by rw [arriving,second]; exact equal _ vGood),h3.trans e3,rfl,rfl⟩
  change d 0=MachineProof.bitWord w (alphaOf x)
  rw [h0,e3,lemma92CounterPackedAlphaInput_minus_bit,flag,lemma92CounterPackedAlphaInput_alphaSelect_bit,arriving]
  simpa only [decide_eq_true_eq] using packed_alpha_source xGood fit

theorem packed_alpha_transition {Q : Program} {w σ m i : ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (inputs : ∀ j < packedAlphaInputOps.length,Q[c.pc+j]?=packedAlphaInputOps[j]?.map Assignment.instr)
    (update : ∀ j < 10,Q[c.pc+packedAlphaInputOps.length+j]?=counterAlphaOps[j]?.map Assignment.instr)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v) (fit : levelBits σ m i ≤ w)
    (arriving : c.mem 37=packedLabelWord w σ m i x)
    (first : c.mem 44=packedLabelWord w σ m i u) (second : c.mem 45=packedLabelWord w σ m i v)
    (level : (c.mem 40).toNat=i) (size : (c.mem 39).toNat=σ) (width : (c.mem 46).toNat=levelBits σ m i)
    (present : c.mem 4=MachineProof.bitWord w (counterAlphaFlags q done spare 0))
    (good : c.mem 5=MachineProof.bitWord w (counterAlphaFlags q done spare 1)) :
    let ticks := packedAlphaInputOps.length+10
    let d := run Q ω c ticks
    let next := alphaRead i u v q x
    d.pc=c.pc+ticks ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 4=MachineProof.bitWord w (counterAlphaFlags next done spare 0) ∧
    d.mem 5=MachineProof.bitWord w (counterAlphaFlags next done spare 1) ∧
    d.mem 6=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
    ∀ t ≤ ticks,(run Q ω c t).written ⊆ c.written∪Finset.range 11 := by
  let a := run Q ω c packedAlphaInputOps.length
  obtain ⟨loc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω packedAlphaInputOps c inputs
  obtain ⟨flag,eu,ev,marker,p,g⟩ := prepare_packed_alpha c.mem x u v xGood uGood vGood fit
    arriving first second level size width
  change a.mem=regEval packedAlphaInputOps c.mem at mem
  obtain ⟨pc,i',o',coin',used,n4,n5,n6⟩ := counter_alpha_block Q ω a
    (by rw [show a.pc=c.pc+packedAlphaInputOps.length from loc]; exact update) i u v x q done spare
    (mem ▸ flag) (mem ▸ eu) (mem ▸ ev) (mem ▸ marker) (mem ▸ p.trans present) (mem ▸ g.trans good)
  have initial : a.written ⊆ c.written∪Finset.range 11 := writes.le.trans (Finset.union_subset_union_right
    (by decide : regCells packedAlphaInputOps ⊆ Finset.range 11))
  have final := used.le.trans (Finset.union_subset initial ((by decide : regCells counterAlphaOps ⊆ Finset.range 11).trans
    Finset.subset_union_right))
  dsimp only
  rw [run_add]
  refine ⟨pc.trans (congrArg (·+10) loc),i'.trans inp,o'.trans out,coin'.trans coin,n4,n5,n6,?_⟩
  intro t ht
  exact (run_written_mono Q ω c ht).trans (by rw [run_add]; exact final)

end ExactPatternStream.MachineProof
end

/- Stage.CounterTrainedLabels -/
section
namespace ExactPatternStream.SoundProof

private theorem lemma92CounterTrainedLabels_training_values (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree)
    (A C : List Bool) (RP RT sP sT : List ParseTree) :
    let B := buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j < topIndex B, let L := lvl B j
      L.u=(labels L.P).getD 1 default ∧ L.v=(labels L.P).getD (L.c+1) default := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs
    · simp [topIndex]
    · simp [topIndex]
    · intro j hj
      cases j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j =>
        apply ih
        simp only [topIndex,List.length_cons] at hj ⊢
        omega

theorem trained_labels_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1 ≤ P.length) (j : ℕ) (active : j < topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    Coded σ P.length L.i L.u ∧ Coded σ P.length L.i L.v := by
  intro L
  have trained := lemma92CounterTrainedLabels_training_values (seededF seed) ((rawStr P).length+2) 0 1 _ _ _ _ [] [] [] [] j active
  change L.u=(labels L.P).getD 1 default ∧ L.v=(labels L.P).getD (L.c+1) default at trained
  have valid := (levels_coded P T seed hm j (Nat.le_of_lt active)).1
  have index : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j (Nat.le_of_lt active)).1
  have span : L.c+2 ≤ L.P.length := (adjacent (seededF seed) (rawStr P) (rawStr T) j active).span
  have len : (labels L.P).length=L.P.length := by simp [labels]
  have lookup (a : ℕ) (h : a < (labels L.P).length) :
      Coded σ P.length L.i ((labels L.P).getD a default) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some,index]
    obtain ⟨z,hz,eqn⟩ := List.mem_map.mp (List.getElem_mem h : (labels L.P)[a] ∈ labels L.P)
    rw [←eqn]
    exact valid z hz
  exact ⟨trained.1 ▸ lookup 1 (by omega),trained.2 ▸ lookup (L.c+1) (by omega)⟩

end ExactPatternStream.SoundProof
end

/- Stage.CounterArrivalIndex -/
section
namespace ExactPatternStream.ImplementationProof
open CompletenessProof

theorem aligned_child_cut {α β : Type*} (f : α→β) (Z : List α) (g r : ℕ)
    (positive : 0< g) (live : r< Z.length) :
    let q := r/g
    let i := r%g
    let xs := (slice Z (q*g) ((q+1)*g)).map f
    i< xs.length ∧ xs.length≤ g ∧ xs[i]?=some (f Z[r]) ∧
      xs=xs.take i++f Z[r]::xs.drop (i+1) := by
  intro q i xs
  have split : q*g+i=r := Nat.div_add_mod' r g
  have limit : i< g := Nat.mod_lt r positive
  have size : xs.length=min g (Z.length-q*g) := by
    simp [xs,slice,Nat.succ_mul]
  have valid : i< xs.length := by rw [size]; omega
  have elt : xs[i]=f Z[r] := by
    simp only [xs,slice,List.getElem_map,List.getElem_take,List.getElem_drop]
    simp only [split]
  refine ⟨valid,by omega,by rw [List.getElem?_eq_getElem valid,elt],?_⟩
  rw [←elt,←List.drop_eq_getElem_cons valid,List.take_append_drop]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM

theorem arriving_label_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) → Coded σ P.length L.i (Z[r]'hr).2.label := by
  intro L S A side Z r hr
  have ind : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le).1
  have coded := levels_coded P T seed hm j hj.le
  change (∀ t∈L.P, Coded σ P.length j t.label) ∧ (∀ t∈L.T, Coded σ P.length j t.label) at coded
  rw [←ind] at coded
  have legal : ∀ t∈S, Coded σ P.length L.i t.label := by
    rcases side with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact coded.1
    · exact coded.2
  have hz : Z[r]∈Z := List.getElem_mem hr
  exact expand_coded σ P.length L.i L.w S _ legal _ (List.of_mem_zip hz).2

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionDormantRecords -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem DormantProjectionAt.during {w d b base jobs frames : Nat} {c e : Config w} {s : ProjectionParserWords}
    (stored : DormantProjectionAt c d b base jobs frames s)
    (stable : ∀ j,frames ≤ j → j < jobs+(d+1)*(4*hashQ b+2) → readBit e.mem base j=readBit c.mem base j) :
    DormantProjectionAt e d b base jobs frames s := by
  obtain ⟨old,image,prior⟩:=stored
  exact ⟨old,image,fun j lo hi=>(stable j lo hi).trans (prior j lo hi)⟩

end ExactPatternStream.HashProof
end

/- Stage.LongChildProjection -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

theorem LongChildArgs.frame {w σ m i c base start : ℕ} {a e : Config w} {x : Label}
    (h : LongChildArgs a σ m i c base start x) (keep : ∀ j<48,e.mem j=a.mem j) :
    LongChildArgs e σ m i c base start x := by
  constructor <;> rw [keep _ (by decide)] <;>
    first | exact h.ptr | exact h.word | exact h.heap | exact h.depth | exact h.count | exact h.prime |
      exact h.scale | exact h.root | exact h.wid | exact h.label

end ExactPatternStream.HashProof
end

/- Stage.LongChildRecordImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM SoundProof HashProof CounterProof

theorem long_child_record_prefix {w base start σ m i c : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2)),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    HeaderImage a base start front → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
        bit< start+front.length → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem) := by
  intro h b s old u v q res rem front work image fits frame
  let tail:=List.ofFn u ++ List.ofFn v ++ counterField (Nat.clog 2 (2*(c+2))) (2*q.1.val+q.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) res.val ++ counterField (Nat.clog 2 (c+2)) rem.val
  have flat (f : Fin h→Bool) : counterRecordPrefix h b c s f u v q res rem=
      List.ofFn s++(List.ofFn f++tail) := by simp only [counterRecordPrefix,tail,List.append_assoc]
  rw [flat]
  rw [show front=List.ofFn s++(List.ofFn old++tail) from flat old] at image
  have length : front.length=2*h+tail.length := by simp only [front,flat,List.length_append,List.length_ofFn];omega
  obtain ⟨seed,rest⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,extra⟩:=(header_image_append_iff a _ _).mp rest
  simp only [List.length_ofFn] at extra
  apply (header_image_append_iff z _ _).mpr
  rw [List.length_ofFn]
  refine ⟨?_,(header_image_append_iff z _ _).mpr ⟨?_,?_⟩⟩
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    apply (frame _ (.inl (by change start+l< start+h;omega)) (by rw [length];omega)).trans (seed l hl)
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    simp [List.getElem?_ofFn,inside,work]
  · simp only [List.length_ofFn]
    intro l hl
    exact (frame _ (.inr (by omega)) (by rw [length];omega)).trans (extra l hl)

theorem long_child_record_image {w base start σ m i c width : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2))
      (before after : List ℕ) (tail : List Bool),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let stack:=start+front.length
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    after.length=before.length →
    HeaderImage a base start (front++(counterFields width before++tail)) →
    SlotsAt z.mem base stack width after → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
      (bit< stack ∨ stack+before.length*width≤ bit) → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem++(counterFields width after++tail)) := by
  intro h b s old u v q res rem before after tail front stack work size image slots fit frame
  have fixed : (counterRecordPrefix h b c s work u v q res rem).length=front.length := by
    simp only [front,counter_record_prefix_length]
  have large : start+2*h≤ stack := by
    dsimp only [stack,front]
    rw [counter_record_prefix_length]
    omega
  obtain ⟨head,body⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,flags⟩:=(header_image_append_iff a _ _).mp body
  apply (header_image_append_iff z _ _).mpr
  refine ⟨long_child_record_prefix a z s old u v q res rem head fit (fun bit out ht=> frame bit out (.inl ht)),?_⟩
  rw [fixed]
  apply (header_image_append_iff z _ _).mpr
  refine ⟨(counter_fields_image z _).mpr slots,?_⟩
  rw [counter_fields_length,size]
  rw [counter_fields_length] at flags
  intro l hl
  have ge : stack+before.length*width≤ start+front.length+before.length*width+l := Nat.le_add_right .. 
  exact (frame _ (.inr (fit.trans (large.trans (by omega)))) (.inr ge)).trans (flags l hl)

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterLoadTrained -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

theorem trained_words_at {w base off h u c : ℕ} (a : Config w)
    (seed hash : Fin h → Bool) (first second : BitVec w)
    (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) (tail : List Bool)
    (image : HeaderImage a base off (counterRecordPrefix h u c seed hash
      (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r q ++ tail)) :
    SlotsAt a.mem base (off+2*h) u [first.toNat,second.toNat] := by
  let pre := List.ofFn seed ++ List.ofFn hash
  let rest := counterField (Nat.clog 2 (2*(c+2))) (2*tr.1.val+tr.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) r.val ++ counterField (Nat.clog 2 (c+2)) q.val ++ tail
  have all : HeaderImage a base off (pre ++ (counterFields u [first.toNat,second.toNat] ++ rest)) := by
    simpa [counterRecordPrefix,pre,rest,counterField,counterFields,List.append_assoc] using image
  obtain ⟨_,suffix⟩ := (header_image_append_iff a pre _).mp all
  have sz : pre.length=2*h := by simp [pre]; omega
  rw [sz] at suffix
  exact (counter_fields_image a _).mp ((header_image_append_iff a _ rest).mp suffix).1

set_option maxHeartbeats 800000 in

theorem load_trained_words {Q : Program} {w base off width entry : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (u v : BitVec w) (pc : c.pc=entry)
    (code : ∀ j < 36,Q[entry+j]?=loadTrainedCode[j]?)
    (image : SlotsAt c.mem base off width [u.toNat,v.toNat])
    (uFits : u.toNat < 2^width) (vFits : v.toNat < 2^width) (safe : 47 ≤ base)
    (hw : 0 < w) (fit : width ≤ w) (cursor : off+width < 2^w) (cap : base+(off+width)/w+1 < 2^w)
    (position : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    let d := run Q tape c 36
    d.pc=entry+36 ∧ d.mem 44=u ∧ d.mem 45=v ∧ (d.mem 46).toNat=width ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ (Finset.range 11∪{44,45,46}:Finset ℕ), d.mem i=c.mem i) ∧
    ∀ t ≤ 36,(run Q tape c t).written ⊆ c.written∪(Finset.range 11∪{44,45,46}) := by
  let touched : Finset ℕ := Finset.range 11∪{44,45,46}
  have small : getFieldCells ⊆ Finset.range 11 := by decide
  have cells : getFieldCells ⊆ touched := small.trans Finset.subset_union_left
  have first (j : ℕ) (hj : j < 16) : Q[entry+j]?=getFieldCode[j]? := by
    rw [code j (by omega)]
    simp only [loadTrainedCode,List.append_assoc,List.getElem?_append_left (show j < getFieldCode.length from hj)]
  have get1 := inline_packed_field_read first tape c pc hw fit position word area field (by omega)
    ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_add_right off width)) base) 1).trans_lt cap)
  obtain ⟨pcA,inpA,outA,coinA,bitsA,keepA,usedA⟩ := get1
  let a := run Q tape c 16
  have uAt : a.mem 7=u := (slot_read_exact _ image uFits _ bitsA).trans (by simp)
  have copy (j : ℕ) (hj : j < 3) :
      Q[a.pc+j]?=saveTrainedFirstOps[j]?.map Assignment.instr := by
    rw [show a.pc=entry+16 from pcA,Nat.add_assoc,code (16+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcB,mB,inB,outB,coinB,usedB⟩ := reg_circuit Q tape saveTrainedFirstOps a copy
  let b := run Q tape a 3
  change b.mem=regEval saveTrainedFirstOps a.mem at mB
  have addrB : (b.mem 1).toNat = off+width := by
    rw [mB]
    change (a.mem 1+a.mem 4).toNat=_
    rw [BitVec.toNat_add,show a.mem 1=c.mem 1 from keepA 1 (by decide),
      show a.mem 4=c.mem 4 from keepA 4 (by decide),position,field,Nat.mod_eq_of_lt cursor]
  have savedB : b.mem 44=u := by rw [mB]; change (a.mem 7 ||| a.mem 7)=u; simpa using uAt
  have widthB : (b.mem 46).toNat=width := by
    rw [mB]
    change (a.mem 4 ||| a.mem 4).toNat=width
    simpa only [BitVec.or_self,show a.mem 4=c.mem 4 from keepA 4 (by decide)] using field
  have lowB (i : ℕ) (hi : i ∉ ({1,44,46}:Finset ℕ)) : b.mem i=a.mem i := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [mB]
    simp [saveTrainedFirstOps,regEval,Assignment.apply,Function.update_of_ne,hi.1,hi.2.1,hi.2.2]
  have heap (j : ℕ) : readBit b.mem base j=readBit c.mem base j := by
    have ge := safe.trans (Nat.le_add_right base (j/w))
    unfold readBit
    rw [lowB,keepA]
    · exact fun h=>(Nat.not_lt_of_ge (show 11 ≤ base+j/w by omega)) (Finset.mem_range.mp (small h))
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have second (j : ℕ) (hj : j < 16) : Q[entry+19+j]?=getFieldCode[j]? := by
    rw [Nat.add_assoc,code (19+j) (by omega)]
    interval_cases j <;> rfl
  have pcB' : b.pc=entry+19 := pcB.trans (congrArg (·+3) pcA)
  have next := slots_same (b:=b.mem) _ image.2 (fun j _=> heap j)
  obtain ⟨pcE,inE,outE,coinE,bitsE,keepE,usedE⟩ := inline_packed_field_read second tape b pcB' hw fit
    addrB (by rw [lowB 2 (by decide),keepA 2 (by decide)]; exact word)
    (by rw [lowB 3 (by decide),keepA 3 (by decide)]; exact area)
    (by rw [lowB 4 (by decide),keepA 4 (by decide)]; exact field) (by omega) cap
  let e := run Q tape b 16
  have vAt : e.mem 7=v := (slot_read_exact [] next vFits _ bitsE).trans (by simp)
  let d := e.assign 45 v
  have final : step Q tape e=d := by
    have inst : Q[entry+35]?=some (.bor 45 7 7) := code 35 (by decide)
    rw [step,show e.pc=entry+35 from pcE,inst]
    simp [d,vAt]
  have total : run Q tape c 36=d := by
    change run Q tape c (16+(3+(16+1)))=_
    rw [run_add,run_add,run_succ]; exact final
  have ba : b.written ⊆ c.written∪touched := usedB.le.trans (Finset.union_subset
    ((usedA 16 le_rfl).trans (Finset.union_subset_union_right cells))
    ((by decide : regCells saveTrainedFirstOps ⊆ touched).trans Finset.subset_union_right))
  have ea := (usedE 16 le_rfl).trans (Finset.union_subset ba (cells.trans Finset.subset_union_right))
  dsimp only
  rw [total]
  refine ⟨congrArg (·+1) pcE,?_,?_,?_,inE.trans (inB.trans inpA),outE.trans (outB.trans outA),
    coinE.trans (coinB.trans coinA),?_,?_⟩
  · exact (show d.mem 44=e.mem 44 from rfl).trans ((keepE 44 (by decide)).trans savedB)
  · simp [d,Config.assign]
  · exact (congrArg BitVec.toNat (show d.mem 46=b.mem 46 from keepE 46 (by decide))).trans widthB
  · intro i hi
    have nc : i ∉ getFieldCells := fun h=> hi (cells h)
    have n45 : i ≠ 45 := by
      intro h
      subst i
      exact hi (by decide)
    have nB : i ∉ ({1,44,46}:Finset ℕ) := fun h=> hi ((by decide : ({1,44,46}:Finset ℕ) ⊆ touched) h)
    change Function.update e.mem 45 v i=c.mem i
    exact (Function.update_of_ne n45 _ _).trans ((keepE i nc).trans ((lowB i nB).trans (keepA i nc)))
  · intro t ht
    apply (run_written_mono Q tape c ht).trans
    rw [total]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide : 45 ∈ touched),ea⟩

end ExactPatternStream.CounterProof
end

/- Stage.CounterTrainedAddress -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof

theorem trained_address {Q : Program} {w σ m i c start : ℕ} (tape : ℕ → BitVec w) (a : Config w)
    (code : ∀ j < 6,Q[a.pc+j]?=trainedAddressOps[j]?.map Assignment.instr)
    (ptr : a.mem 1=BitVec.ofNat w start) (depth : a.mem 10=BitVec.ofNat w (Nat.clog 2 (c+2)))
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (labelSize : (a.mem 36).toNat=levelBits σ m i)
    (room : start+2*countHashBits σ m i c < 2^w) :
    let d := run Q tape a 6
    d.pc=a.pc+6 ∧ (d.mem 1).toNat=start+2*countHashBits σ m i c ∧
    (d.mem 4).toNat=levelBits σ m i ∧ d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
    (∀ j ∉ ({1,4,9}:Finset ℕ),d.mem j=a.mem j) ∧ d.written=a.written∪{1,4,9} := by
  obtain ⟨loc,mem,inp,out,coin,wr⟩ := reg_circuit Q tape trainedAddressOps a code
  let d := run Q tape a 6
  change d.mem=regEval trainedAddressOps a.mem at mem
  have index : (d.mem 1).toNat=start+2*countHashBits σ m i c := by
    rw [mem]
    change (a.mem 1+a.mem 34*((a.mem 10+a.mem 10+a.mem 10)+a.mem 35)).toNat=_
    rw [ptr,scale,depth,root,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,
      ←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat]
    have size : start+(340*hashB σ m)*(Nat.clog 2 (c+2)+Nat.clog 2 (c+2)+
        Nat.clog 2 (c+2)+(if i=0 then bigL σ m else 0))=start+2*countHashBits σ m i c := by
      unfold countHashBits; ring
    rw [size,Nat.mod_eq_of_lt room]
  have field : (d.mem 4).toNat=levelBits σ m i := by
    rw [mem]; change (a.mem 36 ||| a.mem 36).toNat=_; simpa using labelSize
  refine ⟨loc,index,field,inp,out,coin,?_,wr.trans (congrArg (a.written ∪ ·)
    (by decide : regCells trainedAddressOps=({1,4,9}:Finset ℕ)))⟩
  intro j h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [show (run Q tape a 6).mem=regEval trainedAddressOps a.mem from mem]
  simp [trainedAddressOps,regEval,Assignment.apply,Function.update_of_ne,h.1,h.2.1,h.2.2]

end ExactPatternStream.CounterProof
end

/- Stage.CounterReadTrainedRecord -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof ImplementationProof SoundProof

private theorem lemma92CounterReadTrainedRecord_packed_label_fits_field {w σ m i : ℕ} {x : Label}
    (legal : Coded σ m i x) (fit : levelBits σ m i ≤ w) :
    (packedLabelWord w σ m i x).toNat < 2^levelBits σ m i := by
  rw [packedLabelWord,BitVec.toNat_setWidth_of_le ((code_width legal).trans_le fit),←code_width legal]
  exact (BitVec.ofBoolListBE _).isLt

theorem read_trained_record {Q : Program} {w σ m i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (u v : Label)
    (site : ∀ j < 42,Q[a.pc+j]?=trainedRecordCode[j]?)
    (legalU : Coded σ m i u) (legalV : Coded σ m i v) (safe : 47 ≤ base) (hw : 0 < w) :
    let h := countHashBits σ m i count
    let width := levelBits σ m i
    let pos := start+2*h
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r q : Fin (count+2)) (tail : List Bool),
      HeaderImage a base start (counterRecordPrefix h width count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r q ++ tail) →
      width ≤ w → pos+width < 2^w → base+(pos+width)/w+1 < 2^w →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w (Nat.clog 2 (count+2)) →
      a.mem 34=BitVec.ofNat w (340*hashB σ m) → a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) →
      (a.mem 36).toNat=width →
      let d := run Q tape a 42
      d.pc=a.pc+42 ∧ d.mem 44=first ∧ d.mem 45=second ∧ (d.mem 46).toNat=width ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j ∉ (Finset.range 11∪{44,45,46}:Finset ℕ), d.mem j=a.mem j) ∧
      ∀ t ≤ 42,(run Q tape a t).written ⊆ a.written∪(Finset.range 11∪{44,45,46}) := by
  intro h width pos first second seed hash tr r q tail encoded fit cursor cap ptr word heap depth scale root size
  let touched : Finset ℕ := Finset.range 11∪{44,45,46}
  have addrCode (j : ℕ) (hj : j < 6) : Q[a.pc+j]?=trainedAddressOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [trainedRecordCode,List.getElem?_append_left (show j < (trainedAddressOps.map Assignment.instr).length from hj),List.getElem?_map]
  have readCode (j : ℕ) (hj : j < 36) : Q[a.pc+6+j]?=loadTrainedCode[j]? := by
    rw [Nat.add_assoc,site (6+j) (by omega),trainedRecordCode,List.getElem?_append_right
      (show (trainedAddressOps.map Assignment.instr).length ≤ 6+j from Nat.le_add_right 6 j)]
    simp only [show (trainedAddressOps.map Assignment.instr).length=6 from rfl,Nat.add_sub_cancel_left]
  let b := run Q tape a 6
  obtain ⟨pc,addr,field,inp,out,coin,frame,writes⟩ := trained_address tape a addrCode ptr depth
    scale root size ((Nat.le_add_right pos width).trans_lt cursor)
  have image := trained_words_at a seed hash first second tr r q tail encoded
  have slots : SlotsAt b.mem base pos width [first.toNat,second.toNat] := by
    apply slots_same _ image
    intro j _
    unfold readBit
    rw [frame]
    have large := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨done,uAt,vAt,wAt,in',out',coin',keep,used⟩ := load_trained_words tape b first second pc readCode slots
    (lemma92CounterReadTrainedRecord_packed_label_fits_field legalU fit) (lemma92CounterReadTrainedRecord_packed_label_fits_field legalV fit) safe hw fit cursor cap
    addr ((congrArg BitVec.toNat (frame 2 (by decide))).trans word)
    ((congrArg BitVec.toNat (frame 3 (by decide))).trans heap) field
  have affected : ({1,4,9}:Finset ℕ) ⊆ touched := by decide
  have initial : b.written ⊆ a.written∪touched := writes.le.trans (Finset.union_subset_union_right affected)
  have endCharge := (used 36 le_rfl).trans (Finset.union_subset initial Finset.subset_union_right)
  dsimp only
  rw [show 42=6+36 by rfl,run_add]
  refine ⟨done,uAt,vAt,wAt,in'.trans inp,out'.trans out,coin'.trans coin,
    fun j hj=>(keep j hj).trans (frame j (fun h=> hj (affected h))),?_⟩
  intro t ht
  exact (run_written_mono Q tape a ht).trans (by rw [run_add]; exact endCharge)

end ExactPatternStream.CounterProof
end

/- Stage.CounterAlphaFooter -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM GroupReader CounterProof

theorem alpha_footer_image (q : AlphaState) (done spare : Bool) :
    List.ofFn (counterAlphaFlags q done spare)=counterField 5 (alphaFooterDigit q done spare) := by
  cases q with
  | none => cases done <;> cases spare <;> rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> cases done <;> cases spare <;> rfl

theorem alpha_footer_fit (q : AlphaState) (done spare : Bool) :
    alphaFooterDigit q done spare < 32 := by
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have c := Bool.toNat_le (counterAlphaFlags q done spare 2)
  have d := Bool.toNat_le done
  have e := Bool.toNat_le spare
  unfold alphaFooterDigit; omega

private theorem lemma92CounterAlphaFooter_footer_hi (q : AlphaState) (done spare : Bool) :
    alphaFooterDigit q done spare/8=done.toNat+2*spare.toNat := by
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have c := Bool.toNat_le (counterAlphaFlags q done spare 2)
  unfold alphaFooterDigit; omega

theorem unpack_alpha_footer {w : ℕ} (mem : ℕ → BitVec w) (q : AlphaState) (done spare : Bool)
    (hw : 0 < w) (incoming : (mem 7).toNat=alphaFooterDigit q done spare) :
    let d:=regEval unpackAlphaOps mem
    d 47=mem 7 ∧ d 4=bitWord w (counterAlphaFlags q done spare 0) ∧
    d 5=bitWord w (counterAlphaFlags q done spare 1) := by
  let d:=regEval unpackAlphaOps mem
  have unit : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have bit (b : Bool) : (bitWord w b).toNat=b.toNat := by cases b <;> simp [bitWord,hw]
  have a := Bool.toNat_le (counterAlphaFlags q done spare 0)
  have b := Bool.toNat_le (counterAlphaFlags q done spare 1)
  have low : alphaFooterDigit q done spare%2=(counterAlphaFlags q done spare 0).toNat := by
    unfold alphaFooterDigit; omega
  have next : alphaFooterDigit q done spare/2%2=(counterAlphaFlags q done spare 1).toNat := by
    unfold alphaFooterDigit; omega
  refine ⟨show (mem 7 ||| mem 7)=mem 7 from BitVec.or_self,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    change (mem 7 &&& 1).toNat=_
    rw [BitVec.toNat_and,unit,Nat.and_one_is_mod,incoming,low,bit]
  · apply BitVec.eq_of_toNat_eq
    change ((mem 7 >>> (1:BitVec w).toNat) &&& 1).toNat=_
    rw [BitVec.toNat_and,unit,Nat.and_one_is_mod,BitVec.toNat_ushiftRight,incoming,Nat.shiftRight_eq_div_pow]
    exact next.trans (bit _).symm

theorem repack_alpha_footer {w : ℕ} (mem : ℕ → BitVec w) (q next : AlphaState) (done spare : Bool)
    (wide : 5 ≤ w) (old : (mem 47).toNat=alphaFooterDigit q done spare)
    (f0 : mem 4=bitWord w (counterAlphaFlags next done spare 0))
    (f1 : mem 5=bitWord w (counterAlphaFlags next done spare 1))
    (f2 : mem 6=bitWord w (counterAlphaFlags next done spare 2)) :
    (regEval repackAlphaOps mem 15).toNat=alphaFooterDigit next done spare := by
  let high := mem 47 >>> (((1:BitVec w)+1+1).toNat)
  let put (a b : BitVec w) := a+a+b
  change (put (put (put high (mem 6)) (mem 5)) (mem 4)).toNat=_
  have wide' : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have shift : (((1:BitVec w)+1+1).toNat)=3 := by
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
    simp only [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1 < 2^w by omega),
      Nat.mod_eq_of_lt (show 1+1+1 < 2^w by omega)]
  have up : high=BitVec.ofNat w (done.toNat+2*spare.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have b := Bool.toNat_le done
    have c := Bool.toNat_le spare
    rw [show high=(mem 47 >>> ((1:BitVec w)+1+1).toNat) from rfl,shift,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,old,show 2^3=8 from rfl,lemma92CounterAlphaFooter_footer_hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have bit (b : Bool) : bitWord w b=BitVec.ofNat w b.toNat := by cases b <;> rfl
  have eq (a b : ℕ) : put (BitVec.ofNat w a) (BitVec.ofNat w b)=BitVec.ofNat w (2*a+b) := by
    simp only [put,←BitVec.ofNat_add,two_mul]
  rw [up,f0,f1,f2,bit,bit,bit,eq,eq,eq,BitVec.toNat_ofNat]
  have arithmetic : 2*(2*(2*(done.toNat+2*spare.toNat)+(counterAlphaFlags next done spare 2).toNat)+
      (counterAlphaFlags next done spare 1).toNat)+(counterAlphaFlags next done spare 0).toNat =
      alphaFooterDigit next done spare := by unfold alphaFooterDigit; omega
  rw [arithmetic,Nat.mod_eq_of_lt ((alpha_footer_fit ..).trans_le wide')]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterAddress -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof

theorem alpha_footer_address {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 9,Q[c.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr)
    (params : PadParameters w k base off width depth c)
    (space : 5 ≤ w) (bound : off+(depth+1)*width < 2^w) :
    let d:=run Q tape c 9
    d.pc=c.pc+9 ∧ (d.mem 1).toNat=off+(depth+1)*width ∧ (d.mem 2).toNat=w ∧
    (d.mem 3).toNat=base ∧ (d.mem 4).toNat=5 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ ({1,2,3,4,8}:Finset ℕ),d.mem j=c.mem j) ∧ d.written=c.written∪{1,2,3,4,8} := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩ := reg_circuit Q tape alphaFooterAddressOps c site
  let d := run Q tape c 9
  change d.mem=regEval alphaFooterAddressOps c.mem at mem
  have ofNat {i n : ℕ} (equal : (c.mem i).toNat=n) : c.mem i=BitVec.ofNat w n := by rw [←equal]; simp
  have idx : (d.mem 1).toNat=off+(depth+1)*width := by
    rw [mem]; change ((c.mem 31+1)*c.mem 27+c.mem 30).toNat=_
    rw [ofNat params.height,ofNat params.field,ofNat params.start,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.add_comm ((depth+1)*width) off,Nat.mod_eq_of_lt bound]
  have word : (d.mem 2).toNat=w := by rw [mem]; change (c.mem 25 ||| c.mem 25).toNat=w; simpa using params.ww
  have heap : (d.mem 3).toNat=base := by rw [mem]; change (c.mem 26 ||| c.mem 26).toNat=base; simpa using params.area
  have size : (d.mem 4).toNat=5 := by
    rw [mem]; change (((1:BitVec w)+1)+(1+1)+1).toNat=5
    have big : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) space
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega)
    simp only [BitVec.toNat_add,one,Nat.mod_eq_of_lt (show 1+1 < 2^w by omega),
      Nat.mod_eq_of_lt (show 1+1+(1+1) < 2^w by omega),Nat.mod_eq_of_lt (show 1+1+(1+1)+1 < 2^w by omega)]
  dsimp only
  refine ⟨pc,idx,word,heap,size,inp,out,coin,?_,wr.trans (congrArg (c.written ∪ ·)
    (by decide : regCells alphaFooterAddressOps=({1,2,3,4,8}:Finset ℕ)))⟩
  intro j h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [show (run Q tape c 9).mem=regEval alphaFooterAddressOps c.mem from mem]
  simp [alphaFooterAddressOps,regEval,Assignment.apply,Function.update_of_ne,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterRead -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

theorem read_alpha_footer {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 30,Q[c.pc+j]?=alphaFooterReadCode[j]?)
    (params : PadParameters w k base off width depth c) (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let pos := off+(depth+1)*width
    pos < 2^w → base+pos/w+1 < 2^w →
    HeaderImage c base pos (List.ofFn (counterAlphaFlags q done spare)) →
    let d := run Q tape c 30
    d.pc=c.pc+30 ∧ d.mem 4=bitWord w (counterAlphaFlags q done spare 0) ∧
    d.mem 5=bitWord w (counterAlphaFlags q done spare 1) ∧ (d.mem 47).toNat=alphaFooterDigit q done spare ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ insert 47 (Finset.range 11), d.mem j=c.mem j) ∧
    ∀ t ≤ 30,(run Q tape c t).written ⊆ c.written∪insert 47 (Finset.range 11) := by
  intro pos cursor cap image
  let touched := insert 47 (Finset.range 11)
  let a := run Q tape c 9
  have setup (j : ℕ) (hj : j < 9) : Q[c.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [alphaFooterReadCode,List.append_assoc,List.getElem?_append_left
      (show j < (alphaFooterAddressOps.map Assignment.instr).length from hj),List.getElem?_map]
  obtain ⟨loc,offset,words,addr,field,inA,outA,coinA,memA,writesA⟩ :=
    alpha_footer_address tape c setup params wide cursor
  have middle (j : ℕ) (hj : j < 16) : Q[c.pc+9+j]?=getFieldCode[j]? := by
    rw [Nat.add_assoc,site (9+j) (by omega)]
    interval_cases j <;> rfl
  let digit := alphaFooterDigit q done spare
  have physical : HeaderImage c base pos (counterFields 5 [digit]) := by
    simpa only [counterFields,List.flatMap_cons,List.flatMap_nil,List.append_nil,alpha_footer_image] using image
  have orig := (counter_fields_image c [digit]).mp physical
  have slots : SlotsAt a.mem base pos 5 [digit] := by
    apply slots_same _ orig
    intro j _
    unfold readBit
    rw [memA]
    have lo := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  let b := run Q tape a 16
  obtain ⟨pcB,inB,outB,coinB,bits,memB,writesB⟩ := inline_packed_field_read middle tape a loc (by omega) wide
    offset words addr field (by omega) cap
  have store : (b.mem 7).toNat=digit := by
    have read := slot_read_exact [] slots (alpha_footer_fit q done spare) _ bits
    have big : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    rw [show b.mem 7=BitVec.ofNat w digit from read,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((alpha_footer_fit q done spare).trans_le big)]
  have tail (j : ℕ) (hj : j < 5) : Q[b.pc+j]?=unpackAlphaOps[j]?.map Assignment.instr := by
    rw [show b.pc=c.pc+25 from pcB,Nat.add_assoc,site (25+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcD,mem,inD,outD,coinD,wr⟩ := reg_circuit Q tape unpackAlphaOps b tail
  let d := run Q tape b 5
  change d.mem=regEval unpackAlphaOps b.mem at mem
  obtain ⟨keep,first,second⟩ := unpack_alpha_footer b.mem q done spare (by omega) store
  have total : run Q tape c 30=d := by change run Q tape c (9+(16+5))=_; rw [run_add,run_add]
  have sA : ({1,2,3,4,8}:Finset ℕ) ⊆ touched := by decide
  have sB : getFieldCells ⊆ touched := by decide
  have ba := (writesB 16 le_rfl).trans (Finset.union_subset
    (writesA.le.trans (Finset.union_subset_union_right sA)) (sB.trans Finset.subset_union_right))
  have all := wr.le.trans (Finset.union_subset ba
    ((by decide : regCells unpackAlphaOps ⊆ touched).trans Finset.subset_union_right))
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+5) pcB),mem ▸ first,mem ▸ second,mem ▸ (congrArg BitVec.toNat keep).trans store,
    inD.trans (inB.trans inA),outD.trans (outB.trans outA),coinD.trans (coinB.trans coinA),?_,?_⟩
  · intro j hj
    have ge : 11 ≤ j := Nat.le_of_not_gt (fun h=> hj (Finset.mem_insert_of_mem (Finset.mem_range.mpr h)))
    have n47 : j ≠ 47 := by intro h; subst j; exact hj (Finset.mem_insert_self ..)
    rw [mem]
    simp [unpackAlphaOps,regEval,Assignment.apply,Function.update_of_ne,n47,
      show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 8 by omega]
    exact (memB j (fun h=> hj (sB h))).trans (memA j (fun h=> hj (sA h)))
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaFooterWrite -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof

theorem alpha_reg_keep {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    {i : ℕ} (away : i ∉ regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at away
    exact (ih (a.apply mem) away.2).trans (Function.update_of_ne away.1 _ _)

theorem write_alpha_footer {Q : Program} {w k base off width depth : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (q next : AlphaState) (done spare : Bool)
    (site : ∀ j < 45,Q[c.pc+j]?=alphaFooterWriteCode[j]?)
    (params : PadParameters w k base off width depth c) (safe : 48 ≤ base) (wide : 5 ≤ w)
    (old : (c.mem 47).toNat=alphaFooterDigit q done spare)
    (f0 : c.mem 4=bitWord w (counterAlphaFlags next done spare 0))
    (f1 : c.mem 5=bitWord w (counterAlphaFlags next done spare 1))
    (f2 : c.mem 6=bitWord w (counterAlphaFlags next done spare 2)) :
    let pos := off+(depth+1)*width
    pos < 2^w → base+pos/w+1 < 2^w →
    let d := run Q tape c 45
    d.pc=c.pc+45 ∧ HeaderImage d base pos (List.ofFn (counterAlphaFlags next done spare)) ∧
    (∀ j,j < pos ∨ pos+5 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ putFieldCells base pos w,d.mem j=c.mem j) ∧
    ∀ t ≤ 45,(run Q tape c t).written ⊆ c.written∪putFieldCells base pos w := by
  intro pos cursor cap
  let a := run Q tape c 10
  have enc (j : ℕ) (hj : j < 10) : Q[c.pc+j]?=repackAlphaOps[j]?.map Assignment.instr := by
    rw [site j (by omega)]
    simp only [alphaFooterWriteCode,List.append_assoc,List.getElem?_append_left
      (show j < (repackAlphaOps.map Assignment.instr).length from hj),List.getElem?_map]
  obtain ⟨pcA,mem,inp,out,coin,writes⟩ := reg_circuit Q tape repackAlphaOps c enc
  change a.mem=regEval repackAlphaOps c.mem at mem
  have pack : (a.mem 15).toNat=alphaFooterDigit next done spare := by rw [mem]; exact repack_alpha_footer c.mem q next done spare wide old f0 f1 f2
  have keepA (j : ℕ) (lo : 16 ≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply alpha_reg_keep
    exact fun h=>(Nat.not_lt_of_ge lo) (Finset.mem_range.mp ((by decide : regCells repackAlphaOps ⊆ Finset.range 16) h))
  have atA (j : ℕ) (lo : 16 ≤ j) : (a.mem j).toNat=(c.mem j).toNat := congrArg BitVec.toNat (keepA j lo)
  have parm : PadParameters w k base off width depth a :=
    ⟨(atA 30 (by decide)).trans params.start,(atA 31 (by decide)).trans params.height,
     (atA 23 (by decide)).trans params.radix,(atA 25 (by decide)).trans params.ww,
     (atA 26 (by decide)).trans params.area,(atA 27 (by decide)).trans params.field,
     (atA 28 (by decide)).trans params.precision⟩
  have addr (j : ℕ) (hj : j < 9) : Q[a.pc+j]?=alphaFooterAddressOps[j]?.map Assignment.instr := by
    rw [show a.pc=c.pc+10 from pcA,Nat.add_assoc,site (10+j) (by omega)]
    interval_cases j <;> rfl
  obtain ⟨pcB,index,word,area,field,inB,outB,coinB,memB,wrB⟩ :=
    alpha_footer_address tape a addr parm wide cursor
  let b := run Q tape a 9
  have pcB' : b.pc=c.pc+19 := pcB.trans (congrArg (·+9) pcA)
  have tail (j : ℕ) (hj : j < 26) : Q[c.pc+19+j]?=putFieldCode[j]? := by
    rw [Nat.add_assoc,site (19+j) (by omega),alphaFooterWriteCode,List.getElem?_append_right
      (show (repackAlphaOps.map Assignment.instr ++ alphaFooterAddressOps.map Assignment.instr).length ≤ 19+j from Nat.le_add_right 19 j)]
    simp only [show (repackAlphaOps.map Assignment.instr ++ alphaFooterAddressOps.map Assignment.instr).length=19 from rfl,Nat.add_sub_cancel_left]
  obtain ⟨stop,inD,outD,coinD,bits,keepD,used⟩ := inline_packed_field_store tail tape b pcB' (by omega) wide
    index word area field (by omega) cap
  let d := run Q tape b 26
  have val15 : (b.mem 15).toNat=alphaFooterDigit next done spare :=
    (congrArg BitVec.toNat (memB 15 (by decide))).trans pack
  have low (j : ℕ) (lo : 16 ≤ j) : b.mem j=c.mem j := by
    apply (memB j ?_).trans (keepA j lo)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have heap (j : ℕ) : readBit b.mem base j=readBit c.mem base j := by
    unfold readBit; rw [low _ ((by omega : 16 ≤ base).trans (Nat.le_add_right base (j/w)))]
  have total : run Q tape c 45=d := by change run Q tape c (10+(9+26))=_; rw [run_add,run_add]
  have sA : regCells repackAlphaOps ⊆ putFieldCells base pos w :=
    (by decide : regCells repackAlphaOps ⊆ Finset.range 16).trans Finset.subset_union_left
  have sB : ({1,2,3,4,8}:Finset ℕ) ⊆ putFieldCells base pos w :=
    (by decide : ({1,2,3,4,8}:Finset ℕ) ⊆ Finset.range 16).trans Finset.subset_union_left
  have wr := wrB.le.trans (Finset.union_subset (writes.le.trans (Finset.union_subset_union_right sA))
    (sB.trans Finset.subset_union_right))
  have all := (used 26 le_rfl).trans (Finset.union_subset wr Finset.subset_union_right)
  dsimp only
  rw [total]
  refine ⟨stop,?_,?_,inD.trans (inB.trans inp),outD.trans (outB.trans out),coinD.trans (coinB.trans coin),?_,?_⟩
  · rw [alpha_footer_image]
    intro j hj
    have inside : j < 5 := by simpa only [counterField,List.length_ofFn] using hj
    rw [bits,if_pos (by omega),Nat.add_sub_cancel_left]
    change (b.mem 15).toNat.testBit j=_
    simp only [val15,counterField,List.getElem?_ofFn,dif_pos inside,Option.getD_some]
  · intro j outside
    rw [bits,if_neg (by omega)]; exact heap j
  · intro j away
    have lo : 16 ≤ j := Nat.le_of_not_gt (fun h=> away (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
    exact (keepD j away).trans (low j lo)
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaRecordUpdate -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader PackedRAM CounterProof HashProof SoundProof

private theorem lemma92CounterAlphaRecordUpdate_alpha_phase {Q : Program} {entry : ℕ} (pre block post : Program)
    (site : ∀ j < (pre++block++post).length,Q[entry+j]?=(pre++block++post)[j]?) :
    ∀ j < block.length,Q[entry+pre.length+j]?=block[j]? := by
  intro j hj
  rw [Nat.add_assoc,site _ (by simp only [List.length_append]; omega),inline_append pre block post j hj]

theorem alpha_record_update {Q : Program} {w k base off width depth σ m i : ℕ}
    (tape : ℕ → BitVec w) (c : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 111,Q[c.pc+j]?=alphaRecordCode[j]?) (params : PadParameters w k base off width depth c)
    (safe : 48 ≤ base) (wide : 5 ≤ w) (xGood : Coded σ m i x) (uGood : Coded σ m i u)
    (vGood : Coded σ m i v) (fit : levelBits σ m i ≤ w)
    (arriving : c.mem 37=packedLabelWord w σ m i x) (first : c.mem 44=packedLabelWord w σ m i u)
    (second : c.mem 45=packedLabelWord w σ m i v) (level : (c.mem 40).toNat=i)
    (size : (c.mem 39).toNat=σ) (len : (c.mem 46).toNat=levelBits σ m i) :
    let pos := off+(depth+1)*width
    let next := alphaRead i u v q x
    pos < 2^w → base+pos/w+1 < 2^w → HeaderImage c base pos (List.ofFn (counterAlphaFlags q done spare)) →
    let d := run Q tape c 111
    d.pc=c.pc+111 ∧ d.mem 44=bitWord w (counterAlphaFlags next done spare 2) ∧
    HeaderImage d base pos (List.ofFn (counterAlphaFlags next done spare)) ∧
    (∀ j,j < pos ∨ pos+5 ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j ∉ insert 44 (insert 47 (putFieldCells base pos w)),d.mem j=c.mem j) ∧
    ∀ t ≤ 111,(run Q tape c t).written ⊆ c.written∪insert 44 (insert 47 (putFieldCells base pos w)) := by
  intro pos next cursor cap image
  let read := alphaFooterReadCode
  let pm := packedAlphaInputOps.map Assignment.instr
  let cm := counterAlphaOps.map Assignment.instr
  let ship : Program := [.bor 44 6 6]
  let store := alphaFooterWriteCode
  have rl : read.length=30 := rfl
  have pl : pm.length=25 := rfl
  have layout : alphaRecordCode=read++pm++cm++ship++store := by simp [alphaRecordCode,read,pm,cm,ship,store,List.map_append,List.append_assoc]
  have slice (pre block post : Program) (eqn : pre++block++post=alphaRecordCode) :=
    lemma92CounterAlphaRecordUpdate_alpha_phase (Q:=Q) (entry:=c.pc) pre block post (fun j hj=> by rw [eqn] at hj ⊢; exact site j hj)
  have rs := slice [] read (pm++cm++ship++store) (by simpa [List.append_assoc] using layout.symm)
  have ps := slice read pm (cm++ship++store) (by simpa [List.append_assoc] using layout.symm)
  have cs := slice (read++pm) cm (ship++store) (by simpa [List.append_assoc] using layout.symm)
  have sh := slice (read++pm++cm) ship store (by exact layout.symm)
  have ws := slice (read++pm++cm++ship) store [] (by simpa using layout.symm)
  let a := run Q tape c 30
  obtain ⟨pcA,start,good,old,inA,outA,coinA,frameA,writeA⟩ :=
    read_alpha_footer tape c q done spare rs params safe wide cursor cap image
  have outsideA (j : ℕ) (h : j ∉ insert 47 (Finset.range 11)) : a.mem j=c.mem j := frameA j h
  have prep : ∀ j < packedAlphaInputOps.length,Q[a.pc+j]?=packedAlphaInputOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show a.pc=c.pc+30 from pcA]
    simpa only [rl,pm,List.getElem?_map] using ps j (show j < pm.length by simpa [pm] using hj)
  have steps : ∀ j < 10,Q[a.pc+packedAlphaInputOps.length+j]?=counterAlphaOps[j]?.map Assignment.instr := by
    intro j hj
    rw [show a.pc=c.pc+30 from pcA]
    rw [show packedAlphaInputOps.length=25 from rfl]
    simpa only [List.length_append,rl,pl,cm,List.getElem?_map] using cs j (show j < cm.length from hj)
  let ops := packedAlphaInputOps++counterAlphaOps
  let b := run Q tape a 35
  obtain ⟨pcB,inB,outB,coinB,f0,f1,f2,wrB⟩ := packed_alpha_transition tape a x u v q done spare prep steps
    xGood uGood vGood fit ((outsideA 37 (by decide)).trans arriving)
    ((outsideA 44 (by decide)).trans first) ((outsideA 45 (by decide)).trans second)
    ((congrArg BitVec.toNat (outsideA 40 (by decide))).trans level)
    ((congrArg BitVec.toNat (outsideA 39 (by decide))).trans size)
    ((congrArg BitVec.toNat (outsideA 46 (by decide))).trans len) start good
  have both := slice read (ops.map Assignment.instr) (ship++store) (by simp [ops,alphaRecordCode,read,ship,store,List.append_assoc])
  have installed (j : ℕ) (hj : j < ops.length) : Q[a.pc+j]?=ops[j]?.map Assignment.instr := by
    rw [show a.pc=c.pc+30 from pcA]
    simpa only [rl,List.getElem?_map] using both j (by simpa only [List.length_map] using hj)
  have mem := (reg_circuit Q tape ops a installed).2.1
  change b.mem=regEval ops a.mem at mem
  have after (j : ℕ) (ge : 11 ≤ j) : b.mem j=a.mem j := by
    rw [mem]
    apply alpha_reg_keep
    exact fun h=>(Nat.not_lt_of_ge ge) (Finset.mem_range.mp ((by decide : regCells ops ⊆ Finset.range 11) h))
  have restore (j : ℕ) (ge : 11 ≤ j) (away : j ∉ insert 47 (Finset.range 11)) : b.mem j=c.mem j :=
    (after j ge).trans (outsideA j away)
  have r (j : ℕ) (ge : 11 ≤ j) (away : j ∉ insert 47 (Finset.range 11)) : (b.mem j).toNat=(c.mem j).toNat :=
    congrArg BitVec.toNat (restore j ge away)
  have parm : PadParameters w k base off width depth b :=
    ⟨(r 30 (by decide) (by decide)).trans params.start,(r 31 (by decide) (by decide)).trans params.height,
    (r 23 (by decide) (by decide)).trans params.radix,(r 25 (by decide) (by decide)).trans params.ww,
    (r 26 (by decide) (by decide)).trans params.area,(r 27 (by decide) (by decide)).trans params.field,
    (r 28 (by decide) (by decide)).trans params.precision⟩
  have loc : b.pc=c.pc+65 := pcB.trans (congrArg (·+35) pcA)
  let e := b.assign 44 (b.mem 6)
  have copy : step Q tape b=e := by
    have inst : Q[c.pc+65]?=some (.bor 44 6 6) := sh 0 (by decide)
    rw [step,loc,inst]
    simp [e]
  have pcE : e.pc=c.pc+66 := by change b.pc+1=_; rw [loc]
  have sameE (j : ℕ) (hj : j ≠ 44) : e.mem j=b.mem j := Function.update_of_ne hj _ _
  have nE (j : ℕ) (hj : j ≠ 44) : (e.mem j).toNat=(b.mem j).toNat := congrArg BitVec.toNat (sameE j hj)
  have parmE : PadParameters w k base off width depth e :=
    ⟨(nE 30 (by decide)).trans parm.start,(nE 31 (by decide)).trans parm.height,
     (nE 23 (by decide)).trans parm.radix,(nE 25 (by decide)).trans parm.ww,
     (nE 26 (by decide)).trans parm.area,(nE 27 (by decide)).trans parm.field,
     (nE 28 (by decide)).trans parm.precision⟩
  have placed (j : ℕ) (hj : j < 45) : Q[e.pc+j]?=alphaFooterWriteCode[j]? := by rw [pcE]; exact ws j hj
  obtain ⟨pcD,flags,exterior,inD,outD,coinD,frameD,wrD⟩ := write_alpha_footer tape e q next done spare
    placed parmE safe wide ((nE 47 (by decide)).trans ((congrArg BitVec.toNat (after 47 (by decide))).trans old))
    ((sameE 4 (by decide)).trans f0) ((sameE 5 (by decide)).trans f1) ((sameE 6 (by decide)).trans f2) cursor cap
  let touched := insert 44 (insert 47 (putFieldCells base pos w))
  have fieldIn : putFieldCells base pos w ⊆ touched := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have low : Finset.range 11 ⊆ putFieldCells base pos w :=
    (Finset.range_mono (by decide : 11 ≤ 16)).trans Finset.subset_union_left
  have incl : insert 47 (Finset.range 11) ⊆ touched := (Finset.insert_subset_insert _ low).trans (Finset.subset_insert ..)
  have wa := (writeA 30 le_rfl).trans (Finset.union_subset_union_right incl)
  have wb := (wrB 35 le_rfl).trans (Finset.union_subset wa (low.trans (fieldIn.trans Finset.subset_union_right)))
  have we : e.written ⊆ c.written∪touched := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),wb⟩
  have all := (wrD 45 le_rfl).trans (Finset.union_subset we (fieldIn.trans Finset.subset_union_right))
  have total : run Q tape c 111=run Q tape e 45 := by
    change run Q tape c (30+(35+(45+1)))=_
    rw [run_add,run_add,run_succ_first,show step Q tape (run Q tape a 35)=e from copy]
  have away : 44 ∉ putFieldCells base pos w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have address := safe.trans (Nat.le_add_right base (pos/w))
    omega
  have e44 : e.mem 44=b.mem 6 := by simp [e,Config.assign]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+45) pcE),(frameD 44 away).trans (e44.trans f2),flags,?_,inD.trans (inB.trans inA),outD.trans (outB.trans outA),
    coinD.trans (coinB.trans coinA),?_,?_⟩
  · intro j hj
    apply (exterior j hj).trans
    unfold readBit
    have ge := safe.trans (Nat.le_add_right base (j/w))
    rw [sameE _ (by omega),restore _ (by omega) (by simp only [Finset.mem_insert,Finset.mem_range,not_or]; omega)]
  · intro j hj
    have ne : j ∉ insert 47 (Finset.range 11) := fun h=> hj (incl h)
    have ge : 11 ≤ j := Nat.le_of_not_gt (fun h=> ne (Finset.mem_insert_of_mem (Finset.mem_range.mpr h)))
    have n44 : j ≠ 44 := by intro eqn; subst j; exact hj (Finset.mem_insert_self ..)
    exact (frameD j (fun h=> hj (fieldIn h))).trans ((sameE j n44).trans (restore j ge ne))
  · intro t ht
    exact (run_written_mono Q tape c ht).trans (by rw [total]; exact all)

end ExactPatternStream.MachineProof
end

/- Stage.CounterAlphaPayload -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

theorem update_alpha_payload {Q : Program} {w σ m n i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 153,Q[a.pc+j]?=alphaPayloadCode[j]?)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let k := kCnt σ m
    let h := countHashBits σ m i count
    let bits := levelBits σ m i
    let width := slotBits k n
    let depth := Nat.clog 2 (count+2)
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r t : Fin (count+2)) (slots : List ℕ),
      slots.length=depth+1 →
      let recordHead := counterRecordPrefix h bits count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
      let bank := start+recordHead.length
      let foot := bank+(depth+1)*width
      let head := recordHead++counterFields width slots
      let next := alphaRead i u v q x
      PadParameters w k base bank width depth a →
      bits ≤ w → foot < 2^w → base+foot/w+1 < 2^w →
      HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w depth → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
      a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
      a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
      let d := run Q tape a 153
      d.pc=a.pc+153 ∧ d.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
      HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
      (∀ j,j < foot ∨ foot+5 ≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ (d.mem 46).toNat=bits ∧
      (∀ j ∉ putFieldCells base foot w∪({44,45,46,47}:Finset ℕ),d.mem j=a.mem j) ∧
      ∀ s ≤ 153,(run Q tape a s).written ⊆ a.written∪(putFieldCells base foot w∪{44,45,46,47}) := by
  intro k h bits width depth first second seed hash tr r t slots sz recordHead bank foot head next
    params bitFit cursor cap image ptr word heap atDepth scale root labelWidth arriving alphabet level
  let b := run Q tape a 42
  have firstCode (j : ℕ) (hj : j < 42) : Q[a.pc+j]?=trainedRecordCode[j]? := by
    rw [site j (by omega),alphaPayloadCode,List.getElem?_append_left (show j < trainedRecordCode.length from hj)]
  have secondCode (j : ℕ) (hj : j < 111) : Q[a.pc+42+j]?=alphaRecordCode[j]? := by
    rw [Nat.add_assoc,site (42+j) (by omega),alphaPayloadCode,List.getElem?_append_right
      (show trainedRecordCode.length ≤ 42+j from Nat.le_add_right 42 j)]
    simp only [show trainedRecordCode.length=42 from rfl,Nat.add_sub_cancel_left]
  have prefixSize := counter_record_prefix_length h bits count seed hash
    (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
  change recordHead.length=_ at prefixSize
  have less : start+2*h+bits ≤ foot := by
    have low : 2*h+bits ≤ recordHead.length := by omega
    exact (show start+2*h+bits ≤ bank by dsimp only [bank]; omega).trans (Nat.le_add_right bank _)
  have endCap := (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right less) base) 1).trans_lt cap
  obtain ⟨pcB,uAt,vAt,wAt,inB,outB,coinB,keepB,wrB⟩ := read_trained_record (base:=base) (start:=start)
    tape a u v firstCode uGood vGood (by omega) (by omega) seed hash tr r t
    (counterFields width slots++List.ofFn (counterAlphaFlags q done spare))
    (by simpa only [head,List.append_assoc] using image) bitFit (less.trans_lt cursor) endCap
    ptr word heap atDepth scale root labelWidth
  have atB (j : ℕ) (h : j ∉ (Finset.range 11∪{44,45,46}:Finset ℕ)) :
      (b.mem j).toNat=(a.mem j).toNat := congrArg BitVec.toNat (keepB j h)
  have pb : PadParameters w k base bank width depth b :=
    ⟨(atB 30 (by decide)).trans params.start,(atB 31 (by decide)).trans params.height,
    (atB 23 (by decide)).trans params.radix,(atB 25 (by decide)).trans params.ww,
    (atB 26 (by decide)).trans params.area,(atB 27 (by decide)).trans params.field,
    (atB 28 (by decide)).trans params.precision⟩
  have untouched (j : ℕ) : readBit b.mem base j=readBit a.mem base j := by
    unfold readBit
    rw [keepB]
    have ge := safe.trans (Nat.le_add_right base (j/w))
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have endHead : start+head.length=foot := by
    simp only [head,bank,foot,List.length_append,counter_fields_length,sz,Nat.add_assoc]
  obtain ⟨oldHead,oldFlags⟩ := (header_image_append_iff a head _).mp image
  rw [endHead] at oldFlags
  have flagsAt : HeaderImage b base foot (List.ofFn (counterAlphaFlags q done spare)) :=
    fun j hi => (untouched _).trans (oldFlags j hi)
  obtain ⟨pcD,flag,flags,ext,inD,outD,coinD,keepD,wrD⟩ := alpha_record_update tape b x u v q done spare
    (by rw [show b.pc=a.pc+42 from pcB]; exact secondCode) pb safe wide xGood uGood vGood bitFit
    ((keepB 37 (by decide)).trans arriving) uAt vAt ((atB 40 (by decide)).trans level)
    ((atB 39 (by decide)).trans alphabet) wAt cursor cap flagsAt
  let d := run Q tape b 111
  have outer (j : ℕ) (away : j < foot ∨ foot+5 ≤ j) : readBit d.mem base j=readBit a.mem base j :=
    (ext j away).trans (untouched j)
  have newImage : HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) := by
    apply (header_image_append_iff d head _).mpr
    constructor
    · intro j hj
      exact (outer _ (.inl (endHead ▸ Nat.add_lt_add_left hj start))).trans (oldHead j hj)
    · rw [endHead]; exact flags
  let arena := putFieldCells base foot w∪({44,45,46,47}:Finset ℕ)
  have lo : Finset.range 11 ⊆ putFieldCells base foot w :=
    (Finset.range_mono (by decide : 11 ≤ 16)).trans Finset.subset_union_left
  have bCells : (Finset.range 11∪{44,45,46}:Finset ℕ) ⊆ arena :=
    Finset.union_subset (lo.trans Finset.subset_union_left)
      ((by decide : ({44,45,46}:Finset ℕ) ⊆ {44,45,46,47}).trans Finset.subset_union_right)
  have dCells : insert 44 (insert 47 (putFieldCells base foot w)) ⊆ arena :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by decide),Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩⟩
  have bCharge := (wrB 42 le_rfl).trans (Finset.union_subset_union_right bCells)
  have dCharge := (wrD 111 le_rfl).trans (Finset.union_subset bCharge (dCells.trans Finset.subset_union_right))
  have widthKept : (d.mem 46).toNat=bits := by
    apply (congrArg BitVec.toNat (keepD 46 ?_)).trans wAt
    change 46 ∉ insert 44 (insert 47 (putFieldCells base foot w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    have high := safe.trans (Nat.le_add_right base (foot/w))
    omega
  dsimp only
  rw [show 153=42+111 by rfl,run_add]
  refine ⟨pcD.trans (congrArg (·+111) pcB),flag,newImage,outer,inD.trans inB,outD.trans outB,coinD.trans coinB,widthKept,
    fun j hj=>(keepD j (fun h=> hj (dCells h))).trans (keepB j (fun h=> hj (bCells h))),?_⟩
  intro s hs
  exact (run_written_mono Q tape a hs).trans (by rw [run_add]; exact dCharge)

end ExactPatternStream.CounterProof
end

/- Stage.AlphaHashGuard -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader ImplementationProof SoundProof

private theorem lemma92AlphaHashGuard_copy_hash_pair {Q : Program} {w : ℕ} (tape : ℕ→BitVec w) (c : Config w)
    (d e x y : ℕ) (separate : e≠d) (readable : y≠d)
    (code : ∀ j<2,Q[c.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy d e x y)[j]?.map Assignment.instr) :
    let a := run Q tape c 2
    a.pc=c.pc+2 ∧ a.mem d=c.mem x ∧ a.mem e=c.mem y ∧ a.input=c.input ∧ a.output=c.output ∧
      a.coinPos=c.coinPos ∧ (∀ r∉({d,e}:Finset ℕ),a.mem r=c.mem r) ∧ a.written=c.written∪{d,e} := by
  obtain ⟨pc,mem,inp,out,coin,charge⟩ := reg_circuit Q tape (lemma92AlphaHashGuard_hashPairCopy d e x y) c code
  let a := run Q tape c 2
  change a.mem=regEval (lemma92AlphaHashGuard_hashPairCopy d e x y) c.mem at mem
  refine ⟨pc,?_,?_,inp,out,coin,?_,?_⟩
  · change a.mem d=_
    rw [mem]
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne,separate.symm]
  · change a.mem e=_
    rw [mem]
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,RegOp.eval,Function.update_of_ne,readable]
  · intro r hr
    change a.mem r=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
    simp [lemma92AlphaHashGuard_hashPairCopy,regEval,Assignment.apply,Function.update_of_ne,hr]
  · simpa [lemma92AlphaHashGuard_hashPairCopy,regCells] using charge

theorem hash_guarded_alpha {Q : Program} {w σ m n i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (site : ∀ j < 157,Q[a.pc+j]?=hashGuardedAlphaCode[j]?)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let k := kCnt σ m
    let h := countHashBits σ m i count
    let bits := levelBits σ m i
    let width := slotBits k n
    let depth := Nat.clog 2 (count+2)
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r t : Fin (count+2)) (slots : List ℕ),
      slots.length=depth+1 →
      let recordHead := counterRecordPrefix h bits count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
      let bank := start+recordHead.length
      let foot := bank+(depth+1)*width
      let head := recordHead++counterFields width slots
      let next := alphaRead i u v q x
      PadParameters w k base bank width depth a →
      bits ≤ w → foot < 2^w → base+foot/w+1 < 2^w →
      HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
      a.mem 1=BitVec.ofNat w start → (a.mem 2).toNat=w → (a.mem 3).toNat=base →
      a.mem 10=BitVec.ofNat w depth → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
      a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
      a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
      let d := run Q tape a 157
      d.pc=a.pc+157 ∧ d.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
      HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
      (∀ j,j < foot ∨ foot+5 ≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ (d.mem 46).toNat=bits ∧
      d.mem 7=a.mem 7 ∧ d.mem 8=a.mem 8 ∧ d.mem 41=a.mem 41 ∧
      (∀ j ∉ putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ),d.mem j=a.mem j) ∧
      ∀ s ≤ 157,(run Q tape a s).written ⊆ a.written∪(putFieldCells base foot w∪{17,18,44,45,46,47}) := by
  intro k h bits width depth first second seed hash tr r t slots sz recordHead bank foot head next
    params bitFit cursor cap image ptr word heap atDepth scale root labelWidth arriving alphabet level
  let save := (lemma92AlphaHashGuard_hashPairCopy 17 18 7 8).map Assignment.instr
  let restore := (lemma92AlphaHashGuard_hashPairCopy 7 8 17 18).map Assignment.instr
  let steps := alphaPayloadCode
  let b := run Q tape a 2
  let c := run Q tape b 153
  have sl : save.length=2 := rfl
  have pl : steps.length=153 := rfl
  have codeForm : hashGuardedAlphaCode=save++steps++restore := rfl
  have entry (j : ℕ) (hj : j<2) : Q[a.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy 17 18 7 8)[j]?.map Assignment.instr := by
    rw [site j (by omega),codeForm,List.append_assoc,List.getElem?_append_left (sl ▸ hj),List.getElem?_map]
  obtain ⟨locB,left,right,inB,outB,hB,keepB,wrB⟩ :=
    lemma92AlphaHashGuard_copy_hash_pair tape a 17 18 7 8 (by decide) (by decide) entry
  have mid (j : ℕ) (hj : j<153) : Q[b.pc+j]?=alphaPayloadCode[j]? := by
    rw [show b.pc=a.pc+2 from locB,Nat.add_assoc,site (2+j) (by omega),codeForm,List.append_assoc,
      List.getElem?_append_right (show save.length≤2+j by omega),sl,Nat.add_sub_cancel_left,
      List.getElem?_append_left (pl ▸ hj)]
  have sameB (j : ℕ) (hj : j∉({17,18}:Finset ℕ)) : (b.mem j).toNat=(a.mem j).toNat :=
    congrArg BitVec.toNat (keepB j hj)
  have pB : PadParameters w k base bank width depth b :=
    ⟨(sameB 30 (by decide)).trans params.start,(sameB 31 (by decide)).trans params.height,
     (sameB 23 (by decide)).trans params.radix,(sameB 25 (by decide)).trans params.ww,
     (sameB 26 (by decide)).trans params.area,(sameB 27 (by decide)).trans params.field,
     (sameB 28 (by decide)).trans params.precision⟩
  have readB (l : ℕ) : readBit b.mem base l=readBit a.mem base l := by
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD (l%w))
    apply keepB
    have ge := safe.trans (Nat.le_add_right base (l/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  obtain ⟨locC,flag,img,far,inC,outC,hC,bitsC,keepC,wrC⟩ := update_alpha_payload
    (n:=n) tape b x u v q done spare mid xGood uGood vGood safe wide seed hash tr r t slots sz pB bitFit cursor cap
    (fun j hj=>(readB _).trans (image j hj)) ((keepB 1 (by decide)).trans ptr) ((sameB 2 (by decide)).trans word)
    ((sameB 3 (by decide)).trans heap) ((keepB 10 (by decide)).trans atDepth) ((keepB 34 (by decide)).trans scale)
    ((keepB 35 (by decide)).trans root) ((sameB 36 (by decide)).trans labelWidth)
    ((keepB 37 (by decide)).trans arriving) ((sameB 39 (by decide)).trans alphabet) ((sameB 40 (by decide)).trans level)
  have pcC : c.pc=a.pc+155 := (show c.pc=b.pc+153 from locC).trans (congrArg (·+153) locB)
  have last (j : ℕ) (hj : j<2) : Q[c.pc+j]?=(lemma92AlphaHashGuard_hashPairCopy 7 8 17 18)[j]?.map Assignment.instr := by
    rw [pcC,Nat.add_assoc,site (155+j) (by omega),codeForm,
      List.getElem?_append_right (show (save++steps).length≤155+j by simp only [List.length_append,sl,pl]; omega),
      List.length_append,sl,pl,show 2+153=155 by rfl,Nat.add_sub_cancel_left,List.getElem?_map]
  obtain ⟨locD,firstD,secondD,inD,outD,hD,keepD,wrD⟩ :=
    lemma92AlphaHashGuard_copy_hash_pair tape c 7 8 17 18 (by decide) (by decide) last
  let d := run Q tape c 2
  have readD (l : ℕ) : readBit d.mem base l=readBit c.mem base l := by
    unfold readBit
    apply congrArg (fun z : BitVec w=> z.getLsbD (l%w))
    apply keepD
    have ge := safe.trans (Nat.le_add_right base (l/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  let midCells := putFieldCells base foot w∪({44,45,46,47}:Finset ℕ)
  let cells := putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ)
  have free (idx : ℕ) (lo : 16 ≤ idx) (hi : idx<44) : idx∉midCells := by
    have ge := safe.trans (Nat.le_add_right base (foot/w))
    simp only [midCells,putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have saveInside : ({17,18}:Finset ℕ)⊆cells :=
    (by decide : ({17,18}:Finset ℕ)⊆{17,18,44,45,46,47}).trans Finset.subset_union_right
  have midInside : midCells⊆cells := Finset.union_subset_union_right (by decide)
  have lastInside : ({7,8}:Finset ℕ)⊆cells := (by decide : ({7,8}:Finset ℕ)⊆Finset.range 16).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  dsimp only
  rw [show 157=2+(153+2) by decide,run_add,run_add]
  refine ⟨locD.trans (congrArg (·+2) pcC),(keepD 44 (by decide)).trans flag,
    fun j hj=>(readD _).trans (img j hj),fun j away=>(readD _).trans ((far _ away).trans (readB _)),
    inD.trans (inC.trans inB),outD.trans (outC.trans outB),hD.trans (hC.trans hB),
    (congrArg BitVec.toNat (keepD 46 (by decide))).trans bitsC,
    firstD.trans ((keepC 17 (free 17 (by decide) (by decide))).trans left),
    secondD.trans ((keepC 18 (free 18 (by decide) (by decide))).trans right),
    (keepD 41 (by decide)).trans ((keepC 41 (free 41 (by decide) (by decide))).trans (keepB 41 (by decide))),
    fun j hj=>(keepD j (fun h=> hj (lastInside h))).trans ((keepC j (fun h=> hj (midInside h))).trans
      (keepB j (fun h=> hj (saveInside h)))),?_⟩
  intro s hs
  apply (run_written_mono Q tape a hs).trans
  rw [run_add,run_add]
  have bCharge := wrB.le.trans (Finset.union_subset_union_right saveInside)
  have cCharge := (wrC 153 le_rfl).trans (Finset.union_subset bCharge (midInside.trans Finset.subset_union_right))
  exact wrD.le.trans (Finset.union_subset cCharge (lastInside.trans Finset.subset_union_right))

end ExactPatternStream.CounterProof
end

/- Stage.CounterRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem folded_slots_length (k N depth : ℕ) (xs : List (ℕ×ℕ)) :
    let q := xs.foldl (slotsRead k N) (emptySlotStack k N depth)
    (q.1++[q.2]).length=depth+1 := by
  intro q
  have eqn := slots_fold k N depth xs (pipeInit (pack k N (0,0)) depth)
  rw [slots_init] at eqn
  change q=_ at eqn
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [eqn,(slots_layout _ _).1]

end ExactPatternStream.CounterProof
end

/- Stage.ShortRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

theorem record_move {w : ℕ} {Q : Program} (tape : ℕ→BitVec w) (c : Config w) (dst src : ℕ)
    (site : Q[c.pc]?=some (.bor dst src src)) :
    let d := run Q tape c 1
    d.pc=c.pc+1 ∧ d.mem dst=c.mem src ∧ (∀ x,x≠dst→d.mem x=c.mem x) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=insert dst c.written := by
  dsimp only
  rw [run_succ,run_zero,step,site]
  simp [Config.assign]
  exact fun x hx=> Function.update_of_ne hx _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.AlphaRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof

theorem navigate_alpha {w : ℕ} {Q : Program} (tape : ℕ→BitVec w) (a : Config w)
    (code : ∀ j<4,Q[a.pc+j]?=alphaRecordNavOps[j]?.map Assignment.instr) :
    let b := run Q tape a 4
    b.pc=a.pc+4 ∧ b.mem 43=a.mem 1 ∧ b.mem 2=a.mem 25 ∧ b.mem 3=a.mem 26 ∧ b.mem 10=a.mem 31 ∧
    b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (∀ x∉({2,3,10,43}:Finset ℕ),b.mem x=a.mem x) ∧ b.written=a.written∪{2,3,10,43} := by
  obtain ⟨pc,mem,inp,out,coin,used⟩ := reg_circuit Q tape alphaRecordNavOps a code
  let b := run Q tape a 4
  change b.mem=regEval alphaRecordNavOps a.mem at mem
  refine ⟨pc,?_,?_,?_,?_,inp,out,coin,?_,?_⟩
  all_goals first | (change b.mem _=_; rw [mem]; simp [alphaRecordNavOps,regEval,Assignment.apply,RegOp.eval]; done) | skip
  · intro j hj
    change b.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [alphaRecordNavOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · exact used.trans (congrArg (a.written∪·) (by decide))

theorem alpha_record_call_append (pre post : Program) : AlphaRecordCallAt (pre++alphaRecordCallCode++post) pre.length := by
  let a := alphaRecordNavOps.map Assignment.instr
  let b := hashGuardedAlphaCode
  let c : Program := [.bor 1 43 43]
  have al : a.length=4 := rfl
  have bl : b.length=157 := rfl
  constructor
  · intro j hj
    have h := inline_append pre a (b++c++post) j (al ▸ hj)
    simpa only [a,b,c,alphaRecordCallCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++a) b (c++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [a,b,c,alphaRecordCallCode,List.append_assoc] using h
  · have h := inline_append (pre++a++b) c post 0 (by decide)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [a,b,c,alphaRecordCallCode,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.AlphaRecordCall -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof PackedRAM HashProof GroupReader SoundProof

theorem alpha_record_call {Q : Program} {w σ m n i count base start : ℕ}
    (tape : ℕ → BitVec w) (a : Config w) (x u v : Label) (q : AlphaState) (done spare : Bool)
    (code : AlphaRecordCallAt Q a.pc)
    (xGood : Coded σ m i x) (uGood : Coded σ m i u) (vGood : Coded σ m i v)
    (safe : 48 ≤ base) (wide : 5 ≤ w) :
    let k := kCnt σ m
    let h := countHashBits σ m i count
    let bits := levelBits σ m i
    let width := slotBits k n
    let depth := Nat.clog 2 (count+2)
    let first := packedLabelWord w σ m i u
    let second := packedLabelWord w σ m i v
    ∀ (seed hash : Fin h → Bool) (tr : Fin (count+2) × Bool) (r t : Fin (count+2)) (slots : List ℕ),
      slots.length=depth+1 →
      let recordHead := counterRecordPrefix h bits count seed hash
        (fun j=> first.toNat.testBit j.val) (fun j=> second.toNat.testBit j.val) tr r t
      let bank := start+recordHead.length
      let foot := bank+(depth+1)*width
      let head := recordHead++counterFields width slots
      let next := alphaRead i u v q x
      PadParameters w k base bank width depth a →
      bits ≤ w → foot < 2^w → base+foot/w+1 < 2^w →
      HeaderImage a base start (head++List.ofFn (counterAlphaFlags q done spare)) →
      a.mem 1=BitVec.ofNat w start → a.mem 34=BitVec.ofNat w (340*hashB σ m) →
      a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) → (a.mem 36).toNat=bits →
      a.mem 37=packedLabelWord w σ m i x → (a.mem 39).toNat=σ → (a.mem 40).toNat=i →
      let d := run Q tape a 162
      d.pc=a.pc+162 ∧ d.mem 44=MachineProof.bitWord w (counterAlphaFlags next done spare 2) ∧
      HeaderImage d base start (head++List.ofFn (counterAlphaFlags next done spare)) ∧
      (∀ j,j < foot ∨ foot+5 ≤ j → readBit d.mem base j=readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧ (d.mem 46).toNat=bits ∧
      d.mem 1=a.mem 1 ∧ PadParameters w k base bank width depth d ∧
      d.mem 7=a.mem 7 ∧ d.mem 8=a.mem 8 ∧ d.mem 41=a.mem 41 ∧
      (∀ j ∉ putFieldCells base foot w∪({17,18,43,44,45,46,47}:Finset ℕ),d.mem j=a.mem j) ∧
      ∀ s ≤ 162,(run Q tape a s).written ⊆ a.written∪(putFieldCells base foot w∪{17,18,43,44,45,46,47}) := by
  intro k h bits width depth first second seed hash tr r t slots sz recordHead bank foot head next
    params bitFit cursor cap image ptr scale root labelWidth arriving alphabet level
  let b := run Q tape a 4
  obtain ⟨locB,srcB,wordB,baseB,depthB,inB,outB,coinB,keepB,usedB⟩ := navigate_alpha tape a code.navigate
  have mid (z : ℕ) (hz : z<157) : Q[b.pc+z]?=hashGuardedAlphaCode[z]? := by
    rw [show b.pc=a.pc+4 from locB]; exact code.update z hz
  have rB (z : ℕ) (hz : z∉({2,3,10,43}:Finset ℕ)) : (b.mem z).toNat=(a.mem z).toNat :=
    congrArg BitVec.toNat (keepB z hz)
  have paramsB : PadParameters w k base bank width depth b :=
    ⟨(rB 30 (by decide)).trans params.start,(rB 31 (by decide)).trans params.height,(rB 23 (by decide)).trans params.radix,
      (rB 25 (by decide)).trans params.ww,(rB 26 (by decide)).trans params.area,(rB 27 (by decide)).trans params.field,
      (rB 28 (by decide)).trans params.precision⟩
  have bitB (z : ℕ) : readBit b.mem base z=readBit a.mem base z := by
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (z%w))
    apply keepB
    have low := safe.trans (Nat.le_add_right base (z/w))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have dep : b.mem 10=BitVec.ofNat w depth := by rw [depthB,←params.height,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨locC,flagC,imgC,extC,inC,outC,coinC,widthC,leftC,rightC,shortC,keepC,usedC⟩ :=
    hash_guarded_alpha (start:=start) (n:=n) tape b x u v q done spare mid xGood uGood vGood safe wide seed hash
      tr r t slots sz paramsB bitFit cursor cap (fun z hz=>(bitB _).trans (image z hz)) ((keepB 1 (by decide)).trans ptr)
      ((congrArg BitVec.toNat wordB).trans params.ww) ((congrArg BitVec.toNat baseB).trans params.area) dep
      ((keepB 34 (by decide)).trans scale) ((keepB 35 (by decide)).trans root) ((rB 36 (by decide)).trans labelWidth)
      ((keepB 37 (by decide)).trans arriving) ((rB 39 (by decide)).trans alphabet) ((rB 40 (by decide)).trans level)
  let c := run Q tape b 157
  have pcC : c.pc=a.pc+161 := locC.trans (congrArg (·+157) locB)
  obtain ⟨locD,ptrD,keepD,inD,outD,coinD,usedD⟩ :=
    record_move (Q:=Q) tape c 1 43 (by rw [pcC]; exact code.restore)
  let d := run Q tape c 1
  let firstRegs := ({2,3,10,43}:Finset ℕ)
  let midCells := putFieldCells base foot w∪({17,18,44,45,46,47}:Finset ℕ)
  let allCells := putFieldCells base foot w∪({17,18,43,44,45,46,47}:Finset ℕ)
  have free (i : ℕ) (lo : 18 < i) (hi : i<44) : c.mem i=b.mem i := by
    apply keepC
    have ge := safe.trans (Nat.le_add_right base (foot/w))
    change i∉midCells
    simp only [midCells,putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have all (i : ℕ) (lo : 18 < i) (hi : i<43) : (d.mem i).toNat=(a.mem i).toNat := by
    apply congrArg BitVec.toNat
    apply (keepD i (by omega)).trans
    apply (free i lo (by omega)).trans
    apply keepB
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  have paramsD : PadParameters w k base bank width depth d :=
    ⟨(all 30 (by decide) (by decide)).trans params.start,(all 31 (by decide) (by decide)).trans params.height,
      (all 23 (by decide) (by decide)).trans params.radix,(all 25 (by decide) (by decide)).trans params.ww,
      (all 26 (by decide) (by decide)).trans params.area,(all 27 (by decide) (by decide)).trans params.field,
      (all 28 (by decide) (by decide)).trans params.precision⟩
  have bitD (z : ℕ) : readBit d.mem base z=readBit c.mem base z := by
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (z%w))
    exact keepD _ (Nat.ne_of_gt ((by decide : 1<48).trans_le (safe.trans (Nat.le_add_right base (z/w)))))
  have lowRegs : Finset.range 16⊆allCells := Finset.subset_union_left.trans Finset.subset_union_left
  have initial : firstRegs⊆allCells := by
    intro z hz
    simp only [firstRegs,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h <;> subst z
    · exact lowRegs (by decide)
    · exact lowRegs (by decide)
    · exact lowRegs (by decide)
    · exact Finset.mem_union_right _ (by decide)
  have middle : midCells⊆allCells := Finset.union_subset_union_right (by decide)
  dsimp only
  rw [show 162=4+(157+1) from rfl,run_add,run_add]
  refine ⟨locD.trans (congrArg (·+1) pcC),(keepD 44 (by decide)).trans flagC,
    fun z hz=>(bitD _).trans (imgC z hz),fun z hz=>(bitD z).trans ((extC z hz).trans (bitB z)),
    inD.trans (inC.trans inB),outD.trans (outC.trans outB),coinD.trans (coinC.trans coinB),
    (congrArg BitVec.toNat (keepD 46 (by decide))).trans widthC,ptrD.trans ((free 43 (by decide) (by decide)).trans srcB),
    paramsD,(keepD 7 (by decide)).trans (leftC.trans (keepB 7 (by decide))),
    (keepD 8 (by decide)).trans (rightC.trans (keepB 8 (by decide))),
    (keepD 41 (by decide)).trans (shortC.trans (keepB 41 (by decide))),?_,?_⟩
  · intro z hz
    exact (keepD z (fun eqn=> hz (eqn ▸ lowRegs (by decide : 1∈Finset.range 16)))).trans
      ((keepC z (fun mem=> hz (middle mem))).trans (keepB z (fun mem=> hz (initial mem))))
  · intro s hs
    apply (run_written_mono Q tape a hs).trans
    rw [run_add,run_add]
    have chargeB := usedB.le.trans (Finset.union_subset_union_right initial)
    have chargeC := (usedC 157 le_rfl).trans (Finset.union_subset chargeB (middle.trans Finset.subset_union_right))
    exact usedD.le.trans (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (lowRegs (by decide)),chargeC⟩)

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

theorem emitted_child_word_bounds {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let n := T.length
    levelBits σ P.length L.i≤ w ∧ hashB σ P.length≤ w ∧ slotBits (kCnt σ P.length) n+1≤ w ∧
    n<2^w ∧ 4*P.length<2^w ∧ 2*Nat.clog 2 g<2^w := by
  intro L g n
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have f0 := (MachineProof.seeded_label_word_fits exponent n P.length σ L.i hmn hn short nonempty alphabet).trans word
  have f1 := (MachineProof.seeded_label_word_fits exponent n P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have hash : hashB σ P.length≤ w := by simp [levelBits] at f1; omega
  have slot := (counter_slot_width_fit exponent n P.length σ hmn alphabet).1.trans word
  have size : L.P.length≤ P.length+1 := by
    simpa [L,seededBuild,rawStr] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have ar : g≤ n+1 := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span.trans
    (size.trans (Nat.succ_le_succ hmn))
  have low : Nat.clog 2 g≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ep := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have cap : n+1≤2^ell n := MainProof.lt_pow_ell n
  have big : 4*(n+1)<2^w := by
    calc
      4*(n+1)≤4*2^ell n := Nat.mul_le_mul_left _ cap
      _ = 2^(ell n+2) := by rw [Nat.pow_add,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨f0,hash,slot,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongPersistentChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

theorem long_child_counter_length (save entry : ℕ) : (longChildCounterCode save entry).length=763 := by
  have p : (childProjectionCode (entry+48)).length=480 := rfl
  have dec : (counterDispatchCode (entry+576)).length=15 := rfl
  have push : (stackChildCode (entry+591) (entry+715) 10 11).length=124 := rfl
  have cp (s d : ℕ) : (childBankCopy s d).length=48 := by simp [childBankCopy]
  simp only [longChildCounterCode,protectedChildCode,List.length_append,p,dec,push,cp]

attribute [local irreducible] DynBrooks.run

theorem persistent_long_child {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    PersistentLongChild P T seed j pre post ω base start save := by
  unfold PersistentLongChild
  intro L m n k g dt width bits h u v Q S A side Z r valid idx x G pred vals state slots idxNext history slotsNext predNext rs rh tr rr t done spare ss
    front bank last foot dep fitWork fit a pc args park params cursor cap image ew alphabetA levelA
  have qEq : pre++longChildCounterCode save pre.length++(alphaRecordCallCode++post)=Q := by
    simp only [Q,LongChildBody,List.append_assoc]
  have endWork : start+2*h≤ bank := by dsimp only [bank,front];rw [counter_record_prefix_length];omega
  have cover : last≤ foot := by dsimp only [last,foot];rw [Nat.succ_mul];omega
  have address:=(Nat.succ_le_succ (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) cover) base)).trans_lt cap
  have lens (l : ℕ) : (slots l).length=dt+1 := folded_slots_length k n dt (vals.take l)
  have slotA := (counter_fields_image a (slots idx)).mp
    (((header_image_append_iff a _ _).mp ((header_image_append_iff a _ _).mp image).2).1)
  obtain ⟨_,_,sign,nFit,clock,dtFit⟩:=emitted_child_word_bounds P T seed hm hmn short hn alphabet word j live
  have sectionRun:=long_child_counter (base:=base) (start:=start) (stack:=bank) P T seed hm hmn short j live pre
    (alphaRecordCallCode++post) ω low safe S A side r valid ss dep a pc args fit park (fitWork.trans endWork)
    params slotA ew alphabetA levelA clock sign nFit dtFit (cover.trans_lt cursor) address
  change LongChildCounterResult (pre++longChildCounterCode save pre.length++(alphaRecordCallCode++post)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at sectionRun
  rw [qEq] at sectionRun
  obtain ⟨clocks,pcB,parkB,slotB,ib,ob,cb,keep,shadow,high,mask,used⟩:=sectionRun
  let b:=run Q ω a clocks
  let work:=fun l : Fin h=> readBit b.mem base (start+h+l.val)
  let frontB:=counterRecordPrefix h bits L.c rs work u v tr rr t
  have lenFront : frontB.length=front.length:=by simp only [frontB,front,counter_record_prefix_length]
  have atFoot : last+width=foot := by dsimp only [last,foot];rw [Nat.succ_mul];omega
  have imB : HeaderImage b base start (frontB++(counterFields width (slots (idx+1))++List.ofFn (counterAlphaFlags (pred idx) done spare))) :=
    long_child_record_image a b rs rh u v tr rr t (slots idx) (slots (idx+1)) _ ((lens _).trans (lens _).symm)
      image slotB fitWork (fun bit h1 h2=> mask bit h1 (by rw [lens] at h2;rw [atFoot];exact h2))
  have parsB : PadParameters w k base (start+frontB.length) width dt b := by
    rw [lenFront]
    constructor <;> rw [keep _ (by decide)] <;>
      first | exact params.start | exact params.height | exact params.radix | exact params.ww | exact params.area |
        exact params.field | exact params.precision
  have argsB := args.frame keep
  let p:=pre++longChildCounterCode save pre.length
  have len : p.length=pre.length+763:=by simp only [p,List.length_append,long_child_counter_length]
  have code : AlphaRecordCallAt Q b.pc := by
    rw [show b.pc=p.length from pcB.trans len.symm]
    simpa only [Q,p,LongChildBody,List.append_assoc] using alpha_record_call_append p post
  have cg:=arriving_label_coded P T seed hm j live S A side r valid
  obtain ⟨ug,vg⟩:=trained_labels_coded P T seed hm j live
  have wide : 5≤ w := by
    have ep:=MainProof.ell_pos n
    have lw:=(Nat.mul_le_mul_right (ell n) (show 5≤2*(64*(exponent+1)+33) by omega)).trans word
    omega
  have cut : G.take (idx+1)=G.take idx++[x] := by
    obtain ⟨ok,_,elt,_⟩:=aligned_child_cut (fun p : Bool×ParseTree=> p.2.label) Z g r (by dsimp [g];omega) valid
    change idx< G.length at ok
    change G[idx]?=some x at elt
    rw [List.getElem?_eq_getElem ok] at elt
    rw [List.take_succ_eq_append_getElem ok,Option.some.inj elt]
  have next : pred (idx+1)=alphaRead L.i L.u L.v (pred idx) x := by
    simp only [pred,cut,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let e:=run Q ω b 162
  have footEq : start+frontB.length+(dt+1)*width=foot:=congrArg (fun l=> start+l+(dt+1)*width) lenFront
  have cursorB:=footEq.trans_lt cursor
  have capB:=(congrArg (fun l=> base+l/w+1) footEq).trans_lt cap
  have abiImage : HeaderImage b base start ((frontB++counterFields width (slots (idx+1)))++List.ofFn (counterAlphaFlags (pred idx) done spare)) := by rw [List.append_assoc];exact imB
  have step:=alpha_record_call (Q:=Q) (σ:=σ) (m:=m) (i:=L.i) (count:=L.c) (base:=base) (start:=start) (n:=n) ω b x L.u L.v (pred idx) done spare code cg ug vg (by omega) wide
    rs work tr rr t (slots (idx+1)) (lens _) parsB fit.fit cursorB capB abiImage
    argsB.ptr argsB.scale argsB.root argsB.wid argsB.label ((congrArg BitVec.toNat (keep 39 (by decide))).trans alphabetA)
    ((congrArg BitVec.toNat (keep 40 (by decide))).trans levelA)
  obtain ⟨pcE,flag,patch,away,ie,oe,ce,wid,ptr,paramsE,_,_,_,same,writes⟩:=step
  have pe (bit : ℕ) (hx : bit< foot ∨ foot+5≤ bit) : readBit e.mem base bit=readBit b.mem base bit :=
    away bit (by change bit< start+frontB.length+(dt+1)*width ∨ start+frontB.length+(dt+1)*width+5≤ bit;rw [footEq];exact hx)
  have stays (l : ℕ) (lower : 48≤ l ∨ 18< l ∧ l<43) (upper : l< base) : e.mem l=b.mem l := by
    apply same
    change l∉putFieldCells base (start+frontB.length+(dt+1)*width) w∪({17,18,43,44,45,46,47}:Finset ℕ)
    rw [lenFront]
    have ge:=Nat.le_add_right base (foot/w)
    change l∉putFieldCells base foot w∪({17,18,43,44,45,46,47}:Finset ℕ)
    simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,not_or]
    omega
  have sum : run Q ω a (clocks+162)=e := run_add .. 
  refine ⟨clocks+162,?_⟩
  dsimp only
  rw [sum]
  refine ⟨work,pcE.trans (by change b.pc+162=_;rw [show b.pc=_ from pcB]),?_,?_,?_,?_,?_,?_,?_,?_,
    ie.trans ib,oe.trans ob,ce.trans cb,?_⟩
  · change ParkedChild e σ m L.i L.c base start ss (G.take (idx+1))
    rw [cut]
    exact parkB.during (fun l _ close=> pe l (.inl (close.trans_le (fitWork.trans (endWork.trans (Nat.le_add_right ..))))))
  · simpa only [←next,List.append_assoc] using patch
  · change PadParameters w k base (start+frontB.length) width dt e at paramsE
    rw [lenFront] at paramsE
    exact paramsE
  · simpa only [←next] using flag
  · intro l hl
    by_cases one : l=1
    · subst l;exact ptr.trans (keep 1 (by decide))
    have range : 32< l ∧ l<41 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hl;omega
    exact (stays l (Or.inr (by omega)) (by omega)).trans (keep l (by omega))
  · intro l hl
    exact (stays _ (.inl (by omega)) (by omega)).trans (shadow l hl)
  · intro l lo hi hs
    exact (stays l (.inl (by omega)) hi).trans (high l lo hi hs)
  · intro bit out
    have first : start≤ childProjectionFrames σ m L.i L.c start:=Nat.le_add_right .. 
    have h1 : bit< childProjectionFrames σ m L.i L.c start ∨ childProjectionEnd σ m L.i L.c start≤ bit:=by omega
    have h2 : bit< bank ∨ last+width≤ bit:=by omega
    exact (pe bit (by omega)).trans (mask bit h1 h2)
  · intro t ht
    apply (run_written_mono Q ω a ht).trans
    rw [sum]
    have wr:=writes 162 le_rfl
    change e.written⊆b.written∪(putFieldCells base (start+frontB.length+(dt+1)*width) w∪_) at wr
    rw [lenFront] at wr
    exact wr.trans (Finset.union_subset ((used clocks le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_right))

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem solution {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    PersistentLongChild P T seed j pre post ω base start save :=
  @ExactPatternStream.ImplementationProof.persistent_long_child σ w exponent base start save P T seed hm hmn short hn alphabet word j live pre post ω low safe
