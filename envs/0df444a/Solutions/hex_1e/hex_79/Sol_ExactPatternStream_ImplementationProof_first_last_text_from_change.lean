-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.first_last_text_from_change
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:50:29.989396+00:00
-- url     : https://prove2.me/submissions/91fb0cac-202e-490a-9fc1-40538f015e33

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
import Theorems.hex_58.hex_65.Thm_ExactPatternStream_ImplementationProof_final_first_change_level
import Theorems.hex_8b.hex_7e.Thm_ExactPatternStream_ImplementationProof_text_phase_handoff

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

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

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

/- Stage.SeedVector -/
section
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

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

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

end ExactPatternStream.MachineProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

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

end ExactPatternStream.MachineProof
end

/- Stage.WordWidthRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92WordWidthRAM_moving_bit {j w : ℕ} (h : j< w) :
    (BitVec.ofNat w (2^j)).msb=decide (w-1≤ j) := by
  rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (Nat.pow_le_pow_iff_right (by decide : 1<2) (n:=w-1) (m:=j))

private theorem lemma92WordWidthRAM_width_at {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (j : ℕ) (lower : j< w) : lemma92WordWidthRAM_WidthAt (run widthCode ω c (3+4*j)) j := by
  induction j with
  | zero => simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,pc]
  | succ j ih =>
    let d:=run widthCode ω c (3+4*j)
    obtain ⟨entry,bit,counter,unit⟩:=ih (by omega)
    change d.pc=3 at entry
    change d.mem 0=BitVec.ofNat w (2^j) at bit
    change d.mem 1=BitVec.ofNat w (j+1) at counter
    change d.mem 2=1 at unit
    have sign : (d.mem 0).msb=false := by
      rw [bit,lemma92WordWidthRAM_moving_bit (by omega),decide_eq_false (by omega)]
    have nextbit : d.mem 0+d.mem 0=BitVec.ofNat w (2^(j+1)) := by
      rw [bit,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have nextcount : d.mem 1+d.mem 2=BitVec.ofNat w (j+1+1) := by
      rw [counter,unit]; exact (BitVec.ofNat_add (j+1) 1).symm
    rw [show 3+4*(j+1)=(3+4*j)+4 by omega,run_add]
    change lemma92WordWidthRAM_WidthAt (run widthCode ω d 4) (j+1)
    simp [lemma92WordWidthRAM_WidthAt,run,Function.iterate_succ_apply',step,widthCode,Config.assign,entry,sign,
      nextbit,nextcount,unit,counter,BitVec.ofNat_add]

theorem width_read {w : ℕ} (hw : 0< w) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0) :
    let z:=run widthCode ω c ((3+4*(w-1))+1)
    z.pc=7 ∧ (z.mem 1).toNat=w := by
  let j:=w-1
  let d:=run widthCode ω c (3+4*j)
  have hj : j< w := by dsimp [j]; omega
  obtain ⟨entry,bit,counter,_⟩:=lemma92WordWidthRAM_width_at ω c pc j hj
  change d.pc=3 at entry
  change d.mem 0=BitVec.ofNat w (2^j) at bit
  change d.mem 1=BitVec.ofNat w (j+1) at counter
  have sign : (d.mem 0).msb=true := by rw [bit,lemma92WordWidthRAM_moving_bit hj,decide_eq_true (by rfl)]
  have result : (d.mem 1).toNat=w := by
    rw [counter,show j+1=w by dsimp [j]; omega,BitVec.toNat_ofNat,Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  dsimp only
  rw [run_succ]
  change (step widthCode ω d).pc=7 ∧ ((step widthCode ω d).mem 1).toNat=w
  simp [step,widthCode,entry,sign,result]

theorem width_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run widthCode ω c t).written⊆c.written∪Finset.range 3 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I h
  simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]

end ExactPatternStream.MachineProof
end

/- Stage.HeaderWordWidth -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_header_word_width {Q : Program} {entry w : ℕ} (code : AtBoundary Q widthCode entry 7)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+7 ∧ (d.mem 1).toNat=w ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 2 < i → d.mem i=c.mem i) ∧ d.written ⊆ c.written∪Finset.range 3 := by
  have one (z : Config w) : let d := step widthCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ i, 2 < i → d.mem i=z.mem i) := by
    cases eqn : widthCode[z.pc]? with
    | none => simp [step,eqn]
    | some i =>
      have ins := List.mem_of_getElem? eqn
      simp only [widthCode,List.mem_cons,List.not_mem_nil,or_false] at ins
      rcases ins with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,eqn,Config.assign] <;> first
        | split <;> simp
        | intro i hi; apply Function.update_of_ne; omega
  let c₀ := {c with pc:=0}
  have lifts : atBase entry c₀=c := by cases c; simp_all [c₀,atBase]
  let t := 3+4*(w-1)+1
  let z := run widthCode ω c₀ t
  have frame (j : ℕ) : let y := run widthCode ω c₀ j
      y.input=c₀.input ∧ y.output=c₀.output ∧ y.coinPos=c₀.coinPos ∧
      (∀ i, 2 < i → y.mem i=c₀.mem i) := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨a,b,d,h⟩ := one (run widthCode ω c₀ j)
      rw [run_succ]
      exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2.1,fun i hi => (h i hi).trans (ih.2.2.2 i hi)⟩
  obtain ⟨loc,read⟩ := width_read hw ω c₀ rfl
  obtain ⟨s,done,_⟩ := inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ loc
  rw [lifts] at done
  obtain ⟨ins,outs,cur,keep⟩ := frame t
  exact ⟨atBase entry z,⟨s,done⟩,congrArg (entry+·) loc,read,ins,outs,cur,keep,width_space ω c₀ t⟩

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

/- Stage.SeedParameterLog -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem run_parameter_log {Q : Program} {entry w dst x : ℕ} {prep : List Assignment}
    (code : ParameterLogAt Q entry prep dst) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (arg : (regEval prep c.mem 0).toNat=x) (pos : 0 < x) (cap : 4*x < 2^w)
    (small : regCells prep ⊆ Finset.range 18) (fixed : dst < 18) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+prep.length+10 ∧
      (∀ i, 4 < i → d.mem i=Function.update (regEval prep c.mem) dst (BitVec.ofNat w (Nat.clog 2 x)) i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c prep.length
  obtain ⟨locA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω prep c (pc.symm ▸ code.prepare)
  change a.mem=regEval prep c.mem at memA
  obtain ⟨b,ab,locB,_,logarithm,inB,outB,curB,wrB,otherB⟩ :=
    inline_clog code.logarithm ω a (locA.trans (congrArg (·+prep.length) pc)) (by rw [memA]; exact arg) pos cap
  let d := b.assign dst (b.mem 3)
  have save : step Q ω b=d := by rw [step,locB,code.save]; simp [d]
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨prep.length,rfl⟩).trans (ab.trans ⟨1,save⟩)
  refine ⟨d,reach,congrArg (·+1) locB,?_,inB.trans inA,outB.trans outA,curB.trans curA,?_⟩
  · intro i hi
    by_cases same : i=dst
    · subst i; simpa [d,Config.assign] using logarithm
    · simpa [d,Config.assign,Function.update_of_ne same,memA] using otherB i hi
  · have aCap : a.written ⊆ c.written∪Finset.range 18 := by
      rw [show a.written=_ from wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans Finset.subset_union_right)
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 18)).trans Finset.subset_union_right))
    exact Finset.insert_subset_iff.mpr ⟨Finset.subset_union_right (Finset.mem_range.mpr fixed),bCap⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterLogs -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem run_parameter_logs {Q : Program} {entry w m σ : ℕ} (code : ParameterLogsAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (len : (c.mem 172).toNat=m) (alpha : (c.mem 171).toNat=σ) (lo : 2 ≤ m+σ)
    (sumFit : 4*(m+σ) < 2^w) (lengthFit : 4*(bigL σ m+1) < 2^w)
    (rawFit : 4*(σ+2) < 2^w) (hw : 0 < w) :
    ∃ e, Reach Q ω c e ∧ e.pc=entry+57 ∧ (e.mem 1).toNat=w ∧
      e.mem 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)) ∧
      e.mem 10=BitVec.ofNat w (expBits σ m) ∧ e.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) ∧
      (∀ i, 4 < i → i∉({9,10,12,14} : Finset ℕ) → e.mem i=c.mem i) ∧
      e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧ e.written ⊆ c.written∪Finset.range 18 := by
  let L := bigL σ m
  let k := Nat.clog 2 (m+σ)
  have kpos : 0 < k := Nat.clog_pos (by decide) lo
  have lpos : 0 < L := by change 0 < 8*k; omega
  have argA : (regEval parameterSumOps c.mem 0).toNat=m+σ := by
    simp [parameterSumOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,len,alpha,
      Nat.mod_eq_of_lt (by omega : m+σ < 2^w)]
  obtain ⟨a,ca,pcA,vA,inA,outA,curA,wrA⟩ :=
    run_parameter_log code.first ω c pc argA (by omega) sumFit (by decide) (by decide)
  have aValue : a.mem 12=BitVec.ofNat w k := by simpa [k] using vA 12 (by decide)
  have aOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 12) : a.mem i=c.mem i := by
    simpa [parameterSumOps,regEval,Assignment.apply,Function.update_of_ne,hn,show i ≠ 0 by omega] using vA i hi
  have scale : regEval parameterLengthOps a.mem 12=BitVec.ofNat w L ∧
      regEval parameterLengthOps a.mem 0=BitVec.ofNat w L := by
    simp [parameterLengthOps,regEval,Assignment.apply,RegOp.eval,aValue,←BitVec.ofNat_add]
    change BitVec.ofNat w _=BitVec.ofNat w (8*k)
    congr 1 <;> omega
  have argB : (regEval parameterLengthOps a.mem 0).toNat=L := by
    rw [scale.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega)]
  obtain ⟨b,ab,pcB,vB,inB,outB,curB,wrB⟩ :=
    run_parameter_log code.precision ω a pcA argB lpos (by dsimp [L]; omega) (by decide) (by decide)
  have bValue : b.mem 9=BitVec.ofNat w (Nat.clog 2 L) := by simpa using vB 9 (by decide)
  have bLength : b.mem 12=BitVec.ofNat w L := by simpa [scale.1] using vB 12 (by decide)
  have bOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 9) (ht : i ≠ 12) : b.mem i=a.mem i := by
    simpa [parameterLengthOps,regEval,Assignment.apply,Function.update_of_ne,hn,ht,show i ≠ 0 by omega] using vB i hi
  have one : 1 < 2^w := by omega
  have argC : (regEval parameterExponentOps b.mem 0).toNat=L+1 := by
    simp [parameterExponentOps,regEval,Assignment.apply,RegOp.eval,bLength,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp [L]; omega : L+1 < 2^w)]
  obtain ⟨d,bd,pcD,vD,inD,outD,curD,wrD⟩ :=
    run_parameter_log code.exponent ω b pcB argC (by omega) lengthFit (by decide) (by decide)
  have dValue : d.mem 10=BitVec.ofNat w (expBits σ m) := by simpa [expBits,L] using vD 10 (by decide)
  have dOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 10) : d.mem i=b.mem i := by
    simpa [parameterExponentOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vD i hi
  have alphabet : (d.mem 171).toNat=σ := by rw [dOther 171 (by decide) (by decide),
    bOther 171 (by decide) (by decide) (by decide),aOther 171 (by decide) (by decide),alpha]
  have alphabetWord : d.mem 171=BitVec.ofNat w σ := by rw [←alphabet,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have argR : (regEval parameterAlphabetOps d.mem 0).toNat=σ+2 := by
    simp [parameterAlphabetOps,regEval,Assignment.apply,RegOp.eval,alphabetWord,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : σ+2 < 2^w)]
  obtain ⟨r,dr,pcR,vR,inR,outR,curR,wrR⟩ :=
    run_parameter_log code.alphabet ω d pcD argR (by omega) rawFit (by decide) (by decide)
  have rValue : r.mem 14=BitVec.ofNat w (Nat.clog 2 (σ+2)) := by simpa using vR 14 (by decide)
  have rOther (i : ℕ) (hi : 4 < i) (hn : i ≠ 14) : r.mem i=d.mem i := by
    simpa [parameterAlphabetOps,regEval,Assignment.apply,Function.update_of_ne,hn,
      show i ≠ 2 by omega,show i ≠ 0 by omega] using vR i hi
  obtain ⟨e,re,pcE,word,inE,outE,curE,vE,wrE⟩ := inline_header_word_width code.width ω r pcR hw
  refine ⟨e,ca.trans (ab.trans (bd.trans (dr.trans re))),pcE,word,?_,?_,?_,?_,
    inE.trans (inR.trans (inD.trans (inB.trans inA))),outE.trans (outR.trans (outD.trans (outB.trans outA))),
    curE.trans (curR.trans (curD.trans (curB.trans curA))),?_⟩
  · rw [vE 9 (by decide),rOther 9 (by decide) (by decide),dOther 9 (by decide) (by decide)]; exact bValue
  · rw [vE 10 (by decide),rOther 10 (by decide) (by decide)]; exact dValue
  · rw [vE 14 (by decide)]; exact rValue
  · intro i hi hs
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
    rw [vE i (by omega),rOther i hi hs.2.2.2,dOther i hi hs.2.1,bOther i hi hs.1 hs.2.2.1,aOther i hi hs.2.2.1]
  · let R := c.written∪Finset.range 18
    have low : Finset.range 18 ⊆ R := Finset.subset_union_right
    have cb := wrB.trans (Finset.union_subset wrA low)
    have cd := wrD.trans (Finset.union_subset cb low)
    have cr := wrR.trans (Finset.union_subset cd low)
    exact wrE.trans (Finset.union_subset cr ((Finset.range_mono (by decide : 3 ≤ 18)).trans low))

end ExactPatternStream.ImplementationProof.SeedRow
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

/- Stage.CanonicalFirstTrigger -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92CanonicalFirstTrigger_root_of_run (F : GroupHash) (fuel : ℕ) (P T : List ParseTree) (AP AT : List Bool)
    (u v : Label) (j : ℕ) (nontrivial : (labels P).length ≠ 1) (hd : (labels P).getD 1 default=u)
    (run : runLength (labels P) u=j) (short : j ≠ (labels P).length-1)
    (atStop : (labels P).getD (j+1) default=v) :
    let B := buildFrom F (fuel+1) 0 1 P AP T AT [] [] [] []
    let L := lvl B 0
    0 < topIndex B ∧ L.u=u ∧ L.c=j ∧ L.v=v ∧ L.g=j+2 := by
  dsimp only
  rw [buildFrom]
  dsimp only
  rw [if_neg nontrivial,hd,run,if_neg short,atStop]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [topIndex,List.length_cons,Nat.add_sub_cancel]
  apply List.length_pos_iff.mpr
  apply ResidualProof.buildFrom_ne_nil

theorem canonical_first_trigger {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (positive : 0 < j) (live : j < P.length)
    (head : Fin σ) (same : ∀ i (h : i < j), P[i]'(h.trans live)=head) (different : P[j]≠head) :
    let B := seededBuild P T seed
    let L := lvl B 0
    0 < topIndex B ∧ L.u=.raw head.val ∧ L.c=j ∧ L.v=.raw P[j].val ∧ L.g=j+2 := by
  let f := fun x : Fin σ => Label.raw x.val
  let S := ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true)
  have ls : labels S = .guard :: P.map f := by
    simp [S,labels,ParseTree.label,rawStr,List.map_map,Function.comp_def,f]
  have len : (labels S).length=P.length+1 := by simp [ls]
  have rawAt (i : ℕ) (hi : i < P.length) : (labels S).getD (i+1) default=f P[i] := by
    simp [ls,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have leading : P.take j=List.replicate j head := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left live.le]
    · intro i hi hi'
      rw [List.getElem_take,List.getElem_replicate]
      exact same i (by simpa [Nat.min_eq_left live.le] using hi)
  have splitAt : P = List.replicate j head ++ P[j] :: P.drop (j+1) := by
    conv_lhs => rw [←List.take_append_drop j P]
    rw [leading,List.drop_eq_getElem_cons live]
  have diff : f P[j] ≠ f head := fun eq => different (Fin.ext (Label.raw.inj eq))
  have run : runLength (labels S) (f head)=j := by
    simp only [runLength,ls,List.drop_succ_cons,List.drop_zero]
    conv_lhs => arg 1; arg 2; rw [splitAt]
    rw [List.map_append,List.map_replicate,List.map_cons,List.takeWhile_append_of_pos]
    · simp [diff]
    · intro a ha; obtain rfl := List.eq_of_mem_replicate ha; simp
  apply lemma92CanonicalFirstTrigger_root_of_run (seededF seed) ((rawStr P).length+1) S _ _ _ (f head) (f P[j]) j
  · omega
  · simpa only [same 0 positive] using rawAt 0 (positive.trans live)
  · exact run
  · omega
  · exact rawAt j live

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPatternChange -/
section
universe u

namespace ExactPatternStream.ImplementationProof

theorem canonical_first_change {α : Type u} [DecidableEq α]
    (P : List α) (hm : 1 ≤ P.length)
    (nonconstant : P ≠ List.replicate P.length (P[0]'hm)) :
    let head := P[0]'hm
    let j := P.findIdx (fun a => decide (a ≠ head))
    ∃ (live : j < P.length), 0 < j ∧ P[j] ≠ head ∧
      (∀ i, (hi : i < j) → P[i]'(Nat.lt_trans hi live) = head) ∧
      ∀ r, (hr : r < P.length) → P[r] ≠ head →
        (∀ i, (hi : i < r) → P[i]'(Nat.lt_trans hi hr) = head) → r = j := by
  intro head j
  let pred := fun a => decide (a ≠ head)
  have live : j < P.length := by
    apply Classical.byContradiction
    intro h
    have cap : j ≤ P.length := List.findIdx_le_length
    have eq : P.findIdx pred = P.length := by change j = _; omega
    apply nonconstant
    apply List.eq_replicate_of_mem
    intro x hx
    have hx' := List.findIdx_eq_length.mp eq x hx
    simpa [pred, head] using hx'
  have spec := (List.findIdx_eq (p := pred) (xs := P) live).mp (show P.findIdx pred = j from rfl)
  have different : P[j] ≠ head := by simpa [pred] using spec.1
  have same (i : Nat) (hi : i < j) : P[i]'(Nat.lt_trans hi live) = head := by
    simpa [pred] using spec.2 i hi
  have positive : 0 < j := by
    apply Classical.byContradiction
    intro h
    have zero : j=0 := by omega
    exact different (by simp [zero,head])
  refine ⟨live,positive,different,same,?_⟩
  intro r hr diff earlier
  exact ((List.findIdx_eq (p := pred) (xs := P) hr).mpr
    ⟨by simpa [pred] using diff,fun i hi => by simpa [pred] using earlier i hi⟩).symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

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

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapValues -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem boot_clog_succ (n : ℕ) (hn : 0< n) : Nat.clog 2 (n+1)=Nat.log 2 n+1 := by
  apply Nat.le_antisymm
  · apply Nat.clog_le_of_le_pow
    exact Nat.lt_pow_succ_log_self (by decide) n
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn.ne'))

theorem boot_precision (m σ : ℕ) (pos : 0< bigL σ m) : kCnt σ m=Nat.clog 2 (bigL σ m)+2 := by
  have twice (a : ℕ) (ha : 0< a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*a)]
    rw [show (2*a+2-1)/2=a by omega]
  change Nat.clog 2 (4*bigL σ m)=_
  rw [show 4*bigL σ m=2*(2*bigL σ m) by omega,twice _ (by omega),twice _ pos]

theorem bootstrap_param_values {w σ m : ℕ} (a : ℕ→BitVec w)
    (hardware : (a 1).toNat=w) (h : a 9=BitVec.ofNat w (Nat.clog 2 (bigL σ m)))
    (e : a 10=BitVec.ofNat w (expBits σ m)) (raw : a 14=BitVec.ofNat w (levelBits σ m 0))
    (pos : 0< bigL σ m) :
    let z:=regEval bootstrapParamOps a
    (z 327).toNat=w ∧ z 337=BitVec.ofNat w (levelBits σ m 0) ∧ z 338=BitVec.ofNat w (kCnt σ m) ∧
    z 141=BitVec.ofNat w (hashB σ m) ∧ z 330=BitVec.ofNat w (levelBits σ m 1) := by
  intro z
  have precision:=boot_precision m σ pos
  simp [z,bootstrapParamOps,regEval,Assignment.apply,RegOp.eval,hardware,h,e,raw,
    precision,levelBits,bCnt,hashB,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
    BitVec.ofNat_add_ofNat]
  all_goals first | omega | constructor <;> congr 1 <;> omega

theorem bootstrap_base_values {w σ m g : ℕ} (a : ℕ→BitVec w) (hw : 544<2^w)
    (h : a 12=BitVec.ofNat w (Nat.clog 2 (m+σ))) (group : (a 194).toNat=g)
    (cap : 512+68*bigL σ m+1<2^w) :
    let z:=regEval bootstrapBaseOps a
    z 75=BitVec.ofNat w (Nat.clog 2 (m+σ)) ∧ z 339=BitVec.ofNat w (bigL σ m) ∧
    (z 328).toNat=recordsBaseAfterSeeds 512 (68*bigL σ m) g ∧ z 8=1 := by
  intro z
  let v:=a 12
  let l:=v+v+(v+v)+(v+v+(v+v))
  let two : BitVec w:=1+1
  let four:=two*two
  let x:=four*four
  let numerator:=(x*four+four)*l
  let addr:=numerator/(a 194)+(x*x+x*x)+1
  have ev : z 75=v ∧ z 339=l ∧ z 328=addr ∧ z 8=1:=by
    simp [z,bootstrapBaseOps,regEval,Assignment.apply,RegOp.eval,v,l,numerator,two,x,four,addr]
  have digits : l=BitVec.ofNat w (bigL σ m):=by
    dsimp [l,v];rw [h];simp only [BitVec.ofNat_add_ofNat,bigL];congr 1;omega
  have num : numerator=BitVec.ofNat w (68*bigL σ m):=by
    dsimp only [numerator];rw [digits]
    dsimp only [x,four,two]
    simp only [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat]
  have high : x*x+x*x=BitVec.ofNat w 512:=by
    dsimp only [x,four,two]
    simp only [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat]
  refine ⟨ev.1.trans h,ev.2.1.trans digits,?_,ev.2.2.2⟩
  rw [ev.2.2.1,show addr=numerator/(a 194)+(x*x+x*x)+1 from rfl,num,high]
  have stop:=Nat.div_le_self (68*bigL σ m) g
  have nonzero : 0< w:=by by_contra! z;simp [show w=0 by omega] at hw
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 68*bigL σ m<2^w),Nat.mod_eq_of_lt (by omega : 512<2^w),
    group,Nat.mod_eq_of_lt (by omega : 68*bigL σ m/g+512<2^w),(show (1 : BitVec w).toNat=1 from BitVec.toNat_one nonzero),Nat.mod_eq_of_lt (by omega)]
  unfold recordsBaseAfterSeeds
  omega

theorem bootstrap_root_values {w σ m n j : ℕ} (a : ℕ→BitVec w)
    (unit : a 8=1) (depth : a 12=BitVec.ofNat w (Nat.clog 2 (j+2)))
    (root : a 337=BitVec.ofNat w (levelBits σ m 0)) (hash : a 141=BitVec.ofNat w (hashB σ m))
    (L : a 339=BitVec.ofNat w (bigL σ m)) (slot : a 331=BitVec.ofNat w (slotBits (kCnt σ m) n)) :
    let z:=regEval bootstrapRootOps a
    z 329=BitVec.ofNat w ((countHeader j).length+countPayloadBits σ m n 0 j) ∧ z 172=a 349 := by
  intro z
  let d:=Nat.clog 2 (j+2)
  let two:=a 8+a 8
  let four:=two*two
  let digits:=a 12+a 12+a 12
  let cap:=(four*four+a 8)*(four+a 8)*two*a 141*(digits+a 339)
  have capEq : cap=BitVec.ofNat w (countHashBits σ m 0 j):=by
    dsimp only [cap,digits,four,two]
    rw [unit,hash,depth,L]
    simp only [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,
      countHashBits,if_true]
    congr 1;ring
  have ev : z 329=(a 12+a 12+a 8)+cap+cap+a 337+a 337+digits+(a 12+a 8)*a 331+
      (two+a 8+(two+a 8)) ∧ z 172=a 349:=by
    simp [z,bootstrapRootOps,regEval,Assignment.apply,RegOp.eval,cap,digits,two,four]
  refine ⟨ev.1.trans ?_,ev.2⟩
  rw [capEq,root,slot]
  dsimp only [digits,two]
  rw [unit,depth,countHeader_len,count_payload_arithmetic]
  simp only [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,countHashBits,if_true]
  congr 1
  ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapExec -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

theorem BootExec.trans {w : ℕ} {Q : Program} {ω : ℕ→BitVec w} {a b c : Config w}
    (f : BootExec Q ω a b) (g : BootExec Q ω b c) : BootExec Q ω a c :=
  ⟨f.reach.trans g.reach,g.input.trans f.input,g.output.trans f.output,g.coins.trans f.coins,
    g.writes.trans (Finset.union_subset f.writes Finset.subset_union_right)⟩

theorem boot_ops {w pc : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w) (ops : List Assignment)
    (code : ∀ i< ops.length,Q[pc+i]?=ops[i]?.map Assignment.instr) (here : c.pc=pc)
    (small : regCells ops⊆Finset.range 368) :
    ∃ d,BootExec Q ω c d ∧ d.pc=pc+ops.length ∧ d.mem=regEval ops c.mem ∧
      ∀ r,r∉regCells ops → d.mem r=c.mem r := by
  obtain ⟨loc,mem,ins,outs,co,wr⟩:=reg_circuit Q ω ops c (by simpa only [here] using code)
  refine ⟨_,⟨⟨ops.length,rfl⟩,ins,outs,co,?_⟩,loc.trans (congrArg (·+ops.length) here),mem,?_⟩
  · rw [wr];exact Finset.union_subset_union_right small
  · intro r hr;rw [mem];exact regEval_preserves _ _ _ hr

theorem boot_log {w pc x : ℕ} {Q : Program} {ops : List Assignment} (ω : ℕ→BitVec w) (c : Config w)
    (code : ParameterLogAt Q pc ops 12) (here : c.pc=pc) (arg : (regEval ops c.mem 0).toNat=x)
    (pos : 0< x) (margin : 4*x<2^w) (scratch : regCells ops⊆({0}:Finset ℕ)) :
    ∃ d,BootExec Q ω c d ∧ d.pc=pc+ops.length+10 ∧ d.mem 12=BitVec.ofNat w (Nat.clog 2 x) ∧
       ∀ r,4< r → r≠12 → d.mem r=c.mem r := by
  have cap : regCells ops⊆Finset.range 18:=scratch.trans (by decide)
  obtain ⟨d,run,loc,mem,ins,outs,co,wr⟩:=run_parameter_log code ω c here arg pos margin cap (by decide)
  refine ⟨d,⟨run,ins,outs,co,wr.trans (Finset.union_subset_union_right (Finset.range_mono (by decide)))⟩,loc,?_,?_⟩
  · simpa using mem 12 (by decide)
  · intro r h ne
    rw [mem r h,Function.update_of_ne ne]
    apply regEval_preserves
    exact fun hit=> by have t:=scratch hit;simp only [Finset.mem_singleton] at t;omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6500 in

theorem pattern_bootstrap_run {w e σ m n j g : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w)
    (site : PatternBootstrapAt Q e) (entry : c.pc=e)
    (text : (c.mem 170).toNat=n) (alphabet : (c.mem 171).toNat=σ)
    (deadline : (c.mem 32).toNat=m-1) (count : (c.mem 258).toNat=j) (group : (c.mem 194).toNat=g)
    (hm : 0< m) (hn : 0< n) (sumPos : 2≤ m+σ)
    (room : 4*(m+σ)<2^w) (lRoom : 4*(bigL σ m+1)<2^w) (alphaRoom : 4*(σ+2)<2^w)
    (nRoom : 4*(n+1)<2^w) (jRoom : 4*(j+2)<2^w)
    (constant : 544<2^w) (baseFit : 512+68*bigL σ m+1<2^w)
    (labelFit : levelBits σ m 1<2^w) (slotFit : slotBits (kCnt σ m) n<2^w)
    (endFit : (countHeader j).length+countPayloadBits σ m n 0 j<2^w) :
    ∃ z,BootExec Q ω c z ∧ z.pc=e+199 ∧
      (z.mem 327).toNat=w ∧ (z.mem 328).toNat=recordsBaseAfterSeeds 512 (68*bigL σ m) g ∧
      (z.mem 329).toNat=(countHeader j).length+countPayloadBits σ m n 0 j ∧
      (z.mem 330).toNat=levelBits σ m 1 ∧ (z.mem 331).toNat=slotBits (kCnt σ m) n ∧
      z.mem 75=BitVec.ofNat w (Nat.clog 2 (m+σ)) ∧ z.mem 141=BitVec.ofNat w (hashB σ m) ∧
      z.mem 337=BitVec.ofNat w (levelBits σ m 0) ∧ z.mem 338=BitVec.ofNat w (kCnt σ m) ∧
      z.mem 339=BitVec.ofNat w (bigL σ m) ∧
      ∀ r,r<18 ∨ 18≤ r ∧ r<75 ∨ 75< r ∧ r<141 ∨ 141< r ∧ r<327 ∨ 368≤ r → z.mem r=c.mem r := by
  obtain ⟨a,ca,pa,ma,fa⟩:=boot_ops ω c _ site.save entry (by decide)
  have cp:=copyBank_image (w:=w) (src:=0) (dst:=350) (n:=18) c.mem (Or.inl (by decide))
  obtain ⟨b,ab,pb,mb,fb⟩:=boot_ops ω a _ site.start pa (by decide)
  have bSaved : b.mem 349=c.mem 172:=by rw [mb];simp [bootstrapStartOps,regEval,Assignment.apply,RegOp.eval,fa 172 (by decide)]
  have scalarB (r : ℕ) (hr : r=170 ∨ r=171 ∨ r=194 ∨ r=258 ∨ r=32) : b.mem r=c.mem r:=by
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> exact (fb _ (by decide)).trans (fa _ (by decide))
  have nonzero : 0< w:=by by_contra! hz;simp [show w=0 by omega] at constant
  have oneNat : (1:BitVec w).toNat=1:=BitVec.toNat_one nonzero
  have mreg : (b.mem 172).toNat=m:=by
    rw [mb]
    have f:=fa 32 (by decide)
    simp [bootstrapStartOps,regEval,Assignment.apply,RegOp.eval,f,BitVec.toNat_add,deadline,oneNat,
      Nat.sub_add_cancel (by omega : 1≤ m),Nat.mod_eq_of_lt (by omega : m<2^w)]
  obtain ⟨d,reachD,pd,wd,hD,eD,rD,fd,di,do',dc,dw⟩:=run_parameter_logs site.params ω b pb mreg
    ((congrArg BitVec.toNat (scalarB 171 (by decide))).trans alphabet) sumPos room lRoom alphaRoom nonzero
  have bd : BootExec Q ω b d:=⟨reachD,di,do',dc,dw.trans (Finset.union_subset_union_right (Finset.range_mono (by decide)))⟩
  have wideD (r : ℕ) (hr : 17< r) : d.mem r=b.mem r:=fd r (by omega) (by simp;omega)
  obtain ⟨f,df,pf,mf,ff⟩:=boot_ops ω d _ site.values pd (by decide)
  have lpos : 0< bigL σ m:=by have hh:=Nat.clog_pos (b:=2) (by decide) sumPos;unfold bigL;omega
  obtain ⟨hardware,raw,prec,hash,label⟩:=bootstrap_param_values d.mem wd hD eD rD lpos
  rw [←mf] at hardware raw prec hash label
  have wordF (r : ℕ) (hr : r=170 ∨ r=171 ∨ r=194 ∨ r=258) : f.mem r=c.mem r:=by
    rcases hr with rfl|rfl|rfl|rfl <;> exact (ff _ (by decide)).trans ((wideD _ (by decide)).trans (scalarB _ (by decide)))
  have fm : (f.mem 172).toNat=m:=(congrArg BitVec.toNat ((ff 172 (by decide)).trans (wideD 172 (by decide)))).trans mreg
  have fα : (f.mem 171).toNat=σ:=(congrArg BitVec.toNat (wordF 171 (by decide))).trans alphabet
  obtain ⟨h,fh,ph,log,gh⟩:=boot_log ω f site.sum pf
    (show (regEval parameterSumOps f.mem 0).toNat=m+σ by simp [parameterSumOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,fm,fα,Nat.mod_eq_of_lt (by omega : m+σ<2^w)])
    (by omega) room (by decide)
  obtain ⟨k,hk,pk,mk,fk⟩:=boot_ops ω h _ site.area ph (by decide)
  have hg : (h.mem 194).toNat=g:=(congrArg BitVec.toNat ((gh 194 (by decide) (by decide)).trans (wordF 194 (by decide)))).trans group
  obtain ⟨size,ellK,base,one⟩:=bootstrap_base_values h.mem constant log hg baseFit
  rw [←mk] at size ellK base one
  have nk : (k.mem 170).toNat=n:=(congrArg BitVec.toNat ((fk 170 (by decide)).trans ((gh 170 (by decide) (by decide)).trans (wordF 170 (by decide))))).trans text
  obtain ⟨l,kl,pl,logN,gl⟩:=boot_log ω k site.length pk
    (show (regEval bootstrapTextLength k.mem 0).toNat=n+1 by simp [bootstrapTextLength,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,nk,one,oneNat,Nat.mod_eq_of_lt (by omega : n+1<2^w)])
    (by omega) nRoom (by decide)
  have expLe : Nat.clog 2 (n+1)≤ n+1:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have expPos : 0< Nat.clog 2 (n+1):=Nat.clog_pos (by decide) (by omega)
  obtain ⟨o,lo,po,exp',go'⟩:=boot_log ω l site.exponent pl
    (show (regEval bootstrapExponent l.mem 0).toNat=Nat.clog 2 (n+1) by simp [bootstrapExponent,regEval,Assignment.apply,RegOp.eval,logN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : Nat.clog 2 (n+1)<2^w)])
    expPos (by omega) (by decide)
  have oToK (r : ℕ) (h : 4< r) (h' : r≠12) : o.mem r=k.mem r:=(go' r h h').trans (gl r h h')
  have oToF (r : ℕ) (h : 4< r) (h' : r≠12) (free : r∉regCells bootstrapBaseOps) : o.mem r=f.mem r:=
    (oToK r h h').trans ((fk r free).trans (gh r h h'))
  obtain ⟨q,oq,pq,mq,fq⟩:=boot_ops ω o _ site.slot po (by decide)
  have unitO : o.mem 8=1:=(oToK 8 (by decide) (by decide)).trans one
  have precO : o.mem 338=BitVec.ofNat w (kCnt σ m):=(oToF 338 (by decide) (by decide) (by decide)).trans prec
  have slot : q.mem 331=BitVec.ofNat w (slotBits (kCnt σ m) n):=by
    rw [mq];simp [bootstrapSlotOps,regEval,Assignment.apply,RegOp.eval,unitO,exp',precO,boot_clog_succ n hn,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,slotBits]
    congr 1;omega
  have countQ : (q.mem 258).toNat=j:=(congrArg BitVec.toNat ((fq 258 (by decide)).trans
    ((oToF 258 (by decide) (by decide) (by decide)).trans (wordF 258 (by decide))))).trans count
  have oneQ : q.mem 8=1:=(fq 8 (by decide)).trans unitO
  obtain ⟨r,qr,pr,depth,gr⟩:=boot_log ω q site.count pq
    (show (regEval bootstrapCount q.mem 0).toNat=j+2 by
      simp [bootstrapCount,regEval,Assignment.apply,RegOp.eval,oneQ,BitVec.toNat_add,countQ,oneNat,
        Nat.mod_eq_of_lt (by omega : j+1<2^w),Nat.mod_eq_of_lt (by omega : j+1+1<2^w)])
    (by omega) jRoom (by decide)
  obtain ⟨s,rs,ps,ms,fs⟩:=boot_ops ω r _ site.root pr (by decide)
  have rToO (x : ℕ) (hx : 4< x) (ne : x≠12) (h : x≠331) : r.mem x=o.mem x:=
    (gr x hx ne).trans (fq x (by simp [regCells,bootstrapSlotOps,h]))
  have rToK (x : ℕ) (hx : 4< x) (ne : x≠12) (h : x≠331) : r.mem x=k.mem x:=
    (rToO x hx ne h).trans (oToK x hx ne)
  have rToF (x : ℕ) (hx : 4< x) (ne : x≠12) (h : x≠331) (free : x∉regCells bootstrapBaseOps) : r.mem x=f.mem x:=
    (rToO x hx ne h).trans (oToF x hx ne free)
  obtain ⟨used,rest⟩:=bootstrap_root_values r.mem ((gr 8 (by decide) (by decide)).trans oneQ) depth
    ((rToF 337 (by decide) (by decide) (by decide) (by decide)).trans raw)
    ((rToF 141 (by decide) (by decide) (by decide) (by decide)).trans hash)
    ((rToK 339 (by decide) (by decide) (by decide)).trans ellK) ((gr 331 (by decide) (by decide)).trans slot)
  rw [←ms] at used rest
  obtain ⟨z,sz,pz,mz,fz⟩:=boot_ops ω s _ site.restore ps (by decide)
  have final (x : ℕ) (hx : 18≤ x) : z.mem x=s.mem x:=fz x (by rw [copyBank_cells];omega)
  have zR (x : ℕ) (hx : 18≤ x) (h : x∉regCells bootstrapRootOps) : z.mem x=r.mem x:=(final x hx).trans (fs x h)
  have zK (x : ℕ) (hx : 18≤ x) (h : x≠331) (free : x∉regCells bootstrapRootOps) : z.mem x=k.mem x:=(zR x hx free).trans (rToK x (by omega) (by omega) h)
  have zF (x : ℕ) (hx : 18≤ x) (h : x≠331) (free : x∉regCells bootstrapRootOps) (clear : x∉regCells bootstrapBaseOps) : z.mem x=f.mem x:=
    (zR x hx free).trans (rToF x (by omega) (by omega) h clear)
  have run:=ca.trans (ab.trans (bd.trans (df.trans (fh.trans (hk.trans (kl.trans (lo.trans (oq.trans (qr.trans (rs.trans sz))))))))))
  refine ⟨z,run,pz,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [zF 327 (by decide) (by decide) (by decide) (by decide),hardware]
  · rw [zK 328 (by decide) (by decide) (by decide),base]
  · rw [final 329 (by decide),used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt endFit]
  · rw [zF 330 (by decide) (by decide) (by decide) (by decide),label,BitVec.toNat_ofNat,Nat.mod_eq_of_lt labelFit]
  · rw [zR 331 (by decide) (by decide),gr 331 (by decide) (by decide),slot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt slotFit]
  · rw [zK 75 (by decide) (by decide) (by decide),size]
  · rw [zF 141 (by decide) (by decide) (by decide) (by decide),hash]
  · exact (zF 337 (by decide) (by decide) (by decide) (by decide)).trans raw
  · exact (zF 338 (by decide) (by decide) (by decide) (by decide)).trans prec
  · exact (zK 339 (by decide) (by decide) (by decide)).trans ellK
  · have wideFrame (x : ℕ) (ok : 18≤ x ∧ x<75 ∨ 75< x ∧ x<141 ∨ 141< x ∧ x<172 ∨ 172< x ∧ x<327 ∨ 349≤ x) :
        s.mem x=b.mem x:=by
      have h : 18≤ x:=by omega
      apply (fs x ?_).trans ((rToF x (by omega) (by omega) (by omega) ?_).trans ((ff x ?_).trans (wideD x (by omega))))
      all_goals simp [bootstrapRootOps,bootstrapBaseOps,bootstrapParamOps,regCells] <;> omega
    intro x ok
    by_cases low : x<18
    · have fromS:=(copyBank_image (src:=350) (dst:=0) (n:=18) s.mem (Or.inr (by decide))).1 x low
      rw [mz,show x=0+x from (Nat.zero_add _).symm,fromS,wideFrame _ (by omega),fb _ (by simp [regCells,bootstrapStartOps];omega),ma,cp.1 x low,Nat.zero_add]
    · by_cases special : x=172
      · subst x;rw [final 172 (by decide),rest,rToF 349 (by decide) (by decide) (by decide) (by decide),ff 349 (by decide),wideD 349 (by decide),bSaved]
      · rw [final x (by omega),wideFrame x (by omega),fb x (by simp [bootstrapStartOps,regCells];omega),fa x (by rw [copyBank_cells];omega)]

end ExactPatternStream.ImplementationProof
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

/- Stage.PatternPassFirstStore -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem pattern_first_store (k : ℕ) : ∃ C : ℕ,∀ {w σ e : ℕ} {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (j : ℕ) (lt : j< P.length) (live : 1≤ topIndex (seededBuild P T seed)) (count : (lvl (seededBuild P T seed) 0).c=j)
    (ω : Tape w) (c : Config w) (site : PatternBootstrapAt Q e) (pc : c.pc=e),
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let g:=w/(2*hashQ (hashB σ m))
    (c.mem 170).toNat=n → (c.mem 171).toNat=σ → (c.mem 32).toNat=m-1 →
    (c.mem 258).toNat=j → (c.mem 194).toNat=g → (c.mem 14).toNat=1 →
    (c.mem 192).toNat=hashPrime (hashB σ m) → (c.mem 193).toNat=blockLen σ m → FirstPromotionStorage P T seed c →
    ∃ z row initial,BootExec Q ω c z ∧ z.pc=e+199 ∧ PatternPassStorage P T seed 1 z (Function.update (fun _=>[]) 0 row) initial ∧
      (∀ r,r<18 ∨ 18≤ r ∧ r<75 ∨ 75< r ∧ r<141 ∨ 141< r ∧ r<327 ∨ 368≤ r → z.mem r=c.mem r) ∧
      ∀ u< row.length, u< countHashBits σ m 0 (lvl B 0).c ∨ 2*countHashBits σ m 0 (lvl B 0).c≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T seed 0)[u]?.getD false := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let C:=max A (2048*(k+1))
  refine ⟨C,?_⟩
  intro w σ e Q P T seed hm mn twice hn alpha wide j lt live count ω c site pc m n B g text alph clk run group idx prime block stored
  have ww : 2048*(k+1)*ell n≤ w:=(Nat.mul_le_mul_right _ (le_max_right ..)).trans wide
  have sigmaPos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨_,constant,sumPos,room,jRoom,reserve,_⟩:=first_record_address_bounds hm mn hn sigmaPos alpha lt.le ww
  obtain ⟨_,_,_,_,lRoom,alphaRoom,_⟩:=parameter_bounds hm mn hn sigmaPos alpha
    ((Nat.mul_le_mul_right (ell n) (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans ww)
  have endFit:=(offsets P T seed hn hm mn alpha 1 live).trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right (ell n) (le_max_left A (2048*(k+1)))).trans wide))
  simp only [Finset.sum_range_one,count] at endFit
  have nRoom : 4*(n+1)<2^w:=by
    have epos:=MainProof.ell_pos n
    have ceiling : n+1≤2^(ell n):=(Nat.le_pow_clog (by decide : 1<2) (n+1)).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))
    have pow:=Nat.pow_le_pow_right (by decide : 0<2) (by
      calc ell n+3 ≤ 4*ell n := by omega
           _ ≤ w := (Nat.mul_le_mul_right _ (by omega : 4≤2048*(k+1))).trans ww)
    rw [pow_add] at pow
    have pos:=Nat.two_pow_pos (ell n)
    omega
  have w2 : (2*(64*(k+1)+33))*ell n≤ w:=(Nat.mul_le_mul_right _ (by omega : 2*(64*(k+1)+33)≤2048*(k+1))).trans ww
  have labelFit:=(seeded_label_word_fits k n m σ 1 mn hn twice sigmaPos alpha).trans_lt (w2.trans_lt Nat.lt_two_pow_self)
  have slotFit : slotBits (kCnt σ m) n<2^w:=(Nat.le_of_succ_le (counter_slot_width_fit k n m σ mn alpha).1).trans_lt (w2.trans_lt Nat.lt_two_pow_self)
  obtain ⟨z,exec,loc,hardware,base,used,label,slot,size,hash,rootBits,precision,rootTerm,frame⟩:=pattern_bootstrap_run ω c site pc text alph clk run group hm
    (by change 3≤ n at hn;omega) sumPos room lRoom alphaRoom nRoom jRoom constant reserve labelFit slotFit endFit
  obtain ⟨heap,initial,s0,_⟩:=stored
  obtain ⟨row,lens,old,fresh,newBits⟩:=heap.frame512 (fun r hr=> frame r (by omega))
  have llog : Nat.clog 2 (m+σ)<2^w:=by have h : Nat.clog 2 (m+σ)≤ m+σ:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le;omega
  have hashFit : hashB σ m<2^w:=by
    change 2+hashB σ m+bCnt σ m<2^w at labelFit
    omega
  have nextEnd : (z.mem 329).toNat=trainedHeapBits σ m n B 1:=by
    rw [used];symm
    simp [trainedHeapBits,startBit,countRecordBits,trainedCounts,B,m,n,count]
  have src := s0.frame (b:=z) (fun r hr=> frame r (by omega))
  have pack : (z.mem 194).toNat=g:=(congrArg BitVec.toNat (frame 194 (by decide))).trans group
  refine ⟨z,row,initial,exec,loc,?_,frame,newBits⟩
  refine ⟨hardware,base,nextEnd,label,slot,(congrArg BitVec.toNat (frame 14 (by decide))).trans idx,
    (congrArg BitVec.toNat (frame 171 (by decide))).trans alph,?_,?_,
    (congrArg BitVec.toNat (frame 192 (by decide))).trans prime,(congrArg BitVec.toNat (frame 193 (by decide))).trans block,pack,rootBits,precision,rootTerm,lens,?_,?_,?_⟩
  · rw [hash,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hashFit]
  · rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt llog]
  · rw [base];exact old
  · rw [base,nextEnd];exact fresh
  · rw [base,pack];exact src

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstLastTextReady -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof MeasureTheory

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

private theorem lemma92FirstLastTextReady_first_boot_redirect {w entry phasePC : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w)
    (here : c.pc=entry) (route : entry=phasePC ∨ Q[entry]?=some (.jmp phasePC)) :
    ∃ z,PhaseRegisterRun Q ω c z ∧ z.pc=phasePC ∧ z.mem=c.mem ∧ z.written=c.written := by
  rcases route with same|branch
  · exact ⟨c,⟨⟨0,rfl⟩,rfl,rfl,rfl,Finset.subset_union_left⟩,here.trans same,rfl,rfl⟩
  · let z:={c with pc:=phasePC}
    have reach : Reach Q ω c z:=⟨1,by change step Q ω c=z;simp [step,here,branch,z]⟩
    exact ⟨z,⟨reach,rfl,rfl,rfl,Finset.subset_union_left⟩,rfl,rfl,rfl⟩

theorem first_last_text_from_change (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ pr bootPC phasePC readPC : ℕ} [NeZero pr] {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod pr) (hm : 1≤ P.length),P.length≤ T.length →
    T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let L:=lvl B 1
    let j:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    let g:=w/(2*hashQ (hashB σ m))
    P≠List.replicate m (P[0]'hm) → j+1=m → PatternBootstrapAt Q bootPC →
    (bootPC+199=phasePC ∨ Q[bootPC+199]?=some (.jmp phasePC)) → TextPhaseAt Q phasePC readPC →
    Q[readPC]?=some (.read 28) → ∀ (ω : Tape w) (d : Config w),d.pc=bootPC → d.input=[] → d.output=[] →
    FirstTrainingTop d σ m L.w a.val pr (patternHead L) → (d.mem 258).toNat=j →
    FirstRecordSampler d σ m (j+1) g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) →
    FirstPromotionStorage P T seed d → d.written⊆firstRecordArena σ m n j w g →
    ∃ z row,Reach Q ω d z ∧ IsCompleted Q z ∧ z.pc=readPC ∧ z.input=[] ∧ z.output=[] ∧
      topIndex B=1 ∧ TextPhaseReady P T seed a (Function.update (fun _=>[]) 0 row) z ∧
      (∀ u< row.length,u< countHashBits σ m 0 (lvl B 0).c ∨ 2*countHashBits σ m 0 (lvl B 0).c≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T seed 0)[u]?.getD false) ∧ z.coinPos=d.coinPos ∧
      z.written⊆trainedParentArena w σ m n B (topIndex B) ∧
      (spaceBits w z:ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨W,phase⟩:=text_phase_handoff k
  obtain ⟨D,boot⟩:=pattern_first_store k
  refine ⟨max W D,?_⟩
  intro cw wide
  obtain ⟨_,finish⟩:=phase cw ((le_max_left W D).trans wide)
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ pr bootPC phasePC readPC inst Q P T seed a hm mn twice hn alphabet m n w B L₁ j g
    nonconstant last startSite redirect phaseSite read ω d out empty quiet top rootRun sampler store foot
  have cap : D*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_right W D).trans wide)
  obtain ⟨ht,emptyTail⟩:=final_first_change_level P T seed hm mn twice nonconstant last
  change topIndex B=1 at ht
  obtain ⟨lo,pos,diff,preEq,_⟩:=canonical_first_change P hm nonconstant
  obtain ⟨live,_,count,_,_⟩:=canonical_first_trigger P T seed j pos lo (P[0]'hm) preEq diff
  have textLen : (d.mem 170).toNat=n:=by obtain ⟨_,_,_,len⟩:=store;exact len
  obtain ⟨v₀,row,initial,dv,pv₀,storage₀,keep₀,immutable⟩:=boot P T seed hm mn twice hn alphabet cap j lo live count
    ω d startSite out textLen sampler.alphabet top.deadline rootRun sampler.group top.index sampler.prime sampler.rowLength store
  obtain ⟨v,v₀v,pv,mv,wv⟩:=lemma92FirstLastTextReady_first_boot_redirect ω v₀ pv₀ redirect
  have keep (r : ℕ) (hr) := (congrFun mv r).trans (keep₀ r hr)
  have storage:=storage₀.frame (c:=v) (fun r _=> congrFun mv r)
  have bound : d.written⊆trainedParentArena w σ m n B 1:=by
    have length : trainedHeapBits σ m n B 1=(countHeader j).length+countPayloadBits σ m n 0 j:=by
      simp [trainedHeapBits,startBit,countRecordBits,trainedCounts,show (lvl B 0).c=j from count]
    change d.written⊆firstRecordArena σ m n j w _ at foot
    simpa only [trainedParentArena,firstRecordArena,length] using foot
  have regArea : Finset.range 368⊆trainedParentArena w σ m n B 1:=
    (Finset.range_mono (by decide : 368≤512)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have within : v.written⊆trainedParentArena w σ m n B 1:=wv ▸ dv.writes.trans (Finset.union_subset bound regArea)
  let rows:=Function.update (fun _=>[]) 0 row
  have storeV : PatternPassStorage P T seed (topIndex B) v rows initial:=ht.symm ▸ storage
  let L:=lvl B (topIndex B)
  have emptyL : patternTail L=[]:=by dsimp only [L];rw [ht];exact emptyTail
  let term:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
  have eval : term=((.symbol (patternHead L),(0,0)),none):=by dsimp only [term];rw [emptyL];rfl
  have topProbe : trainingProbeRep (packedLabelWord w σ m (topIndex B)) d (.symbol (patternHead L)):=by
    dsimp only [L];rw [ht];exact top.probe
  have probeV:=training_probe_frame _ (.symbol (patternHead L)) (c:=d) (d:=v)
    (fun r hr=> keep r (by simp only [Finset.mem_insert,Finset.mem_singleton] at hr;omega)) topProbe
  have old (r : ℕ) (lo : r<18 ∨ r=32) : v.mem r=d.mem r:=keep r (by omega)
  have num (r : ℕ) (hr):=congrArg BitVec.toNat (old r hr)
  obtain ⟨z,vz,pz,stopped,zi,zo,coins,ready,used,_⟩:=finish P T seed a hm mn twice hn alphabet
    (by rw [show topIndex (seededBuild P T seed)=1 from ht];decide) phaseSite read ω v rows initial pv storeV (ht.symm ▸ within)
    (show trainingProbeRep _ v term.1.1 by rw [eval];exact probeV)
    (show (v.mem 4).toNat=term.1.2.1 by rw [eval,old 4 (by decide),show d.mem 4=0 from top.digestLength];rfl)
    (show (v.mem 5).toNat=term.1.2.2.val by rw [eval,old 5 (by decide),show d.mem 5=0 from top.digestValue];simp)
    ((num 16 (by decide)).trans top.base) ((num 17 (by decide)).trans top.modulus) ((old 8 (by decide)).trans top.unit)
    ((num 32 (by decide)).trans top.deadline) (v₀v.input.trans (dv.input.trans empty)) (v₀v.output.trans (dv.output.trans quiet))
  exact ⟨z,row,dv.reach.trans (v₀v.reach.trans vz),stopped,pz,zi,zo,ht,ready,immutable,
    coins.trans (v₀v.coins.trans dv.coins),used,charge P T seed hm mn hn alphabet _ le_rfl _ used⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof MeasureTheory

theorem solution (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ pr bootPC phasePC readPC : ℕ} [NeZero pr] {Q : Program} (P T : List (Fin σ))
    (seed : Seeds σ P.length) (a : ZMod pr) (hm : 1≤ P.length),P.length≤ T.length →
    T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let L:=lvl B 1
    let j:=P.findIdx (fun x=> decide (x≠P[0]'hm))
    let g:=w/(2*hashQ (hashB σ m))
    P≠List.replicate m (P[0]'hm) → j+1=m → PatternBootstrapAt Q bootPC →
    (bootPC+199=phasePC ∨ Q[bootPC+199]?=some (.jmp phasePC)) → TextPhaseAt Q phasePC readPC →
    Q[readPC]?=some (.read 28) → ∀ (ω : Tape w) (d : Config w),d.pc=bootPC → d.input=[] → d.output=[] →
    FirstTrainingTop d σ m L.w a.val pr (patternHead L) → (d.mem 258).toNat=j →
    FirstRecordSampler d σ m (j+1) g (hashRounds ((j+2)*levelBits σ m 0) (hashB σ m)) →
    FirstPromotionStorage P T seed d → d.written⊆firstRecordArena σ m n j w g →
    ∃ z row,Reach Q ω d z ∧ IsCompleted Q z ∧ z.pc=readPC ∧ z.input=[] ∧ z.output=[] ∧
      topIndex B=1 ∧ TextPhaseReady P T seed a (Function.update (fun _=>[]) 0 row) z ∧
      (∀ u< row.length,u< countHashBits σ m 0 (lvl B 0).c ∨ 2*countHashBits σ m 0 (lvl B 0).c≤ u →
        row[u]?.getD false=(promotionInitialRow (w:=w) P T seed 0)[u]?.getD false) ∧ z.coinPos=d.coinPos ∧
      z.written⊆trainedParentArena w σ m n B (topIndex B) ∧
      (spaceBits w z:ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) :=
  @ExactPatternStream.ImplementationProof.first_last_text_from_change k
